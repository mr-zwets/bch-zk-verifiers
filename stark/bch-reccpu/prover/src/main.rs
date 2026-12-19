use std::time::Instant;

use bch_reccpu_prover::dm_gl16::{has_avx512f, permute, permute_8x, Gl16Transcript, T};
use bch_reccpu_prover::field::F;
use bch_reccpu_prover::inner_rv32im::{
    load_guest_instance, prove_inner_rv32, verify_inner_rv32, InnerRv32Proof, InnerWhirConfig,
    ProofDefect, PUB_STMT_BYTES,
};
use bch_reccpu_prover::rv32im_air::{verify_trace_direct, InnerProfile};

fn parse_profile(val: &str) -> Option<InnerProfile> {
    match val {
        "auto" => None,
        "m16" | "l0a" | "L0a" => Some(InnerProfile::L0A_M16),
        "m20" | "l0b" | "L0b" => Some(InnerProfile::L0B_M20),
        other => panic!("invalid --profile '{}': expected 'auto', 'm16', or 'm20'", other),
    }
}

fn parse_pow(val: &str, profile: InnerProfile) -> InnerWhirConfig {
    match val {
        "prod" => InnerWhirConfig::prod(profile),
        "dev8" => InnerWhirConfig::dev_pow8(profile),
        other => {
            let bits: u32 = other
                .parse()
                .unwrap_or_else(|_| panic!("invalid --pow '{}': expected 'dev8', 'prod', or integer bits", other));
            InnerWhirConfig::uniform_pow(profile, bits)
        }
    }
}

fn read_peak_rss_mb() -> Option<f64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: f64 = rest.trim().split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024.0);
        }
    }
    None
}

fn bench_avx512_pow(bits: u32) {
    let mut s_sc = [[F(1); T]; 8];
    let n_iters = 400_000usize;
    let t1 = Instant::now();
    for _ in 0..(n_iters / 8) {
        for lane in 0..8 {
            permute(&mut s_sc[lane]);
        }
    }
    let dt_sc = t1.elapsed().as_secs_f64();

    let mut s_vx = [[F(1); T]; 8];
    let t2 = Instant::now();
    for _ in 0..(n_iters / 8) {
        permute_8x(&mut s_vx);
    }
    let dt_vx = t2.elapsed().as_secs_f64();
    assert_eq!(s_sc, s_vx);

    let mut tr_base = Gl16Transcript::init();
    tr_base.absorb(&[F(0x1234_5678), F(0x9ABC_DEF0), F(0xDEAD_BEEF)]);

    let mut tr_sc = tr_base.clone();
    let t_psc = Instant::now();
    let n_sc = tr_sc.grind_pow_scalar(bits);
    let ms_psc = t_psc.elapsed().as_secs_f64() * 1000.0;

    let mut tr_vx = tr_base.clone();
    let t_pvx = Instant::now();
    let n_vx = tr_vx.grind_pow(bits);
    let ms_pvx = t_pvx.elapsed().as_secs_f64() * 1000.0;

    let mut chk1 = tr_base.clone();
    let mut chk2 = tr_base.clone();
    assert!(chk1.check_pow(bits, n_sc));
    assert!(chk2.check_pow(bits, n_vx));

    println!(
        "[AVX-512 BENCH avx512f={}] 1-thread 400k perms: scalar={:.2} ms ({:.2} M/s) vs avx512={:.2} ms ({:.2} M/s) => {:.2}x speedup",
        has_avx512f(),
        dt_sc * 1000.0,
        (n_iters as f64 / 1e6) / dt_sc,
        dt_vx * 1000.0,
        (n_iters as f64 / 1e6) / dt_vx,
        dt_sc / dt_vx,
    );
    println!(
        "  {}-bit multi-thread PoW: scalar={:.1} ms (nonce={}) vs avx512={:.1} ms (nonce={}) => {:.2}x speedup",
        bits, ms_psc, n_sc, ms_pvx, n_vx, ms_psc / ms_pvx,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().map(|s| s.as_str()).unwrap_or("bench");

    let mut program = "rollup".to_string();
    let mut profile_str = "auto".to_string();
    let mut pow_str = "dev8".to_string();
    let mut out_path: Option<String> = None;
    let mut seed = 146965675547963u64;
    let mut pow_bench_bits = 24u32;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--program" | "-p" => {
                i += 1;
                program = args[i].clone();
            }
            "--profile" => {
                i += 1;
                profile_str = args[i].clone();
            }
            "--pow" => {
                i += 1;
                pow_str = args[i].clone();
            }
            "--out" | "-o" => {
                i += 1;
                out_path = Some(args[i].clone());
            }
            "--seed" => {
                i += 1;
                seed = args[i].parse().expect("invalid --seed");
            }
            "--bits" => {
                i += 1;
                pow_bench_bits = args[i].parse().expect("invalid --bits");
            }
            other => panic!("unknown argument '{}'", other),
        }
        i += 1;
    }

    match cmd {
        "bench-pow" => {
            bench_avx512_pow(pow_bench_bits);
        }
        "bench" | "prove" => {
            let progs: Vec<&str> = if program == "all" {
                vec!["fib", "rollup", "sha256"]
            } else {
                vec![program.as_str()]
            };
            let prof_ovr = parse_profile(&profile_str);
            for prog in progs {
                let (_elf, exec, stmt, trace) = load_guest_instance(prog, prof_ovr);
                verify_trace_direct(&trace, &stmt).expect("direct trace verify failed");
                let cfg = parse_pow(&pow_str, stmt.profile);

                let tp = Instant::now();
                let proof = prove_inner_rv32(&trace, &stmt, seed, &cfg, ProofDefect::None);
                let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

                let raw = proof.to_bytes();
                let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes roundtrip failed");
                assert_eq!(proof, dec);

                let tv = Instant::now();
                let vt = verify_inner_rv32(&dec, &stmt, &cfg).expect("inner verify failed");
                let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

                if let Some(ref out) = out_path {
                    std::fs::write(out, &raw)
                        .unwrap_or_else(|e| panic!("failed to write {}: {}", out, e));
                }

                let rss_str = read_peak_rss_mb()
                    .map(|m| format!("{:.1} MB", m))
                    .unwrap_or_else(|| "n/a".to_string());

                println!(
                    "[BCH-RECCPU {} {} pow={}] avx512={} | cycles={} rom={} init={} | proof={} B | PUB={} B | prove={:.1} ms | verify={:.2} ms | perms={} | peak_rss={}",
                    stmt.profile.name,
                    prog,
                    pow_str,
                    has_avx512f(),
                    exec.steps.len(),
                    stmt.rom.len(),
                    stmt.elf_init.len(),
                    raw.len(),
                    PUB_STMT_BYTES,
                    prove_ms,
                    verify_ms,
                    vt.total_dm_gl16_perms,
                    rss_str,
                );
            }
        }
        other => {
            eprintln!("Usage: bch-reccpu-prover [bench|prove|bench-pow] [--program fib|rollup|sha256|all] [--profile auto|m16|m20] [--pow dev8|prod|<bits>] [--out <file>] [--seed <u64>] [--bits <u32>]");
            panic!("unknown subcommand '{}'", other);
        }
    }
}
