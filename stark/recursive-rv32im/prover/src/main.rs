use std::path::Path;
use std::time::Instant;

use recursive_rv32im_prover::inner_rv32im::{
    format_eval_fixture_json, load_guest_instance, prove_inner_rv32im, verify_inner_rv32im,
    InnerWhirConfig, ProofDefect, INNER_CHAL_BYTES, PUB_STMT_BYTES,
};
use recursive_rv32im_prover::outer_air::{build_outer_trace, OUTER_AIR_N_CONSTRAINTS};
use recursive_rv32im_prover::outer_whir::{
    ctx_lanes_from_hash, export_outer_proof_files, prove_outer_whir, verify_outer_whir,
    OuterWhirConfig,
};
use recursive_rv32im_prover::rv32im_air::{build_rv32im_trace, PublicStatement, Rv32Profile};
use recursive_rv32im_prover::sha256::hex_decode;

fn parse_inner_pow(val: &str) -> InnerWhirConfig {
    match val {
        "prod" => InnerWhirConfig::PROD_128,
        other => {
            let bits: u32 = other
                .parse()
                .unwrap_or_else(|_| panic!("invalid --pow '{}': expected 'prod' or integer bits", other));
            InnerWhirConfig::uniform_pow(bits)
        }
    }
}

fn parse_outer_pow(val: &str) -> OuterWhirConfig {
    match val {
        "prod" => OuterWhirConfig::PROD_128,
        other => {
            let bits: u32 = other
                .parse()
                .unwrap_or_else(|_| panic!("invalid --pow '{}': expected 'prod' or integer bits", other));
            OuterWhirConfig::uniform_pow(bits)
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().map(|s| s.as_str()).unwrap_or("bench");

    let mut program = "rollup".to_string();
    let mut pow_str = "8".to_string();
    let mut out_path = "/tmp/rec3_out".to_string();
    let mut ctx_hex: Option<String> = None;
    let mut seed = 146965675547963u64;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--program" | "-p" => {
                i += 1;
                program = args[i].clone();
            }
            "--pow" => {
                i += 1;
                pow_str = args[i].clone();
            }
            "--out" | "-o" => {
                i += 1;
                out_path = args[i].clone();
            }
            "--ctx" => {
                i += 1;
                ctx_hex = Some(args[i].clone());
            }
            "--seed" => {
                i += 1;
                seed = args[i].parse().expect("invalid --seed");
            }
            other => panic!("unknown argument '{}'", other),
        }
        i += 1;
    }

    let in_cfg = parse_inner_pow(&pow_str);
    let out_cfg = parse_outer_pow(&pow_str);

    match cmd {
        "prove-recursive" => {
            let (elf, exec, mut stmt, mut trace) = load_guest_instance(&program);
            if let Some(ref hex_s) = ctx_hex {
                let raw = hex_decode(hex_s);
                assert_eq!(raw.len(), 32, "--ctx must be 64 hex chars (32 bytes)");
                let arr: [u8; 32] = raw.try_into().unwrap();
                let ctx_lanes = ctx_lanes_from_hash(&arr);
                stmt = PublicStatement::from_elf_and_io(
                    &elf,
                    Rv32Profile::REC3_M16,
                    &stmt.pub_inputs,
                    &exec.pub_outputs,
                    exec.exit_code,
                    ctx_lanes,
                )
                .expect("rebuild PublicStatement with --ctx failed");
                trace = build_rv32im_trace(&elf, &exec, &stmt);
            }

            let t_e2e = Instant::now();
            let t_in = Instant::now();
            let inner_proof = prove_inner_rv32im(&trace, &stmt, seed, in_cfg, ProofDefect::None);
            let inner_prove_ms = t_in.elapsed().as_secs_f64() * 1000.0;

            let t_iv = Instant::now();
            let vt = verify_inner_rv32im(&inner_proof, &stmt, in_cfg).expect("inner verify failed");
            let inner_verify_ms = t_iv.elapsed().as_secs_f64() * 1000.0;

            let t_ot = Instant::now();
            let outer_tr = build_outer_trace(&inner_proof, &vt, &stmt, in_cfg);
            let outer_trace_ms = t_ot.elapsed().as_secs_f64() * 1000.0;

            let (outer_proof, stats) =
                prove_outer_whir(&outer_tr, &vt.pub_stmt, &vt.inner_chal, in_cfg, out_cfg);

            let t_ov = Instant::now();
            let details = verify_outer_whir(
                &outer_proof,
                &vt.pub_stmt_bytes,
                &vt.inner_chal_bytes,
                in_cfg,
                out_cfg,
            )
            .expect("outer verify failed!");
            let outer_verify_ms = t_ov.elapsed().as_secs_f64() * 1000.0;
            let e2e_ms = t_e2e.elapsed().as_secs_f64() * 1000.0;

            export_outer_proof_files(
                Path::new(&out_path),
                &program,
                &outer_proof,
                &vt.pub_stmt,
                &vt.inner_chal_bytes,
                in_cfg,
                out_cfg,
                &stats,
                &details,
                inner_prove_ms,
                inner_verify_ms,
                outer_trace_ms,
                outer_verify_ms,
            )
            .expect("export_outer_proof_files failed");

            let rss_str = read_peak_rss_mb()
                .map(|m| format!("{:.1} MB", m))
                .unwrap_or_else(|| "n/a".to_string());
            println!(
                "[REC3 prove-recursive {} pow={}] cycles={} rom={} init={} | outer_proof={} B (head={} evals={} fin={} t0={} t1={} t2={}) | pub_stmt={} B | inner_chal={} B | constraints={} | perms={}",
                program, pow_str, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                stats.total_bytes, stats.head_and_sc_bytes, stats.out_evals_bytes, stats.final_poly_bytes,
                stats.t0_bytes, stats.t1_bytes, stats.t2_bytes,
                PUB_STMT_BYTES, INNER_CHAL_BYTES, OUTER_AIR_N_CONSTRAINTS, vt.total_dm_gl16_perms,
            );
            println!(
                "  timings: inner_prove={:.1} ms | inner_verify={:.2} ms | outer_trace={:.1} ms | outer_prove={:.1} ms (t0={:.1} zc={:.1} sh={:.1} r0={:.1} r1={:.1} r2={:.1} op={:.1}) | outer_verify={:.2} ms | E2E={:.1} ms | peak_rss={}",
                inner_prove_ms, inner_verify_ms, outer_trace_ms, stats.ms_total,
                stats.ms_tree0, stats.ms_zc, stats.ms_sh, stats.ms_whir_r0, stats.ms_whir_r1, stats.ms_whir_r2_fin, stats.ms_openings,
                outer_verify_ms, e2e_ms, rss_str,
            );
            println!("  wrote artifacts -> {}/{{outer_proof.bin,pub_stmt.bin,ctx32.bin,inner_chal.bin,outer_proof.json}}", out_path);
        }
        "dump-eval-fixture" => {
            let (_elf, exec, stmt, trace) = load_guest_instance(&program);
            let tp = Instant::now();
            let proof = prove_inner_rv32im(&trace, &stmt, seed, in_cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let tv = Instant::now();
            let vt = verify_inner_rv32im(&proof, &stmt, in_cfg).expect("inner verify failed");
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            let json = format_eval_fixture_json(&program, &vt);
            std::fs::write(&out_path, &json)
                .unwrap_or_else(|e| panic!("failed to write {}: {}", out_path, e));
            println!(
                "Wrote eval fixture for '{}' (cycles={}, rom={}, init={}) -> {} ({} B) | prove={:.1} ms | verify={:.2} ms | DM-GL16 perms={}",
                program, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                out_path, json.len(), prove_ms, verify_ms, vt.total_dm_gl16_perms,
            );
        }
        "bench" => {
            let progs: Vec<&str> = if program == "all" {
                vec!["fib", "rollup"]
            } else {
                vec![program.as_str()]
            };
            for prog in progs {
                let (_elf, exec, stmt, trace) = load_guest_instance(prog);
                let tp = Instant::now();
                let proof = prove_inner_rv32im(&trace, &stmt, seed, in_cfg, ProofDefect::None);
                let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
                let raw = proof.to_bytes(in_cfg);
                let tv = Instant::now();
                let vt = verify_inner_rv32im(&proof, &stmt, in_cfg).expect("inner verify failed");
                let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
                let t0_perms: usize = vt
                    .tree0_queries
                    .iter()
                    .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
                    .sum();
                let t1_perms: usize = vt
                    .tree1_queries
                    .iter()
                    .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
                    .sum();
                println!(
                    "[BENCH {} pow={}] cycles={} rom={} init={} | proof={} B | INNER_CHAL={} B | PUB={} B | prove={:.1} ms | verify={:.2} ms | perms={} (elf={} tr={} t0={} t1={})",
                    prog, pow_str, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                    raw.len(), INNER_CHAL_BYTES, PUB_STMT_BYTES, prove_ms, verify_ms,
                    vt.total_dm_gl16_perms, vt.elf_stream_perms.len(), vt.transcript_perms.len(),
                    t0_perms, t1_perms,
                );
            }
        }
        other => {
            eprintln!("Usage: recursive-rv32im-prover [prove-recursive|bench|dump-eval-fixture] [--program fib|rollup|all] [--pow 8|prod] [--ctx <64-hex>] [--out <path>] [--seed <u64>]");
            panic!("unknown subcommand '{}'", other);
        }
    }
}
