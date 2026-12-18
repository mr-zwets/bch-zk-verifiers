//! Gate 2a Recursive WHIR Prover CLI (Shared Primitives + Inner `4-ary DM-GL20` WHIR Prover).
//!
//! Commands:
//!   prove-inner --program rollup|fib [--pow 8|prod] [--ctx <64hex>] [--zk-seed <u64>] [--out <dir>]
//!   verify-inner --dir <dir> [--pow 8|prod]
//!   self-test [--pow 8|prod]

use std::env;
use std::fs;
use std::path::Path;
use std::time::Instant;

use recursive_whir_prover::dm_gl20;
use recursive_whir_prover::fft;
use recursive_whir_prover::field::{self, F};
use recursive_whir_prover::inner_minivm::{
    make_program_instance, prove_inner, run_defect_suite, verify_inner_proof, InnerChal,
    InnerProof, InnerWhirConfig, INNER_CHAL_BYTES, INNER_CHAL_ELEMS, K0_IN, K1_IN, LB0_IN, M0_IN,
    M_FINAL_IN, Q0_IN, Q1_IN,
};
use recursive_whir_prover::merkle;
use recursive_whir_prover::minivm::{ctx_lanes_from_hash, execute_trace, Program, PublicInputs};
use recursive_whir_prover::outer_air::{build_outer_trace, OuterPubInputs};
use recursive_whir_prover::outer_whir::{
    export_outer_proof_files, prove_outer, verify_outer_proof, OuterProof, OuterWhirConfig,
};
use recursive_whir_prover::sha256::{self, hex_decode, hex_encode};

fn parse_pow_arg(s: &str) -> InnerWhirConfig {
    if s == "prod" {
        InnerWhirConfig::PROD_128
    } else {
        let bits: u32 = s.parse().expect("invalid --pow value (expected integer or 'prod')");
        InnerWhirConfig::uniform_pow(bits)
    }
}

fn parse_outer_pow_arg(s: &str) -> OuterWhirConfig {
    if s == "prod" {
        OuterWhirConfig::PROD_128
    } else {
        let bits: u32 = s.parse().expect("invalid --pow value (expected integer or 'prod')");
        OuterWhirConfig::uniform_pow(bits)
    }
}

fn read_peak_rss_kb() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.trim().split_whitespace().next()?.parse().ok();
        }
    }
    None
}

fn cmd_prove_inner(args: &[String]) {
    let mut prog_name = "rollup".to_string();
    let mut ctx_hex =
        "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
    let mut zk_seed: u64 = 146965675547963;
    let mut cfg = InnerWhirConfig::PROD_128;
    let mut out_dir = String::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--program" => { prog_name = args[i + 1].clone(); i += 2; }
            "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
            "--zk-seed" => { zk_seed = args[i + 1].parse().expect("bad --zk-seed"); i += 2; }
            "--pow" => { cfg = parse_pow_arg(&args[i + 1]); i += 2; }
            "--out" => { out_dir = args[i + 1].clone(); i += 2; }
            other => panic!("unknown arg '{}'", other),
        }
    }

    let (prog, state_in, witnesses) = make_program_instance(&prog_name);
    let (trace, state_out, halt_cycle) =
        execute_trace(&prog, state_in, &witnesses).expect("execute_trace failed");
    let ctx_bytes = hex_decode(&ctx_hex);
    assert_eq!(ctx_bytes.len(), 32, "--ctx must be 32 bytes (64 hex chars)");
    let ctx_hash: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };

    let t0 = Instant::now();
    let proof = prove_inner(&trace, &prog, &pub_in, zk_seed, cfg);
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let proof_bytes = proof.to_bytes(cfg);
    let tv = Instant::now();
    let vt = verify_inner_proof(&proof, &prog, &pub_in, cfg)
        .expect("self-verification of inner proof failed!");
    let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

    let tr_perms = vt.transcript_perms.len();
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
    let peak_mb = read_peak_rss_kb().map(|k| k as f64 / 1024.0).unwrap_or(0.0);

    println!(
        "[PROVE-INNER] program={} halt_cycle={} fold_pow={:?} query_pow={:?} proof={} B inner_chal={} B ({} F) prove={:.1} ms verify={:.2} ms perms={} (tr={} t0={} t1={}) ef3_muls={} peak_rss={:.1} MB",
        prog.name,
        halt_cycle,
        cfg.fold_pow,
        cfg.query_pow,
        proof_bytes.len(),
        vt.inner_chal_bytes.len(),
        INNER_CHAL_ELEMS,
        prove_ms,
        verify_ms,
        vt.total_dm_gl20_perms,
        tr_perms,
        t0_perms,
        t1_perms,
        vt.total_ef3_muls,
        peak_mb
    );

    if !out_dir.is_empty() {
        let dir = Path::new(&out_dir);
        fs::create_dir_all(dir).expect("create --out dir");
        fs::write(dir.join("inner_proof.bin"), &proof_bytes).expect("write inner_proof.bin");
        fs::write(dir.join("inner_chal.bin"), &vt.inner_chal_bytes).expect("write inner_chal.bin");
        fs::write(dir.join("pub128.bin"), pub_in.to_statement_bytes()).expect("write pub128.bin");
        fs::write(dir.join("prog320.bin"), prog.bytes).expect("write prog320.bin");

        let meta = format!(
            "{{\n  \"spec\": \"REC1-G2A-v1\",\n  \"program\": \"{}\",\n  \"haltCycle\": {},\n  \"m0\": {},\n  \"lb0\": {},\n  \"k\": [{}, {}],\n  \"q\": [{}, {}],\n  \"mFinal\": {},\n  \"foldPow\": [{}, {}],\n  \"queryPow\": [{}, {}],\n  \"proofBytes\": {},\n  \"innerChalBytes\": {},\n  \"innerChalElems\": {},\n  \"proveMs\": {:.2},\n  \"verifyMs\": {:.3},\n  \"peakRssMB\": {:.2},\n  \"totalDmGl20Perms\": {},\n  \"transcriptPerms\": {},\n  \"tree0Perms\": {},\n  \"tree1Perms\": {},\n  \"totalEf3Muls\": {},\n  \"progHashHex\": \"{}\",\n  \"stateIn\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"stateOut\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"ctxHex\": \"{}\",\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"rt0In\": [\"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\"],\n  \"rt1In\": [\"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\", \"0x{:016x}\"]\n}}\n",
            prog.name,
            halt_cycle,
            M0_IN,
            LB0_IN,
            K0_IN,
            K1_IN,
            Q0_IN,
            Q1_IN,
            M_FINAL_IN,
            cfg.fold_pow[0],
            cfg.fold_pow[1],
            cfg.query_pow[0],
            cfg.query_pow[1],
            proof_bytes.len(),
            INNER_CHAL_BYTES,
            INNER_CHAL_ELEMS,
            prove_ms,
            verify_ms,
            peak_mb,
            vt.total_dm_gl20_perms,
            tr_perms,
            t0_perms,
            t1_perms,
            vt.total_ef3_muls,
            hex_encode(&prog.hash),
            state_in[0].0, state_in[1].0, state_in[2].0, state_in[3].0,
            state_out[0].0, state_out[1].0, state_out[2].0, state_out[3].0,
            ctx_hex,
            ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0,
            proof.rt0_in[0].0, proof.rt0_in[1].0, proof.rt0_in[2].0, proof.rt0_in[3].0, proof.rt0_in[4].0,
            proof.rt1_in[0].0, proof.rt1_in[1].0, proof.rt1_in[2].0, proof.rt1_in[3].0, proof.rt1_in[4].0,
        );
        fs::write(dir.join("inner_meta.json"), meta).expect("write inner_meta.json");
        println!("[PROVE-INNER] wrote artifacts to {}", out_dir);
    }
}

fn cmd_verify_inner(args: &[String]) {
    let mut dir_str = String::new();
    let mut cfg = InnerWhirConfig::PROD_128;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" => { dir_str = args[i + 1].clone(); i += 2; }
            "--pow" => { cfg = parse_pow_arg(&args[i + 1]); i += 2; }
            other => panic!("unknown arg '{}'", other),
        }
    }
    assert!(!dir_str.is_empty(), "missing --dir <dir>");
    let dir = Path::new(&dir_str);
    let proof_raw = fs::read(dir.join("inner_proof.bin")).expect("read inner_proof.bin");
    let chal_raw = fs::read(dir.join("inner_chal.bin")).expect("read inner_chal.bin");
    let pub_raw = fs::read(dir.join("pub128.bin")).expect("read pub128.bin");
    let prog_raw = fs::read(dir.join("prog320.bin")).expect("read prog320.bin");

    assert_eq!(pub_raw.len(), 128);
    let prog = Program::from_bytes("prog", &prog_raw).expect("parse prog320.bin");
    let prog_hash: [u8; 32] = pub_raw[0..32].try_into().unwrap();
    let read_f4 = |off: usize| -> [F; 4] {
        [
            F::from_le_bytes_checked(&pub_raw[off..off + 8]).unwrap(),
            F::from_le_bytes_checked(&pub_raw[off + 8..off + 16]).unwrap(),
            F::from_le_bytes_checked(&pub_raw[off + 16..off + 24]).unwrap(),
            F::from_le_bytes_checked(&pub_raw[off + 24..off + 32]).unwrap(),
        ]
    };
    let pub_in = PublicInputs {
        prog_hash,
        state_in: read_f4(32),
        state_out: read_f4(64),
        ctx: read_f4(96),
    };

    let t0 = Instant::now();
    let proof = InnerProof::from_bytes(&proof_raw, cfg).expect("decode inner_proof.bin");
    let vt = verify_inner_proof(&proof, &prog, &pub_in, cfg).expect("verify_inner_proof failed");
    let chal_disk = InnerChal::from_bytes(&chal_raw).expect("decode inner_chal.bin");
    assert_eq!(vt.inner_chal, chal_disk, "inner_chal.bin mismatch!");
    assert_eq!(vt.inner_chal_bytes, chal_raw, "inner_chal.bin bytes mismatch!");
    println!(
        "[VERIFY-INNER] PASS in {:.2} ms | perms={} ef3_muls={} inner_chal={} B",
        t0.elapsed().as_secs_f64() * 1000.0,
        vt.total_dm_gl20_perms,
        vt.total_ef3_muls,
        vt.inner_chal_bytes.len()
    );
}

fn cmd_self_test(args: &[String]) {
    let mut cfg = InnerWhirConfig::DEV_POW8;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--pow" && i + 1 < args.len() {
            cfg = parse_pow_arg(&args[i + 1]);
            i += 2;
        } else {
            i += 1;
        }
    }
    let t0 = Instant::now();
    field::self_test();
    fft::self_test();
    sha256::self_test();
    merkle::self_test();
    dm_gl20::self_test();
    run_defect_suite(cfg);
    println!(
        "[SELF-TEST] ALL PASS (field, fft, sha256+sha_ni, merkle, dm_gl20, inner_minivm rollup+fib+ZK+12/12 defects) in {:.1} ms",
        t0.elapsed().as_secs_f64() * 1000.0
    );
}

fn cmd_prove_recursive(args: &[String]) {
    let mut prog_name = "rollup".to_string();
    let mut ctx_hex =
        "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
    let mut zk_seed: u64 = 146965675547963;
    let mut in_cfg = InnerWhirConfig::PROD_128;
    let mut out_cfg = OuterWhirConfig::PROD_128;
    let mut out_dir = String::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--program" => { prog_name = args[i + 1].clone(); i += 2; }
            "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
            "--zk-seed" => { zk_seed = args[i + 1].parse().expect("bad --zk-seed"); i += 2; }
            "--pow" => {
                in_cfg = parse_pow_arg(&args[i + 1]);
                out_cfg = parse_outer_pow_arg(&args[i + 1]);
                i += 2;
            }
            "--out" => { out_dir = args[i + 1].clone(); i += 2; }
            other => panic!("unknown arg '{}'", other),
        }
    }

    let (prog, state_in, witnesses) = make_program_instance(&prog_name);
    let (trace, state_out, halt_cycle) =
        execute_trace(&prog, state_in, &witnesses).expect("execute_trace failed");
    let ctx_bytes = hex_decode(&ctx_hex);
    assert_eq!(ctx_bytes.len(), 32, "--ctx must be 32 bytes (64 hex chars)");
    let ctx_hash: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };

    // 1. Inner Full-ZK DM-GL20 WHIR prove + verify
    let t_in = Instant::now();
    let in_proof = prove_inner(&trace, &prog, &pub_in, zk_seed, in_cfg);
    let inner_prove_ms = t_in.elapsed().as_secs_f64() * 1000.0;

    let t_iv = Instant::now();
    let vt = verify_inner_proof(&in_proof, &prog, &pub_in, in_cfg)
        .expect("inner proof verification failed");
    let inner_verify_ms = t_iv.elapsed().as_secs_f64() * 1000.0;

    // 2. Build outer 8,192 x 64 recursive verifier AIR trace
    let outer_pub = OuterPubInputs { prog: prog.clone(), pub_in: pub_in.clone(), inner_cfg: in_cfg };
    let inner_chal_elems = vt.inner_chal.to_elems();
    let inner_chal_arr: [u8; INNER_CHAL_BYTES] = vt.inner_chal_bytes.as_slice().try_into().unwrap();
    let t_tr = Instant::now();
    let outer_tr = build_outer_trace(&in_proof, &vt, &prog, &pub_in, in_cfg);
    let trace_ms = t_tr.elapsed().as_secs_f64() * 1000.0;

    // 3. Outer Non-ZK M0=19 SHA256-WHIR prove + independent native verify
    let (out_proof, stats) = prove_outer(&outer_tr, &outer_pub, &inner_chal_elems, out_cfg);

    let t_ov = Instant::now();
    verify_outer_proof(&out_proof, &outer_pub, &inner_chal_elems, out_cfg)
        .expect("outer recursive proof self-verification failed!");
    let outer_verify_ms = t_ov.elapsed().as_secs_f64() * 1000.0;

    let peak_mb = read_peak_rss_kb().map(|k| k as f64 / 1024.0).unwrap_or(0.0);
    let e2e_ms = inner_prove_ms + inner_verify_ms + trace_ms + stats.ms_total;

    println!(
        "[PROVE-RECURSIVE] program={} halt_cycle={} in_pow={:?}/{:?} out_pow={:?}/{:?} | outer_proof={} B (head={} evals={} fin={} t0={} t1={} t2={}) | in={:.1}ms trace={:.1}ms out={:.1}ms (t0={:.0} zc={:.0} sh={:.0} r0={:.0} r1={:.0} r2={:.0} op={:.0}) | e2e={:.1}ms | verify={:.2}ms | peak_rss={:.1} MB",
        prog.name,
        halt_cycle,
        in_cfg.fold_pow, in_cfg.query_pow,
        out_cfg.fold_pow, out_cfg.query_pow,
        stats.total_bytes,
        stats.head_and_sc_bytes,
        stats.out_evals_bytes,
        stats.final_poly_bytes,
        stats.t0_bytes,
        stats.t1_bytes,
        stats.t2_bytes,
        inner_prove_ms,
        trace_ms,
        stats.ms_total,
        stats.ms_tree0,
        stats.ms_zc,
        stats.ms_sh,
        stats.ms_whir_r0,
        stats.ms_whir_r1,
        stats.ms_whir_r2_fin,
        stats.ms_openings,
        e2e_ms,
        outer_verify_ms,
        peak_mb
    );

    if !out_dir.is_empty() {
        export_outer_proof_files(
            Path::new(&out_dir),
            &prog.name,
            &out_proof,
            &outer_pub,
            &inner_chal_arr,
            out_cfg,
            &stats,
            inner_prove_ms,
            inner_verify_ms,
            outer_verify_ms,
        )
        .expect("export_outer_proof_files failed");
        println!("[PROVE-RECURSIVE] wrote outer_proof.bin + outer_proof.json + inputs to {}", out_dir);
    }
}

fn cmd_verify_recursive(args: &[String]) {
    let mut dir_str = String::new();
    let mut in_cfg = InnerWhirConfig::PROD_128;
    let mut out_cfg = OuterWhirConfig::PROD_128;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--in" | "--dir" => { dir_str = args[i + 1].clone(); i += 2; }
            "--pow" => {
                in_cfg = parse_pow_arg(&args[i + 1]);
                out_cfg = parse_outer_pow_arg(&args[i + 1]);
                i += 2;
            }
            other => panic!("unknown arg '{}'", other),
        }
    }
    assert!(!dir_str.is_empty(), "missing --in <dir>");
    let dir = Path::new(&dir_str);
    let proof_raw = fs::read(dir.join("outer_proof.bin")).expect("read outer_proof.bin");
    let pub96 = fs::read(dir.join("pub96.bin")).expect("read pub96.bin");
    let ctx32 = fs::read(dir.join("ctx32.bin")).expect("read ctx32.bin");
    let prog320 = fs::read(dir.join("prog320.bin")).expect("read prog320.bin");
    let chal_raw = fs::read(dir.join("inner_chal.bin")).expect("read inner_chal.bin");

    assert_eq!(pub96.len(), 96, "pub96.bin must be 96 B");
    assert_eq!(ctx32.len(), 32, "ctx32.bin must be 32 B");
    assert_eq!(chal_raw.len(), INNER_CHAL_BYTES, "inner_chal.bin must be {} B", INNER_CHAL_BYTES);

    let prog = Program::from_bytes("prog", &prog320).expect("parse prog320.bin");
    let prog_hash: [u8; 32] = pub96[0..32].try_into().unwrap();
    assert_eq!(prog.hash, prog_hash, "SHA256(prog320) != PROG_HASH in pub96.bin!");
    let read_f4 = |buf: &[u8], off: usize| -> [F; 4] {
        [
            F::from_le_bytes_checked(&buf[off..off + 8]).unwrap(),
            F::from_le_bytes_checked(&buf[off + 8..off + 16]).unwrap(),
            F::from_le_bytes_checked(&buf[off + 16..off + 24]).unwrap(),
            F::from_le_bytes_checked(&buf[off + 24..off + 32]).unwrap(),
        ]
    };
    let pub_in = PublicInputs {
        prog_hash,
        state_in: read_f4(&pub96, 32),
        state_out: read_f4(&pub96, 64),
        ctx: read_f4(&ctx32, 0),
    };
    let outer_pub = OuterPubInputs { prog, pub_in, inner_cfg: in_cfg };
    let chal_arr: [u8; INNER_CHAL_BYTES] = chal_raw.as_slice().try_into().unwrap();
    let chal = InnerChal::from_bytes(&chal_arr).expect("parse inner_chal.bin");
    let chal_elems = chal.to_elems();

    let t0 = Instant::now();
    let proof = OuterProof::from_bytes(&proof_raw, &outer_pub, &chal_arr, out_cfg)
        .expect("decode outer_proof.bin");
    verify_outer_proof(&proof, &outer_pub, &chal_elems, out_cfg)
        .expect("verify_outer_proof failed!");
    println!(
        "[VERIFY-RECURSIVE] PASS in {:.2} ms | outer_proof={} B | INNER_CHAL={} B",
        t0.elapsed().as_secs_f64() * 1000.0,
        proof_raw.len(),
        INNER_CHAL_BYTES
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  {} prove-inner --program rollup|fib [--pow 8|prod] [--ctx <64hex>] [--zk-seed <u64>] [--out <dir>]\n  {} verify-inner --dir <dir> [--pow 8|prod]\n  {} prove-recursive --program rollup|fib [--pow 8|prod] [--ctx <64hex>] [--zk-seed <u64>] [--out <dir>]\n  {} verify-recursive --in <dir> [--pow 8|prod]\n  {} self-test [--pow 8|prod]",
            args[0], args[0], args[0], args[0], args[0]
        );
        std::process::exit(1);
    }
    match args[1].as_str() {
        "prove-inner" => cmd_prove_inner(&args[2..]),
        "verify-inner" => cmd_verify_inner(&args[2..]),
        "prove-recursive" => cmd_prove_recursive(&args[2..]),
        "verify-recursive" => cmd_verify_recursive(&args[2..]),
        "self-test" => cmd_self_test(&args[2..]),
        other => {
            eprintln!("unknown subcommand '{}'", other);
            std::process::exit(1);
        }
    }
}
