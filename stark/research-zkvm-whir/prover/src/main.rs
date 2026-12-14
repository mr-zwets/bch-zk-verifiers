mod fft;
mod field;
mod merkle;
mod minivm;
mod sha256;
mod whir_vm;

use std::env;
use std::fs;
use std::time::Instant;

use field::{EF, F};
use minivm::{
    ctx_lanes_from_hash, execute_trace, program_fibonacci, program_rollup_transfer,
    verify_trace_direct, Program, PublicInputs, N_COLS, N_ROWS, N_STEPS, OP_WIT,
};
use whir_vm::{prove_minivm, verify_minivm, WhirConfig};

fn parse_hex32(s: &str) -> Result<[u8; 32], String> {
    let s = s.trim();
    if s.len() != 64 {
        return Err(format!("expected 64 hex chars, got {}", s.len()));
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)
            .map_err(|_| format!("invalid hex at byte {}", i))?;
    }
    Ok(out)
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{:02x}", b));
    }
    s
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

fn make_program_instance(which: &str) -> (Program, [F; 4], Vec<F>) {
    match which {
        "rollup" | "p1" => {
            // Program 1: Rollup 3-account balance transfer + conservation + range checks + x^7 state root
            // bal_A = 500, bal_B = 200, bal_C = 100, root_in = 0x123456789abcdef0
            // Private witness: amt1 = 150 (A->B), amt2 = 120 (B->C)
            // Expected post-state: bal_A' = 350, bal_B' = 230, bal_C' = 220, root_out = MIX^3(...)
            let prog = program_rollup_transfer();
            let state_in = [F(500), F(200), F(100), F(0x123456789abcdef0)];
            let witnesses = vec![F(150), F(120)];
            (prog, state_in, witnesses)
        }
        "fib" | "p2" => {
            // Program 2: Iterated Fibonacci + F_N*F_{N+1} + x^7 sponge digest (N = 8)
            // Expected post-state: F_8 = 21, F_9 = 34, 21*34 = 714, digest(...)
            let prog = program_fibonacci();
            let state_in = [F(0), F(1), F(8), F(0x4243482032303236)];
            let witnesses = vec![];
            (prog, state_in, witnesses)
        }
        other => panic!("unknown program '{}': expected 'rollup' or 'fib'", other),
    }
}

fn cmd_prove(args: &[String]) {
    let mut prog_name = "rollup".to_string();
    let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
    let mut zk_seed: u64 = 146965675547963;
    let mut pow_bits: u32 = 25;
    let mut out_path = String::new();
    let mut json_path = String::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--program" => { prog_name = args[i + 1].clone(); i += 2; }
            "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
            "--zk-seed" => { zk_seed = args[i + 1].parse().unwrap(); i += 2; }
            "--pow" => { pow_bits = args[i + 1].parse().unwrap(); i += 2; }
            "--out" => { out_path = args[i + 1].clone(); i += 2; }
            "--json" => { json_path = args[i + 1].clone(); i += 2; }
            other => panic!("unknown arg {}", other),
        }
    }

    let (prog, state_in, witnesses) = make_program_instance(&prog_name);
    let (trace, state_out, halt_cycle) = execute_trace(&prog, state_in, &witnesses).expect("execute_trace failed");
    let ctx_hash = parse_hex32(&ctx_hex).expect("bad --ctx");
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let pub_in = PublicInputs {
        prog_hash: prog.hash,
        state_in,
        state_out,
        ctx,
    };
    let cfg = WhirConfig::uniform_pow(pow_bits);

    let t0 = Instant::now();
    let (proof, stats) = prove_minivm(&trace, &prog, &pub_in, zk_seed, cfg);
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    verify_minivm(&proof, &prog, &pub_in, cfg).expect("self-verify failed!");
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let peak_mb = read_peak_rss_kb().map(|k| k as f64 / 1024.0).unwrap_or(0.0);
    println!(
        "[PROVE] program={} halt_cycle={} pow={} proof={} B (outer={} whir={} fin={} t0={} q0={} sib0={}) prove={:.1} ms verify={:.2} ms peak_rss={:.1} MB",
        prog.name, halt_cycle, pow_bits, stats.total_bytes,
        stats.outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes, stats.tree0_bytes,
        stats.unique_q0, stats.sib0_count, prove_ms, verify_ms, peak_mb
    );
    println!("  PROG_HASH = {}", to_hex(&prog.hash));
    println!("  STATE_IN  = {:?}", state_in.map(|x| x.0));
    println!("  STATE_OUT = {:?}", state_out.map(|x| x.0));

    if !out_path.is_empty() {
        fs::write(&out_path, &proof).expect("write proof");
    }
    if !json_path.is_empty() {
        let json = format!(
            "{{\n  \"program\": \"{}\",\n  \"haltCycle\": {},\n  \"powBits\": {},\n  \"proofBytes\": {},\n  \"uniqueQ0\": {},\n  \"sib0Count\": {},\n  \"proveMs\": {:.2},\n  \"verifyMs\": {:.3},\n  \"peakRssMB\": {:.2},\n  \"progHashHex\": \"{}\",\n  \"progBytesHex\": \"{}\",\n  \"stateIn\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"stateOut\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"ctxHex\": \"{}\",\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"]\n}}\n",
            prog.name, halt_cycle, pow_bits, stats.total_bytes,
            stats.unique_q0, stats.sib0_count, prove_ms, verify_ms, peak_mb,
            to_hex(&prog.hash), to_hex(&prog.bytes),
            state_in[0].0, state_in[1].0, state_in[2].0, state_in[3].0,
            state_out[0].0, state_out[1].0, state_out[2].0, state_out[3].0,
            ctx_hex,
            ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0,
        );
        fs::write(&json_path, json).expect("write json");
    }
}

fn cmd_test(args: &[String]) {
    let mut pow_bits: u32 = 8;
    for i in 0..args.len() {
        if args[i] == "--pow" && i + 1 < args.len() {
            pow_bits = args[i + 1].parse().unwrap();
        }
    }
    let cfg = WhirConfig::uniform_pow(pow_bits);
    let ctx_hash = parse_hex32("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a").unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let alpha = EF([F(123456789), F(987654321), F(555555555)]);

    println!("=== MiniVM-v1 Full Soundness, Single-Cell Mutation & Tamper Suite (pow={}) ===", pow_bits);

    let mut proofs = Vec::new();
    let mut progs = Vec::new();
    let mut pubs = Vec::new();

    for (idx, pname) in ["rollup", "fib"].iter().enumerate() {
        let (prog, state_in, witnesses) = make_program_instance(pname);
        let (trace, state_out, halt_cycle) = execute_trace(&prog, state_in, &witnesses).unwrap();
        verify_trace_direct(&trace, &prog, &state_in, &state_out, alpha)
            .expect("direct AIR check failed");

        // 1. Single-cell mutation sweep across ALL 32 columns!
        let mut tested_cells = 0usize;
        let mut rejected_cells = 0usize;
        for row in 0..N_STEPS {
            let pc = trace[8 * N_ROWS + row].0 as usize;
            let op = prog.instrs[pc].op;
            for col in 0..N_COLS {
                // Skip private witness output cell `res` on OP_WIT (by design free witness, checked by downstream instructions!)
                if col == 29 && op == OP_WIT {
                    continue;
                }
                // Wait: what about r4..r7 at final row 63? Those are constrained by row 62 -> row 63 transition!
                let mut bad_trace = trace.clone();
                bad_trace[col * N_ROWS + row] = bad_trace[col * N_ROWS + row].add(F::ONE);
                tested_cells += 1;
                if verify_trace_direct(&bad_trace, &prog, &state_in, &state_out, alpha).is_err() {
                    rejected_cells += 1;
                } else {
                    panic!("UNDER-CONSTRAINED CELL! prog={} row={} (pc={}, op={}) col={}", prog.name, row, pc, op, col);
                }
            }
        }
        println!(
            "  [PASS] {} single-cell mutation sweep: {}/{} cells rejected (0 unconstrained!)",
            prog.name, rejected_cells, tested_cells
        );

        // 2. Full 1-round WHIR prove + verify
        let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
        let t0 = Instant::now();
        let (proof, stats) = prove_minivm(&trace, &prog, &pub_in, 1000 + idx as u64, cfg);
        let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let t1 = Instant::now();
        verify_minivm(&proof, &prog, &pub_in, cfg).expect("valid proof rejected!");
        let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
        println!(
            "  [PASS] {} WHIR prove+verify: {} B | halt_cycle={} | prove={:.1} ms | verify={:.2} ms | STATE_OUT={:?}",
            prog.name, stats.total_bytes, halt_cycle, prove_ms, verify_ms, state_out.map(|x| x.0)
        );
        proofs.push(proof);
        progs.push(prog);
        pubs.push(pub_in);
    }

    // 3. Rollup underflow rejection check (Alice has 500, tries to transfer 600!)
    {
        let (prog, state_in, _) = make_program_instance("rollup");
        let bad_wit = vec![F(600), F(100)];
        let res = execute_trace(&prog, state_in, &bad_wit);
        assert!(res.is_err(), "underflow transfer must fail execution!");
        println!("  [PASS] Rollup balance underflow (amt1=600 > bal_A=500) rejected: {}", res.unwrap_err());
    }

    // 4. Cross-program & public-input tamper checks
    {
        // Cross-program: Program 1 proof verified with Program 2
        assert!(verify_minivm(&proofs[0], &progs[1], &pubs[0], cfg).is_err());
        assert!(verify_minivm(&proofs[0], &progs[1], &pubs[1], cfg).is_err());
        println!("  [PASS] Cross-program substitution (P1 proof vs P2 prog/hash) rejected");

        // Wrong PROG_HASH
        let mut bad_pub = pubs[0].clone();
        bad_pub.prog_hash[0] ^= 1;
        assert!(verify_minivm(&proofs[0], &progs[0], &bad_pub, cfg).is_err());
        println!("  [PASS] Tampered PROG_HASH rejected");

        // Wrong STATE_IN
        let mut bad_pub = pubs[0].clone();
        bad_pub.state_in[0] = bad_pub.state_in[0].add(F::ONE);
        assert!(verify_minivm(&proofs[0], &progs[0], &bad_pub, cfg).is_err());
        println!("  [PASS] Tampered STATE_IN rejected");

        // Wrong STATE_OUT
        let mut bad_pub = pubs[0].clone();
        bad_pub.state_out[0] = bad_pub.state_out[0].add(F::ONE);
        assert!(verify_minivm(&proofs[0], &progs[0], &bad_pub, cfg).is_err());
        println!("  [PASS] Tampered STATE_OUT rejected");

        // Wrong CTX
        let mut bad_pub = pubs[0].clone();
        bad_pub.ctx[0] = bad_pub.ctx[0].add(F::ONE);
        assert!(verify_minivm(&proofs[0], &progs[0], &bad_pub, cfg).is_err());
        println!("  [PASS] Tampered CTX rejected");

        // Tampered proof bytes across 8 distinct regions
        let offsets = [0usize, 32, 100, 1450, 2600, 3500, proofs[0].len() - 500, proofs[0].len() - 1];
        for &off in &offsets {
            let mut bad_p = proofs[0].clone();
            bad_p[off] ^= 0x01;
            assert!(verify_minivm(&bad_p, &progs[0], &pubs[0], cfg).is_err(), "tampered byte at {} accepted!", off);
        }
        println!("  [PASS] Tampered proof bytes at {} distinct regions all rejected", offsets.len());
    }

    // 5. Verify exact Program 2 Fibonacci arithmetic
    assert_eq!(pubs[1].state_out[0].0, 21, "F_8 != 21");
    assert_eq!(pubs[1].state_out[1].0, 34, "F_9 != 34");
    assert_eq!(pubs[1].state_out[2].0, 714, "F_8 * F_9 != 714");
    // Verify exact Program 1 Rollup balances
    assert_eq!(pubs[0].state_out[0].0, 350, "bal_A' != 350");
    assert_eq!(pubs[0].state_out[1].0, 230, "bal_B' != 230");
    assert_eq!(pubs[0].state_out[2].0, 220, "bal_C' != 220");
    assert_eq!(
        pubs[0].state_out[0].0 + pubs[0].state_out[1].0 + pubs[0].state_out[2].0,
        pubs[0].state_in[0].0 + pubs[0].state_in[1].0 + pubs[0].state_in[2].0,
        "conservation violated!"
    );

    println!("=== ALL MINIVM-V1 RUST PROVER + VERIFIER + SOUNDNESS TESTS PASSED! ===");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: minivm-whir <prove|test> [options]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "prove" => cmd_prove(&args[2..]),
        "test" => cmd_test(&args[2..]),
        other => {
            eprintln!("Unknown command '{}'", other);
            std::process::exit(1);
        }
    }
}
