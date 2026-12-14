//! Standalone zero-dependency Rust prover & independent verifier for Track 2A:
//! Clean-Sheet Compressed M1 (`D13-d7-3ph`, M0 = 13, 1-Round WHIR k0 = 6, m_final = 7).

mod fft;
mod field;
mod m1_compact;
mod merkle;
mod poseidon2;
mod sha256;
mod whir_compact;

use std::time::Instant;
use m1_compact::{build_trace_compact, build_tree_witness, ctx_lanes_from_hash, PublicInputs};
use sha256::hex_decode;
use whir_compact::{prove_compact, verify_compact, WhirCompactConfig};

fn bench_config(label: &str, cfg: WhirCompactConfig, trace: &[field::F], pub_in: &PublicInputs, seed: u64) {
    let t0 = Instant::now();
    let (proof, stats) = prove_compact(trace, pub_in, seed, cfg);
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // Average verify time over 20 runs for clean measurement
    let mut tv_min = f64::MAX;
    let mut tv_sum = 0.0;
    let iters = 20;
    for _ in 0..iters {
        let tv = Instant::now();
        verify_compact(&proof, pub_in, cfg).expect("Independent verification failed!");
        let dt = tv.elapsed().as_secs_f64() * 1000.0;
        if dt < tv_min { tv_min = dt; }
        tv_sum += dt;
    }
    let verify_ms = tv_sum / (iters as f64);

    println!(
        "{:<22} | proof={:>6} B ({:.2} KiB) | outer={:>4} B | meta={:>3} B | fp={:>4} B | t0={:>6} B (u0={}, sib0={:>3}) | prove={:>8.1} ms | verify={:.3} ms (min {:.3} ms)",
        label,
        stats.total_bytes,
        stats.total_bytes as f64 / 1024.0,
        stats.outer_bytes,
        stats.whir_meta_bytes,
        stats.final_poly_bytes,
        stats.tree0_bytes,
        stats.unique_q0,
        stats.sib0_count,
        prove_ms,
        verify_ms,
        tv_min,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("all");

    if cmd == "self-test" || cmd == "all" {
        println!("=== Running Self-Test Suite (D13-d7-3ph, M0 = 13, 1-Round WHIR) ===");
        field::self_test();
        println!("  [OK] field (Goldilocks + EF3)");
        sha256::self_test();
        println!("  [OK] sha256 + PowHasher");
        poseidon2::self_test();
        println!("  [OK] poseidon2 (Plonky3 Gl-8 test vector)");
        fft::self_test();
        println!("  [OK] fft + Mobius");
        merkle::self_test();
        println!("  [OK] merkle pruned multiproof");
        m1_compact::self_test();
        whir_compact::self_test();
        println!("ALL SELF-TESTS PASSED!\n");
    }

    if cmd == "bench" || cmd == "bench-prod" || cmd == "all" {
        // Real public/00 statement from zk-verifier-bench/stark/statements/private-spend/statements.json
        let w = build_tree_witness(0, 318);
        let ctx_h: [u8; 32] = hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
            .try_into()
            .unwrap();
        let pub_in = PublicInputs {
            root: w.root,
            nf: w.nf,
            ctx: ctx_lanes_from_hash(&ctx_h),
        };
        let trace = build_trace_compact(&w);
        let seed = 146965675547963u64;

        println!("=== Benchmarking Real public/00 (T0 note 318) ===");
        bench_config("TEST_LB12_Q17 (pow8)", WhirCompactConfig::TEST_LB12_Q17, &trace, &pub_in, seed);
        bench_config("FAST_LB11_Q19 (24/26)", WhirCompactConfig::FAST_LB11_Q19, &trace, &pub_in, seed);
        bench_config("FAST_LB12_Q18 (25/25)", WhirCompactConfig::FAST_LB12_Q18, &trace, &pub_in, seed);
        if cmd == "bench-prod" || cmd == "all" {
            bench_config("PROD_LB12_Q17 (27/28)", WhirCompactConfig::PROD_LB12_Q17, &trace, &pub_in, seed);
        }
    }
}
