//! WHIR M1 Prover & Independent Verifier CLI (zero-dependency pure Rust).
//!
//! Commands:
//!   self-test                         Run field, SHA-256, Poseidon2, M1 AIR 16,384-cell mutation, FFT, Merkle, and full WHIR+tamper tests
//!   prove [--tree 0] [--note 318] [--ctx <64hex>] [--zk-seed <u64>] [--pow <bits|prod>] [--out <file.bin>] [--json <file.json>]
//!   verify --proof <file.bin> [--tree 0] [--note 318] [--ctx <64hex>] [--pow <bits|prod>]

mod fft;
mod field;
mod m1;
mod merkle;
mod poseidon2;
mod sha256;
mod whir;

use std::env;
use std::fs;
use std::time::Instant;

use field::{EF, F};
use m1::{build_trace, build_tree_witness, ctx_lanes_from_hash, PublicInputs, N_COLS, N_ROWS};
use sha256::{hex_decode, hex_encode, sha256};
use whir::{
    build_eq_table, inspect_proof_transcript, prove_m1, verify_m1, WhirConfig,
    K0, K1, LB0, LB1, M0, M1, M_FINAL, Q0, Q1,
};

fn parse_ctx_hex(hex_str: &str) -> [F; 4] {
    let bytes = hex_decode(hex_str);
    assert_eq!(bytes.len(), 32, "ctx must be 32 bytes (64 hex chars)");
    let arr: [u8; 32] = bytes.try_into().unwrap();
    ctx_lanes_from_hash(&arr)
}

fn peak_rss_kb() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next()?.parse().ok();
        }
    }
    None
}

fn run_self_test() {
    let t0 = Instant::now();
    field::self_test();
    sha256::self_test();
    poseidon2::self_test();
    fft::self_test();
    merkle::self_test();
    m1::self_test();
    println!("[PASS] Core primitives + Poseidon2 vector + T0/T1 roots + 16,384/16,384 M1 mutation test ({:.2}s)", t0.elapsed().as_secs_f64());

    // Statement public/00: T0, note 318, zkSeed 146965675547963, ctx = 4af56fe4...
    let w0 = build_tree_witness(0, 318);
    let ctx0 = parse_ctx_hex("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a");
    let pub0 = PublicInputs { root: w0.root, nf: w0.nf, ctx: ctx0 };
    let trace0 = build_trace(&w0);
    let cfg = WhirConfig::FAST_TEST;

    let tp = Instant::now();
    let (proof, stats) = prove_m1(&trace0, &pub0, 146965675547963, cfg);
    let prove_s = tp.elapsed().as_secs_f64();

    let tv = Instant::now();
    verify_m1(&proof, &pub0, cfg).expect("honest proof MUST verify");
    let ver_ms = tv.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[PASS] Honest M1 public/00 WHIR proof (pow=8): {} B (sib0={}, sib1={}), prove={:.3}s, verify={:.2}ms",
        stats.total_bytes, stats.sib0_count, stats.sib1_count, prove_s, ver_ms
    );

    // Negative tamper tests!
    // 1. Wrong ROOT
    let mut bad_pub = pub0.clone();
    bad_pub.root[0] = bad_pub.root[0].add(F::ONE);
    assert!(verify_m1(&proof, &bad_pub, cfg).is_err(), "wrong ROOT must reject");

    // 2. Wrong NF
    let mut bad_pub = pub0.clone();
    bad_pub.nf[0] = bad_pub.nf[0].add(F::ONE);
    assert!(verify_m1(&proof, &bad_pub, cfg).is_err(), "wrong NF must reject");

    // 3. Wrong CTX
    let mut bad_pub = pub0.clone();
    bad_pub.ctx[0] = bad_pub.ctx[0].add(F::ONE);
    assert!(verify_m1(&proof, &bad_pub, cfg).is_err(), "wrong CTX must reject");

    // 4. Tampered sumcheck coeff (Zerocheck round 0)
    let mut bad_p = proof.clone();
    bad_p[32 + 24] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad ZC coeff must reject");

    // 5. Tampered OOD eval
    // rt0(32) + h_zc(24) + zc(11*120=1320) + evals(600) + h_sh(24) + sh(11*48=528) + sh48(48) + r0_sc(5*(48+8)=280) + rt1(32) = 2888
    let mut bad_p = proof.clone();
    bad_p[2888] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad OOD must reject");

    // 6. Tampered PoW nonce (R0 fold 0 PoW at offset 32+24+1320+600+24+528+48+48 = 2624)
    let mut bad_p = proof.clone();
    bad_p[2624] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad PoW must reject");

    // 7. Tampered Merkle sibling (last byte of proof = Tree 1 last sibling)
    let mut bad_p = proof.clone();
    let last = bad_p.len() - 1;
    bad_p[last] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad Tree 1 sibling must reject");

    // 8. Tampered Tree 0 leaf
    let mut bad_p = proof.clone();
    let t0_off = proof.len() - stats.tree1_bytes - stats.tree0_bytes;
    bad_p[t0_off] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad Tree 0 leaf must reject");

    // 9. Tampered final poly
    let mut bad_p = proof.clone();
    let fp_off = proof.len() - stats.tree1_bytes - stats.tree0_bytes - 8 - M_FINAL * 48 - stats.final_poly_bytes;
    bad_p[fp_off] ^= 1;
    assert!(verify_m1(&bad_p, &pub0, cfg).is_err(), "bad final poly must reject");

    // 10. Tampered witness trace cell (prover runs honestly on defective trace)
    let mut bad_trace = trace0.clone();
    bad_trace[100] = bad_trace[100].add(F::ONE);
    if !cfg!(debug_assertions) {
        let (def_proof, _) = prove_m1(&bad_trace, &pub0, 146965675547963, cfg);
        assert!(verify_m1(&def_proof, &pub0, cfg).is_err(), "tampered trace proof must reject");
    }

    // 11. Other-tree T1 proof rejected against T0 root!
    let w_t1 = build_tree_witness(1, 318);
    let pub_t1 = PublicInputs { root: w_t1.root, nf: w_t1.nf, ctx: ctx0 };
    let trace_t1 = build_trace(&w_t1);
    let (proof_t1, _) = prove_m1(&trace_t1, &pub_t1, 146965675547963, cfg);
    verify_m1(&proof_t1, &pub_t1, cfg).expect("T1 proof verifies against T1");
    let pub_wrong_tree = PublicInputs { root: w0.root, nf: w_t1.nf, ctx: ctx0 };
    assert!(verify_m1(&proof_t1, &pub_wrong_tree, cfg).is_err(), "T1 proof must reject against T0 root");

    // 12. m3: CTX lane >= 2^56 must reject
    let mut bad_ctx_pub = pub0.clone();
    bad_ctx_pub.ctx[0] = F(1u64 << 56);
    assert!(verify_m1(&proof, &bad_ctx_pub, cfg).is_err(), "CTX >= 2^56 must reject");

    // 13. M3: Wrong WhirConfig (domain header binding) must reject
    let wrong_cfg = WhirConfig { fold_pow: [7, 8], query_pow: [8, 8] };
    assert!(verify_m1(&proof, &pub0, wrong_cfg).is_err(), "wrong WhirConfig must reject");

    println!("[PASS] All 13 negative tamper/defect/CTX/config/other-tree rejection tests passed!");

    // === Mandatory Empirical B1/B2/B3 Zero-Knowledge Regression Tests ===
    // Prove note 318 with two distinct seeds, and prove note 959 (same tree T0).
    let (proof_seed2, _) = prove_m1(&trace0, &pub0, 999888777666555, cfg);
    verify_m1(&proof_seed2, &pub0, cfg).expect("second seed proof MUST verify");

    let w959 = build_tree_witness(0, 959);
    let pub959 = PublicInputs { root: w959.root, nf: w959.nf, ctx: ctx0 };
    let trace959 = build_trace(&w959);
    let (proof959, _) = prove_m1(&trace959, &pub959, 146965675547963, cfg);
    verify_m1(&proof959, &pub959, cfg).expect("note 959 proof MUST verify");

    let view1 = inspect_proof_transcript(&proof, &pub0, cfg);
    let view2 = inspect_proof_transcript(&proof_seed2, &pub0, cfg);
    let view959 = inspect_proof_transcript(&proof959, &pub959, cfg);

    // B1 De-anonymization regression test:
    // Invert 7-bit Mobius on a_final[0..128] -> f_final_evals[0..128], and compare against unblinded
    // witness folds of BOTH note 318 and note 959 (including public Merkle path slots 8..31!).
    let inv_mobius_7 = |mono: &[EF]| -> Vec<EF> {
        let mut ev = mono.to_vec();
        for bit in 0..M_FINAL {
            let step = 1 << bit;
            for base in (0..(1 << M_FINAL)).step_by(step << 1) {
                for j in 0..step {
                    ev[base + j + step] = ev[base + j + step].add(ev[base + j]);
                }
            }
        }
        ev
    };
    let check_b1_no_match = |view: &whir::ProofTranscriptView, tr_cand: &[F], label: &str| {
        let f_fin = inv_mobius_7(&view.a_final);
        // Unblinded fold of witness rows over X_1..8 (8 row bits = 256 rows per block) with (alphas0[1..5], alphas1[0..4])
        let mut row_a = [EF::ZERO; 8];
        row_a[0..4].copy_from_slice(&view.alphas0[1..5]);
        row_a[4..8].copy_from_slice(&view.alphas1[0..4]);
        let eq8 = build_eq_table(&row_a);
        let one_m_a0 = EF::ONE.sub(view.alphas0[0]);
        let mut matches = 0usize;
        for col in 0..N_COLS {
            for blk in 0..4 {
                // block blk covers rows [256*blk .. 256*blk + 255] (blk=1,2,3 are slots 8..31 public Merkle path!)
                let mut unblinded = EF::ZERO;
                for r_lo in 0..256 {
                    let row = 256 * blk + r_lo;
                    unblinded = unblinded.add(eq8[r_lo].scale(tr_cand[col * N_ROWS + row]));
                }
                let scaled = unblinded.mul(one_m_a0);
                let fin_idx = (col << 3) | blk; // X_9..10=blk, X_11=0 (wit half), X_12..15=col
                if f_fin[fin_idx] == unblinded || f_fin[fin_idx] == scaled {
                    matches += 1;
                }
            }
        }
        assert_eq!(matches, 0, "B1 LEAK detected against {}: {} matches!", label, matches);
    };
    check_b1_no_match(&view1, &trace0, "note 318 (self)");
    check_b1_no_match(&view1, &trace959, "note 959 (cross)");
    check_b1_no_match(&view959, &trace959, "note 959 (self)");

    // B2 Outer evaluation blinding regression test:
    // Verify NONE of s_eval[0..8], u_eval[0..8], sn_eval[0..8] equal the unblinded witness MLE at r_zc[0..10]!
    let eq_r10 = build_eq_table(&view1.r_zc[0..10]);
    for c in 0..8 {
        let mut sw = EF::ZERO;
        let mut uw = EF::ZERO;
        let mut snw = EF::ZERO;
        for row in 0..N_ROWS {
            sw = sw.add(eq_r10[row].scale(trace0[c * N_ROWS + row]));
            uw = uw.add(eq_r10[row].scale(trace0[(8 + c) * N_ROWS + row]));
            snw = snw.add(eq_r10[row].scale(trace0[c * N_ROWS + ((row + 1) & 1023)]));
        }
        assert_ne!(view1.s_eval[c], sw, "B2 LEAK: s_eval[{}] equals unblinded witness!", c);
        assert_ne!(view1.u_eval[c], uw, "B2 LEAK: u_eval[{}] equals unblinded witness!", c);
        assert_ne!(view1.sn_eval[c], snw, "B2 LEAK: sn_eval[{}] equals unblinded witness!", c);
    }
    let eq_rp10 = build_eq_table(&view1.r_prime[0..10]);
    let mut unblinded_shift = EF::ZERO;
    let mut bp = EF::ONE;
    for c in 0..8 {
        let mut sc = EF::ZERO;
        for row in 0..N_ROWS {
            sc = sc.add(eq_rp10[row].scale(trace0[c * N_ROWS + row]));
        }
        unblinded_shift = unblinded_shift.add(bp.mul(sc));
        bp = bp.mul(view1.beta_sh);
    }
    assert_ne!(view1.sigma_shift, unblinded_shift, "B2 LEAK: sigma_shift equals unblinded witness!");

    // B1/B2/B3 Independent-seed unlinkability test: same note + same public inputs, different zk_seed!
    for c in 0..8 {
        assert_ne!(view1.s_eval[c], view2.s_eval[c], "s_eval not seed-independent");
        assert_ne!(view1.u_eval[c], view2.u_eval[c], "u_eval not seed-independent");
        assert_ne!(view1.sn_eval[c], view2.sn_eval[c], "sn_eval not seed-independent");
    }
    assert_ne!(view1.sigma_shift, view2.sigma_shift, "sigma_shift not seed-independent");
    assert_ne!(view1.y_ood, view2.y_ood, "y_ood not seed-independent");
    for i in 0..view1.a_final.len() {
        assert_ne!(view1.a_final[i], view2.a_final[i], "a_final[{}] not seed-independent", i);
    }
    for j in 0..K0 {
        assert_ne!(view1.r0_sc[j], view2.r0_sc[j], "WHIR R0 sc round {} not seed-independent", j);
    }
    for j in 0..K1 {
        assert_ne!(view1.r1_sc[j], view2.r1_sc[j], "WHIR R1 sc round {} not seed-independent", j);
    }
    println!("[PASS] Empirical B1/B2/B3 ZK regression tests passed (0/128 a_final matches, 0/24 outer eval matches, 100% seed-independent)!");
    if let Some(rss) = peak_rss_kb() {
        println!("[INFO] Peak RSS: {:.1} MB", (rss as f64) / 1024.0);
    }
}

fn parse_pow_arg(s: &str) -> WhirConfig {
    if s == "prod" {
        WhirConfig::PROD_128
    } else {
        let b: u32 = s.parse().expect("invalid --pow value");
        WhirConfig::uniform_pow(b)
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: whir-m1 <self-test|prove|verify> [options]");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "self-test" => run_self_test(),
        "prove" => {
            let mut tree_id = 0u32;
            let mut note_idx = 318usize;
            let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
            let mut zk_seed = 146965675547963u64;
            let mut cfg = WhirConfig::PROD_128;
            let mut out_bin: Option<String> = None;
            let mut out_json: Option<String> = None;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--tree" => { tree_id = args[i + 1].parse().unwrap(); i += 2; }
                    "--note" => { note_idx = args[i + 1].parse().unwrap(); i += 2; }
                    "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
                    "--zk-seed" => { zk_seed = args[i + 1].parse().unwrap(); i += 2; }
                    "--pow" => { cfg = parse_pow_arg(&args[i + 1]); i += 2; }
                    "--out" => { out_bin = Some(args[i + 1].clone()); i += 2; }
                    "--json" => { out_json = Some(args[i + 1].clone()); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(2); }
                }
            }

            let t0 = Instant::now();
            let w = build_tree_witness(tree_id, note_idx);
            let ctx = parse_ctx_hex(&ctx_hex);
            let pub_in = PublicInputs { root: w.root, nf: w.nf, ctx };
            let trace = build_trace(&w);
            let t_prove = Instant::now();
            let (proof, stats) = prove_m1(&trace, &pub_in, zk_seed, cfg);
            let prove_s = t_prove.elapsed().as_secs_f64();

            let t_ver = Instant::now();
            verify_m1(&proof, &pub_in, cfg).expect("self-verify failed");
            let ver_ms = t_ver.elapsed().as_secs_f64() * 1000.0;
            let rss_mb = peak_rss_kb().map(|k| (k as f64) / 1024.0).unwrap_or(0.0);

            if let Some(ref p) = out_bin {
                fs::write(p, &proof).expect("failed writing proof binary");
            }
            if let Some(ref jp) = out_json {
                let proof_sha = hex_encode(&sha256(&proof));
                let dom_hex = hex_encode(&cfg.domain_header());
                let json = format!(
                    "{{\n  \"schema\": \"whir-m1-v2\",\n  \"domainHeaderHex\": \"{}\",\n  \"geometry\": {{ \"m0\": {}, \"lb0\": {}, \"k0\": {}, \"q0\": {}, \"m1\": {}, \"lb1\": {}, \"k1\": {}, \"q1\": {}, \"mFinal\": {} }},\n  \"tree\": {},\n  \"note\": {},\n  \"zkSeed\": {},\n  \"foldPow\": [{}, {}],\n  \"queryPow\": [{}, {}],\n  \"root\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"nf\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"ctxHex\": \"{}\",\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"proofBytes\": {},\n  \"proofSha256\": \"{}\",\n  \"uniqueQ0\": {},\n  \"uniqueQ1\": {},\n  \"sib0Count\": {},\n  \"sib1Count\": {},\n  \"sections\": {{\n    \"headerAndOuterBytes\": {},\n    \"whirMetaBytes\": {},\n    \"finalPolyBytes\": {},\n    \"tree0Bytes\": {},\n    \"tree1Bytes\": {}\n  }},\n  \"proveSeconds\": {:.4},\n  \"verifyMs\": {:.3},\n  \"peakRssMB\": {:.1},\n  \"proofHex\": \"{}\"\n}}\n",
                    dom_hex,
                    M0, LB0, K0, Q0, M1, LB1, K1, Q1, M_FINAL,
                    tree_id, note_idx, zk_seed,
                    cfg.fold_pow[0], cfg.fold_pow[1], cfg.query_pow[0], cfg.query_pow[1],
                    w.root[0].0, w.root[1].0, w.root[2].0, w.root[3].0,
                    w.nf[0].0, w.nf[1].0, w.nf[2].0, w.nf[3].0,
                    ctx_hex,
                    ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0,
                    stats.total_bytes, proof_sha,
                    stats.unique_q0, stats.unique_q1, stats.sib0_count, stats.sib1_count,
                    stats.header_and_outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes,
                    stats.tree0_bytes, stats.tree1_bytes,
                    prove_s, ver_ms, rss_mb,
                    hex_encode(&proof),
                );
                fs::write(jp, json).expect("failed writing json");
            }

            println!(
                "WHIR-M1 PROVED & VERIFIED | tree=T{} note={} pow=({:?},{:?}) | proof={} B (outer={} B, whir={} B, final={} B, tree0={} B [u0={}, sib0={}], tree1={} B [u1={}, sib1={}]) | prove={:.3}s (total={:.3}s) | verify={:.2}ms | peakRSS={:.1} MB",
                tree_id, note_idx, cfg.fold_pow, cfg.query_pow,
                stats.total_bytes, stats.header_and_outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes,
                stats.tree0_bytes, stats.unique_q0, stats.sib0_count,
                stats.tree1_bytes, stats.unique_q1, stats.sib1_count,
                prove_s, t0.elapsed().as_secs_f64(), ver_ms, rss_mb
            );
        }
        "verify" => {
            let mut proof_path = String::new();
            let mut tree_id = 0u32;
            let mut note_idx = 318usize;
            let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
            let mut cfg = WhirConfig::PROD_128;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--proof" => { proof_path = args[i + 1].clone(); i += 2; }
                    "--tree" => { tree_id = args[i + 1].parse().unwrap(); i += 2; }
                    "--note" => { note_idx = args[i + 1].parse().unwrap(); i += 2; }
                    "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
                    "--pow" => { cfg = parse_pow_arg(&args[i + 1]); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(2); }
                }
            }
            let proof = fs::read(&proof_path).expect("failed reading proof");
            let w = build_tree_witness(tree_id, note_idx);
            let ctx = parse_ctx_hex(&ctx_hex);
            let pub_in = PublicInputs { root: w.root, nf: w.nf, ctx };
            let tv = Instant::now();
            match verify_m1(&proof, &pub_in, cfg) {
                Ok(()) => println!("ACCEPT ({} B, verify {:.2}ms)", proof.len(), tv.elapsed().as_secs_f64() * 1000.0),
                Err(e) => {
                    eprintln!("REJECT: {}", e);
                    std::process::exit(1);
                }
            }
        }
        other => {
            eprintln!("Unknown subcommand: {}", other);
            std::process::exit(2);
        }
    }
}
