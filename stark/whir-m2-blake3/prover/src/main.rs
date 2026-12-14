mod field;
mod sha256;
mod fft;
mod merkle;
mod blake3_m2;
mod gkr_logup;
mod whir_m2;

use std::env;
use std::fs;
use std::time::Instant;

use blake3_m2::{
    build_m2_trace, build_m2_witness, ctx_lanes_from_hash, words_to_bytes32, PublicInputs,
};
use sha256::{hex_decode, hex_encode};
use whir_m2::{prove_m2, verify_m2, M2WhirConfig};

fn usage() -> ! {
    eprintln!("whir-m2-blake3-prover (100% hash-only, zero Poseidon2, 128-bit Johnson soundness)");
    eprintln!("Usage:");
    eprintln!("  whir-m2-blake3-prover self-test");
    eprintln!("  whir-m2-blake3-prover prove [--tree N] [--note N] [--ctx HEX64] [--zk-seed N] [--pow N | --pow-prod] [--out FILE] [--json FILE]");
    eprintln!("  whir-m2-blake3-prover verify --proof FILE --root HEX64 --nf HEX64 --ctx HEX64 [--pow N | --pow-prod]");
    std::process::exit(1);
}

fn parse_u32_words_hex(hex: &str) -> [u32; 8] {
    let b = hex_decode(hex);
    assert_eq!(b.len(), 32, "expected 64-char hex (32 bytes)");
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
    }
    match args[1].as_str() {
        "self-test" => {
            let t0 = Instant::now();
            field::self_test();
            sha256::self_test();
            fft::self_test();
            merkle::self_test();
            blake3_m2::self_test();
            gkr_logup::self_test();
            whir_m2::self_test();
            println!("ALL SELF-TESTS PASSED in {:.2} s!", t0.elapsed().as_secs_f64());
        }
        "prove" => {
            let mut tree_id: u64 = 0;
            let mut note_idx: u64 = 318;
            let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
            let mut zk_seed: u64 = 146965675547963;
            let mut cfg = M2WhirConfig::FAST_TEST;
            let mut out_path: Option<String> = None;
            let mut json_path: Option<String> = None;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--tree" => { i += 1; tree_id = args[i].parse().unwrap(); }
                    "--note" => { i += 1; note_idx = args[i].parse().unwrap(); }
                    "--ctx" => { i += 1; ctx_hex = args[i].clone(); }
                    "--zk-seed" => { i += 1; zk_seed = args[i].parse().unwrap(); }
                    "--pow" => { i += 1; cfg = M2WhirConfig::uniform_pow(args[i].parse().unwrap()); }
                    "--pow-prod" => { cfg = M2WhirConfig::PROD_128; }
                    "--out" => { i += 1; out_path = Some(args[i].clone()); }
                    "--json" => { i += 1; json_path = Some(args[i].clone()); }
                    other => { eprintln!("unknown arg: {}", other); usage(); }
                }
                i += 1;
            }

            let wit = build_m2_witness(tree_id, note_idx);
            let ctx_h: [u8; 32] = hex_decode(&ctx_hex).try_into().expect("ctx must be 32 bytes hex");
            let pub_in = PublicInputs {
                root: wit.root,
                nf: wit.nf,
                ctx: ctx_lanes_from_hash(&ctx_h),
            };
            let trace = build_m2_trace(&wit);

            let t0 = Instant::now();
            let (proof, stats) = prove_m2(&trace, &pub_in, zk_seed, cfg);
            let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let tv = Instant::now();
            verify_m2(&proof, &pub_in, cfg).expect("generated proof failed native verify_m2!");
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            if let Some(p) = &out_path {
                fs::write(p, &proof).expect("failed to write proof");
            }
            let root_hex = hex_encode(&words_to_bytes32(&pub_in.root));
            let nf_hex = hex_encode(&words_to_bytes32(&pub_in.nf));
            let json = format!(
                "{{\n  \"tree\": {},\n  \"note\": {},\n  \"zkSeed\": {},\n  \"foldPow\": {},\n  \"queryPow\": {},\n  \"rootHex\": \"{}\",\n  \"nfHex\": \"{}\",\n  \"ctxHex\": \"{}\",\n  \"rootWords\": {:?},\n  \"nfWords\": {:?},\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"proofBytes\": {},\n  \"gkrBytes\": {},\n  \"outerBytes\": {},\n  \"whirMetaBytes\": {},\n  \"finalPolyBytes\": {},\n  \"tree0Bytes\": {},\n  \"tree1Bytes\": {},\n  \"tree2Bytes\": {},\n  \"uniqueQ\": {:?},\n  \"sibCounts\": {:?},\n  \"proveMs\": {:.1},\n  \"verifyMs\": {:.2}\n}}\n",
                tree_id, note_idx, zk_seed, cfg.fold_pow, cfg.query_pow,
                root_hex, nf_hex, ctx_hex,
                pub_in.root, pub_in.nf,
                pub_in.ctx[0].0, pub_in.ctx[1].0, pub_in.ctx[2].0, pub_in.ctx[3].0,
                stats.total_bytes, stats.gkr_bytes, stats.outer_bytes, stats.whir_meta_bytes,
                stats.final_poly_bytes, stats.tree0_bytes, stats.tree1_bytes, stats.tree2_bytes,
                stats.unique_q, stats.sib_counts, prove_ms, verify_ms
            );
            if let Some(jp) = &json_path {
                fs::write(jp, &json).expect("failed to write json");
            }
            println!("{}", json);
        }
        "verify" => {
            let mut proof_path = String::new();
            let mut root_hex = String::new();
            let mut nf_hex = String::new();
            let mut ctx_hex = String::new();
            let mut cfg = M2WhirConfig::FAST_TEST;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--proof" => { i += 1; proof_path = args[i].clone(); }
                    "--root" => { i += 1; root_hex = args[i].clone(); }
                    "--nf" => { i += 1; nf_hex = args[i].clone(); }
                    "--ctx" => { i += 1; ctx_hex = args[i].clone(); }
                    "--pow" => { i += 1; cfg = M2WhirConfig::uniform_pow(args[i].parse().unwrap()); }
                    "--pow-prod" => { cfg = M2WhirConfig::PROD_128; }
                    other => { eprintln!("unknown arg: {}", other); usage(); }
                }
                i += 1;
            }
            let proof = fs::read(&proof_path).expect("failed to read proof");
            let ctx_h: [u8; 32] = hex_decode(&ctx_hex).try_into().expect("ctx 32B");
            let pub_in = PublicInputs {
                root: parse_u32_words_hex(&root_hex),
                nf: parse_u32_words_hex(&nf_hex),
                ctx: ctx_lanes_from_hash(&ctx_h),
            };
            let t0 = Instant::now();
            match verify_m2(&proof, &pub_in, cfg) {
                Ok(()) => println!("VERIFIED OK in {:.2} ms ({} B)", t0.elapsed().as_secs_f64() * 1000.0, proof.len()),
                Err(e) => {
                    eprintln!("VERIFY FAILED: {}", e);
                    std::process::exit(2);
                }
            }
        }
        _ => usage(),
    }
}
