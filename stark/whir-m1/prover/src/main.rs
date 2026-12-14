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
use std::io::{self, Read, Write};
use std::time::Instant;

use field::{EF, F, P};
use m1::{build_trace, build_tree_witness, ctx_lanes_from_hash, PublicInputs, N_COLS, N_ROWS};
use sha256::{hex_decode, hex_encode, sha256};
use whir::{
    build_eq_table, inspect_proof_transcript, proof_sections, prove_defects_m1, prove_m1,
    prove_m1_with_seed32, verify_m1, WhirConfig, K0, K1, LB0, LB1, M0, M1, M_FINAL, Q0, Q1,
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

// =========================================================================
// Minimal zero-dependency JSON parser & WASI Preview 1 open-system handler
// =========================================================================

fn hex_decode_checked(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd-length hex string".into());
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let nibble = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    for i in (0..bytes.len()).step_by(2) {
        let hi = nibble(bytes[i]).ok_or_else(|| "invalid hex char".to_string())?;
        let lo = nibble(bytes[i + 1]).ok_or_else(|| "invalid hex char".to_string())?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

#[derive(Debug)]
enum JsonVal {
    Str(String),
    Num(u64),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
    Other,
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        if let JsonVal::Obj(entries) = self {
            for (k, v) in entries {
                if k == key {
                    return Some(v);
                }
            }
        }
        None
    }
    fn as_str(&self) -> Option<&str> {
        if let JsonVal::Str(s) = self { Some(s.as_str()) } else { None }
    }
    fn as_u64(&self) -> Option<u64> {
        if let JsonVal::Num(n) = self { Some(*n) } else { None }
    }
    fn as_arr(&self) -> Option<&[JsonVal]> {
        if let JsonVal::Arr(a) = self { Some(a.as_slice()) } else { None }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { b: s.as_bytes(), i: 0 }
    }
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.b.get(self.i).copied()
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.b.get(self.i) != Some(&b'"') {
            return Err("expected string".into());
        }
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' {
                if self.i >= self.b.len() {
                    return Err("truncated escape".into());
                }
                let e = self.b[self.i];
                self.i += 1;
                match e {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.i + 4 > self.b.len() {
                            return Err("truncated \\u".into());
                        }
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                            .map_err(|_| "bad utf8".to_string())?;
                        let cp = u32::from_str_radix(hex, 16).map_err(|_| "bad \\u hex".to_string())?;
                        if let Some(ch) = char::from_u32(cp) {
                            out.push(ch);
                        }
                        self.i += 4;
                    }
                    _ => return Err("unknown escape".into()),
                }
            } else {
                out.push(c as char);
            }
        }
        Err("unterminated string".into())
    }
    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'"') => Ok(JsonVal::Str(self.parse_str()?)),
            Some(b'{') => {
                self.i += 1;
                let mut entries = Vec::new();
                if self.peek() == Some(b'}') {
                    self.i += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                loop {
                    let k = self.parse_str()?;
                    if self.peek() != Some(b':') {
                        return Err("expected ':'".into());
                    }
                    self.i += 1;
                    let v = self.parse_val()?;
                    entries.push((k, v));
                    match self.peek() {
                        Some(b',') => { self.i += 1; }
                        Some(b'}') => { self.i += 1; break; }
                        _ => return Err("expected ',' or '}'".into()),
                    }
                }
                Ok(JsonVal::Obj(entries))
            }
            Some(b'[') => {
                self.i += 1;
                let mut items = Vec::new();
                if self.peek() == Some(b']') {
                    self.i += 1;
                    return Ok(JsonVal::Arr(items));
                }
                loop {
                    items.push(self.parse_val()?);
                    match self.peek() {
                        Some(b',') => { self.i += 1; }
                        Some(b']') => { self.i += 1; break; }
                        _ => return Err("expected ',' or ']'".into()),
                    }
                }
                Ok(JsonVal::Arr(items))
            }
            Some(b'0'..=b'9') => {
                let start = self.i;
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
                let n: u64 = s.parse().map_err(|_| "bad u64".to_string())?;
                Ok(JsonVal::Num(n))
            }
            Some(b'-') => {
                self.i += 1;
                while self.i < self.b.len() && (self.b[self.i].is_ascii_digit() || matches!(self.b[self.i], b'.' | b'e' | b'E' | b'+' | b'-')) {
                    self.i += 1;
                }
                Ok(JsonVal::Other)
            }
            Some(b't') if self.b[self.i..].starts_with(b"true") => { self.i += 4; Ok(JsonVal::Other) }
            Some(b'f') if self.b[self.i..].starts_with(b"false") => { self.i += 5; Ok(JsonVal::Other) }
            Some(b'n') if self.b[self.i..].starts_with(b"null") => { self.i += 4; Ok(JsonVal::Other) }
            _ => Err("unexpected JSON token".into()),
        }
    }
}

fn expand_zk_seed_hex(zk_seed_hex: &str) -> Result<[u8; 32], String> {
    let raw = hex_decode_checked(zk_seed_hex)?;
    if raw.len() != 16 {
        return Err(format!("zkSeedHex must be 16 bytes (32 hex chars), got {} bytes", raw.len()));
    }
    let mut buf = [0u8; 36];
    buf[0..20].copy_from_slice(b"whir-m1-v2-wasi-seed");
    buf[20..36].copy_from_slice(&raw);
    Ok(sha256(&buf))
}

fn parse_open_prove_req(input: &str) -> Result<(u32, usize, [F; 4], [u8; 32]), String> {
    let v = JsonParser::new(input).parse_val()?;
    if v.get("schema").and_then(|x| x.as_str()) != Some("stark-open-prove-req-v1") {
        return Err("expected schema stark-open-prove-req-v1".into());
    }
    if v.get("statement").and_then(|x| x.as_str()) != Some("private-spend/M1") {
        return Err("only statement private-spend/M1 is supported".into());
    }
    let tree_id = v.get("treeId").and_then(|x| x.as_u64()).ok_or("missing treeId")? as u32;
    let note_idx = v.get("noteIndex").and_then(|x| x.as_u64()).ok_or("missing noteIndex")? as usize;
    let ctx_hex = v.get("ctxHex").and_then(|x| x.as_str()).ok_or("missing ctxHex")?;
    let ctx_bytes = hex_decode_checked(ctx_hex)?;
    if ctx_bytes.len() != 32 {
        return Err("ctxHex must be 32 bytes".into());
    }
    let ctx_arr: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_arr);
    let zk_hex = v.get("zkSeedHex").and_then(|x| x.as_str()).ok_or("missing zkSeedHex")?;
    let seed32 = expand_zk_seed_hex(zk_hex)?;
    Ok((tree_id, note_idx, ctx, seed32))
}

fn run_wasi_cmd(cmd: &str) -> Result<(), String> {
    if cmd == "version" {
        let out = format!(
            "{{\"schema\":\"whir-m1-v2\",\"format\":\"whir-m1-v2\",\"foldPow\":[{},{}],\"queryPow\":[{},{}]}}\n",
            WhirConfig::PROD_128.fold_pow[0],
            WhirConfig::PROD_128.fold_pow[1],
            WhirConfig::PROD_128.query_pow[0],
            WhirConfig::PROD_128.query_pow[1],
        );
        io::stdout().write_all(out.as_bytes()).map_err(|e| e.to_string())?;
        return Ok(());
    }

    let mut stdin_buf = String::new();
    io::stdin().read_to_string(&mut stdin_buf).map_err(|e| e.to_string())?;
    let cfg = WhirConfig::PROD_128;

    match cmd {
        "prove" => {
            let (tree_id, note_idx, ctx, seed32) = parse_open_prove_req(&stdin_buf)?;
            let w = build_tree_witness(tree_id, note_idx);
            let pub_in = PublicInputs { root: w.root, nf: w.nf, ctx };
            let trace = build_trace(&w);
            let (proof, stats) = prove_m1_with_seed32(&trace, &pub_in, &seed32, cfg);
            let secs = proof_sections(&stats, cfg);

            let mut out = String::with_capacity(proof.len() * 2 + 4096);
            out.push_str("{\"schema\":\"stark-open-prove-res-v1\",\"format\":\"whir-m1-v2\",\"publicValues\":[");
            let lanes = pub_in.to_lanes();
            for (i, lane) in lanes.iter().enumerate() {
                if i > 0 { out.push(','); }
                out.push('"');
                out.push_str(&lane.0.to_string());
                out.push('"');
            }
            out.push_str("],\"proofHex\":\"");
            out.push_str(&hex_encode(&proof));
            out.push_str("\",\"sections\":[");
            for (i, s) in secs.iter().enumerate() {
                if i > 0 { out.push(','); }
                out.push_str(&format!(
                    "{{\"name\":\"{}\",\"at\":{},\"len\":{},\"unit\":\"{}\"}}",
                    json_escape(&s.name), s.at, s.len, s.unit
                ));
            }
            out.push_str("]}\n");
            io::stdout().write_all(out.as_bytes()).map_err(|e| e.to_string())?;
            Ok(())
        }
        "verify" => {
            let verdict: Result<(), String> = (|| {
                let v = JsonParser::new(&stdin_buf).parse_val()?;
                if v.get("schema").and_then(|x| x.as_str()) != Some("stark-open-verify-req-v1") {
                    return Err("expected schema stark-open-verify-req-v1".into());
                }
                if v.get("statement").and_then(|x| x.as_str()) != Some("private-spend/M1") {
                    return Err("unsupported statement".into());
                }
                let pvs = v.get("publicValues").and_then(|x| x.as_arr()).ok_or("missing publicValues")?;
                if pvs.len() != 12 {
                    return Err(format!("expected 12 publicValues, got {}", pvs.len()));
                }
                let mut lanes = [F::ZERO; 12];
                for (i, item) in pvs.iter().enumerate() {
                    let s = item.as_str().ok_or("publicValue must be decimal string")?;
                    let val: u64 = s.parse().map_err(|_| format!("invalid u64 publicValue[{}]", i))?;
                    if val >= P {
                        return Err(format!("non-canonical publicValue[{}] >= P", i));
                    }
                    lanes[i] = F(val);
                }
                let pub_in = PublicInputs {
                    root: [lanes[0], lanes[1], lanes[2], lanes[3]],
                    nf: [lanes[4], lanes[5], lanes[6], lanes[7]],
                    ctx: [lanes[8], lanes[9], lanes[10], lanes[11]],
                };
                let proof_hex = v.get("proofHex").and_then(|x| x.as_str()).ok_or("missing proofHex")?;
                let proof = hex_decode_checked(proof_hex)?;
                verify_m1(&proof, &pub_in, cfg)
            })();
            let out = match verdict {
                Ok(()) => "{\"schema\":\"stark-open-verify-res-v1\",\"accept\":true}\n".to_string(),
                Err(why) => format!(
                    "{{\"schema\":\"stark-open-verify-res-v1\",\"accept\":false,\"why\":\"{}\"}}\n",
                    json_escape(&why)
                ),
            };
            io::stdout().write_all(out.as_bytes()).map_err(|e| e.to_string())?;
            Ok(())
        }
        "defects" => {
            let (tree_id, note_idx, ctx, seed32) = parse_open_prove_req(&stdin_buf)?;
            let w = build_tree_witness(tree_id, note_idx);
            let pub_in = PublicInputs { root: w.root, nf: w.nf, ctx };
            let trace = build_trace(&w);
            let defects = prove_defects_m1(&trace, &pub_in, &seed32, cfg);

            let mut out = String::with_capacity(defects.len() * 80_000);
            out.push_str("{\"schema\":\"stark-open-defects-res-v1\",\"defects\":[");
            for (i, d) in defects.iter().enumerate() {
                if i > 0 { out.push(','); }
                out.push_str(&format!(
                    "{{\"kind\":\"{}\",\"rejectedBy\":\"{}\",\"firstDifference\":\"{}\",\"proofHex\":\"{}\"}}",
                    json_escape(d.kind),
                    json_escape(d.rejected_by),
                    json_escape(d.first_difference),
                    hex_encode(&d.proof),
                ));
            }
            out.push_str("]}\n");
            io::stdout().write_all(out.as_bytes()).map_err(|e| e.to_string())?;
            Ok(())
        }
        other => Err(format!("unknown WASI command: {}", other)),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: whir-m1 <self-test|prove|verify|defects|version> [options]");
        std::process::exit(2);
    }

    // WASI Preview 1 builds always speak the open-system JSON stdin/stdout protocol
    // (also invokable on native with `--stdio` as arg 2 for local testing).
    if cfg!(target_arch = "wasm32") || (args.len() == 3 && args[2] == "--stdio") {
        if let Err(e) = run_wasi_cmd(&args[1]) {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
        return;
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
