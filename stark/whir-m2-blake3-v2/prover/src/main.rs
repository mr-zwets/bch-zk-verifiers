//! WHIR-M2-BLAKE3-v2 Prover & Independent Verifier CLI (100% Hash-Only, Zero Poseidon2, WASI Preview 1 ready).
//!
//! Native CLI:
//!   self-test
//!   gate0b-vec
//!   prove [--tree N] [--note N] [--ctx HEX64] [--seed HEX64 | --zk-seed N] [--pow N | --pow-prod] [--out FILE] [--json FILE]
//!   verify --proof FILE --root HEX64 --nf HEX64 --ctx HEX64 [--pow N | --pow-prod]
//!
//! WASI Preview 1 (and native `<cmd> --stdio`) Open-System JSON+hex protocol:
//!   version | info | prove | verify | defects
//!   NOTE: WASI `prove`/`defects` derive deterministically from `zkSeedHex` and NEVER call OS/WASI randomness!
//!         Native `prove` defaults to 256-bit OS CSPRNG (`/dev/urandom`) unless `--seed` or `--zk-seed` is given!

mod field;
mod sha256;
mod fft;
mod merkle;
mod blake3_m2_v2;
mod gkr4_zk;
mod whir_m2_v2;

use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::time::Instant;

use blake3_m2_v2::{
    build_m2_v2_trace, build_m2_witness, ctx_lanes_from_hash, words_to_bytes32, PublicInputs,
};
use field::F;
use sha256::{hex_decode, hex_encode, sha256};
use whir_m2_v2::{
    expand_zk_seed_u64, proof_sections, prove_defects_m2_v2, prove_m2_v2_with_seed32, verify_m2_v2,
    M2V2Defect, M2V2WhirConfig, K0, K1, LB0, M0, M_FINAL, Q0, Q1,
};

fn usage() -> ! {
    eprintln!("whir-m2-blake3-v2-prover (100% hash-only, zero Poseidon2, 128-bit conservative Johnson)");
    eprintln!("Usage:");
    eprintln!("  whir-m2-blake3-v2-prover self-test");
    eprintln!("  whir-m2-blake3-v2-prover prove [--tree N] [--note N] [--ctx HEX64] [--seed HEX64 | --zk-seed N] [--pow N | --pow-prod] [--out FILE] [--json FILE]");
    eprintln!("  whir-m2-blake3-v2-prover verify --proof FILE --root HEX64 --nf HEX64 --ctx HEX64 [--pow N | --pow-prod]");
    eprintln!("  whir-m2-blake3-v2-prover <version|info|prove|verify|defects> --stdio");
    std::process::exit(1);
}

#[cfg(not(target_arch = "wasm32"))]
fn read_os_csprng_seed32() -> [u8; 32] {
    let mut f = fs::File::open("/dev/urandom").expect("failed to open /dev/urandom for 256-bit ZK seed");
    let mut seed = [0u8; 32];
    f.read_exact(&mut seed).expect("failed to read 32 bytes from /dev/urandom");
    seed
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

fn hex_decode_checked(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 { return Err("odd-length hex string".into()); }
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
                if k == key { return Some(v); }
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
    fn new(s: &'a str) -> Self { Self { b: s.as_bytes(), i: 0 } }
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> { self.skip_ws(); self.b.get(self.i).copied() }
    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.b.get(self.i) != Some(&b'"') { return Err("expected string".into()); }
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' { return Ok(out); }
            if c == b'\\' {
                if self.i >= self.b.len() { return Err("truncated escape".into()); }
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
                        if self.i + 4 > self.b.len() { return Err("truncated \\u".into()); }
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4]).map_err(|_| "bad utf8")?;
                        let cp = u32::from_str_radix(hex, 16).map_err(|_| "bad \\u hex")?;
                        if let Some(ch) = char::from_u32(cp) { out.push(ch); }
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
                if self.peek() == Some(b'}') { self.i += 1; return Ok(JsonVal::Obj(entries)); }
                loop {
                    let k = self.parse_str()?;
                    if self.peek() != Some(b':') { return Err("expected ':'".into()); }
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
                if self.peek() == Some(b']') { self.i += 1; return Ok(JsonVal::Arr(items)); }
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
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() { self.i += 1; }
                let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
                Ok(JsonVal::Num(s.parse().map_err(|_| "bad u64")?))
            }
            Some(b'-') => {
                self.i += 1;
                while self.i < self.b.len()
                    && (self.b[self.i].is_ascii_digit() || matches!(self.b[self.i], b'.' | b'e' | b'E' | b'+' | b'-'))
                { self.i += 1; }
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
    buf[0..20].copy_from_slice(b"whir-m2-b3v2-wseed!!");
    buf[20..36].copy_from_slice(&raw);
    Ok(sha256(&buf))
}

fn parse_open_prove_req(input: &str) -> Result<(u64, u64, [F; 4], [u8; 32]), String> {
    let v = JsonParser::new(input).parse_val()?;
    if v.get("schema").and_then(|x| x.as_str()) != Some("stark-open-prove-req-v1") {
        return Err("expected schema stark-open-prove-req-v1".into());
    }
    if v.get("statement").and_then(|x| x.as_str()) != Some("private-spend-blake3/M2") {
        return Err("only statement private-spend-blake3/M2 is supported".into());
    }
    let tree_id = v.get("treeId").and_then(|x| x.as_u64()).ok_or("missing treeId")?;
    let note_idx = v.get("noteIndex").and_then(|x| x.as_u64()).ok_or("missing noteIndex")?;
    let ctx_hex = v.get("ctxHex").and_then(|x| x.as_str()).ok_or("missing ctxHex")?;
    let ctx_bytes = hex_decode_checked(ctx_hex)?;
    if ctx_bytes.len() != 32 { return Err("ctxHex must be 32 bytes".into()); }
    let ctx_arr: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_arr);
    let zk_hex = v.get("zkSeedHex").and_then(|x| x.as_str()).ok_or("missing zkSeedHex")?;
    let seed32 = expand_zk_seed_hex(zk_hex)?;
    Ok((tree_id, note_idx, ctx, seed32))
}

fn run_wasi_cmd(cmd: &str) -> Result<(), String> {
    let cfg = M2V2WhirConfig::PROD_128;
    if cmd == "version" || cmd == "info" {
        let out = format!(
            "{{\"schema\":\"whir-m2-blake3-v2\",\"format\":\"whir-m2-blake3-v2\",\"statement\":\"private-spend-blake3/M2\",\"geometry\":{{\"m0\":{},\"lb0\":{},\"foldFactors\":[{},{}],\"queries\":[{},{}],\"mFinal\":{}}},\"foldPow\":[{},{}],\"queryPow\":[{},{}]}}\n",
            M0, LB0, K0, K1, Q0, Q1, M_FINAL,
            cfg.fold_pow[0], cfg.fold_pow[1], cfg.query_pow[0], cfg.query_pow[1],
        );
        io::stdout().write_all(out.as_bytes()).map_err(|e| e.to_string())?;
        return Ok(());
    }

    let mut stdin_buf = String::new();
    io::stdin().read_to_string(&mut stdin_buf).map_err(|e| e.to_string())?;

    match cmd {
        "prove" => {
            let (tree_id, note_idx, ctx, seed32) = parse_open_prove_req(&stdin_buf)?;
            let wit = build_m2_witness(tree_id, note_idx);
            let pub_in = PublicInputs { root: wit.root, nf: wit.nf, ctx };
            let trace = build_m2_v2_trace(&wit);
            let (proof, stats) = prove_m2_v2_with_seed32(&trace, &pub_in, &seed32, cfg, M2V2Defect::None);
            let secs = proof_sections(&stats, cfg);

            let mut out = String::with_capacity(proof.len() * 2 + 4096);
            out.push_str("{\"schema\":\"stark-open-prove-res-v1\",\"format\":\"whir-m2-blake3-v2\",\"publicValues\":[");
            let lanes = pub_in.to_u64_lanes();
            for (i, lane) in lanes.iter().enumerate() {
                if i > 0 { out.push(','); }
                out.push('"');
                out.push_str(&lane.to_string());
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
                if v.get("statement").and_then(|x| x.as_str()) != Some("private-spend-blake3/M2") {
                    return Err("unsupported statement".into());
                }
                let pvs = v.get("publicValues").and_then(|x| x.as_arr()).ok_or("missing publicValues")?;
                if pvs.len() != 12 { return Err(format!("expected 12 publicValues, got {}", pvs.len())); }
                let mut lanes = [0u64; 12];
                for (i, item) in pvs.iter().enumerate() {
                    let s = item.as_str().ok_or("publicValue must be decimal string")?;
                    lanes[i] = s.parse().map_err(|_| format!("invalid u64 publicValue[{}]", i))?;
                }
                let pub_in = PublicInputs::from_u64_lanes(&lanes)?;
                let proof_hex = v.get("proofHex").and_then(|x| x.as_str()).ok_or("missing proofHex")?;
                let proof = hex_decode_checked(proof_hex)?;
                verify_m2_v2(&proof, &pub_in, cfg)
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
            let wit = build_m2_witness(tree_id, note_idx);
            let pub_in = PublicInputs { root: wit.root, nf: wit.nf, ctx };
            let trace = build_m2_v2_trace(&wit);
            let defects = prove_defects_m2_v2(&trace, &pub_in, &seed32, cfg);

            let mut out = String::with_capacity(defects.len() * 120_000);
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
    if args.len() < 2 { usage(); }

    if cfg!(target_arch = "wasm32") || (args.len() == 3 && args[2] == "--stdio") {
        if let Err(e) = run_wasi_cmd(&args[1]) {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
        return;
    }

    #[cfg(not(target_arch = "wasm32"))]
    match args[1].as_str() {
        "self-test" => {
            let t0 = Instant::now();
            field::self_test();
            sha256::self_test();
            fft::self_test();
            merkle::self_test();
            blake3_m2_v2::self_test();
            gkr4_zk::self_test();
            whir_m2_v2::self_test();
            println!("ALL SELF-TESTS PASSED in {:.2} s!", t0.elapsed().as_secs_f64());
        }
        "gate0b-vec" => {
            use blake3_m2_v2::*;
            use field::{EF, P};
            let wit = build_m2_witness(0, 318);
            let mut trace = build_m2_v2_trace(&wit);
            let mut rand_vals = vec![F::ZERO; N_COLS * N_B2_ROWS];
            let mut seed = 0x1357_9BDF_2468_ACE1u64;
            for v in rand_vals.iter_mut() {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *v = F(seed % P);
            }
            apply_b2_blinding(&mut trace, &rand_vals);
            let mut r_zc = [EF::ZERO; LOG_ROWS];
            for b in 0..LOG_ROWS {
                r_zc[b] = EF([F(101 + 17 * b as u64), F(202 + 31 * b as u64), F(303 + 47 * b as u64)]);
            }
            let eq = gkr4_zk::build_eq_table(&r_zc);
            let mut col = [EF::ZERO; N_COLS];
            for c in 0..N_COLS {
                let mut acc = EF::ZERO;
                for r in 0..N_ROWS {
                    let tv = trace[c * N_ROWS + r];
                    if tv.0 != 0 { acc = acc.add(eq[r].scale(tv)); }
                }
                col[c] = acc;
            }
            let alpha_air = EF([F(0x1122334455667788), F(0x99AABBCCDDEEFF01), F(0x123456789ABCDEF0)]);
            let gamma = EF([F(0x0FED_CBA9_8765_4321), F(0x5555_6666_7777_8888), F(0xCAFE_BABE_DEAD_BEEF)]);
            let beta = EF([F(0x3141_5926_5358_9793), F(0x2718_2818_2845_9045), F(0x1414_2135_6237_3095)]);
            let r_group = [EF([F(777), F(888), F(999)]), EF([F(1111), F(2222), F(3333)]), EF([F(4444), F(5555), F(6666)])];
            let lambda_lu = EF([F(0xABCD_EF01_2345_6789), F(0x1020_3040_5060_7080), F(0x90A0_B0C0_D0E0_F001)]);
            let rc = eval_row_coords_v2(&r_zc);
            let air_v = eval_m2_v2_air(&rc, &col, &wit.root, &wit.nf, alpha_air);
            let leaf_v = eval_m2_v2_leaf_combined(&rc, &col, gamma, beta, &r_group, lambda_lu);
            let pack_efs = |arr: &[EF]| -> String {
                let mut b = Vec::with_capacity(arr.len() * 24);
                for e in arr { b.extend_from_slice(&e.to_le_bytes()); }
                hex_encode(&b)
            };
            println!(
                "{{\"rootWords\":{:?},\"nfHex\":\"{}\",\"rZcHex\":\"{}\",\"colHex\":\"{}\",\"alphaAirHex\":\"{}\",\"gammaHex\":\"{}\",\"betaHex\":\"{}\",\"rGroupHex\":\"{}\",\"lambdaLuHex\":\"{}\",\"airVHex\":\"{}\",\"leafVHex\":\"{}\"}}",
                wit.root, hex_encode(&words_to_bytes32(&wit.nf)), pack_efs(&r_zc), pack_efs(&col),
                hex_encode(&alpha_air.to_le_bytes()), hex_encode(&gamma.to_le_bytes()), hex_encode(&beta.to_le_bytes()),
                pack_efs(&r_group), hex_encode(&lambda_lu.to_le_bytes()), hex_encode(&air_v.to_le_bytes()), hex_encode(&leaf_v.to_le_bytes()),
            );
        }
        "prove" => {
            let mut tree_id: u64 = 0;
            let mut note_idx: u64 = 318;
            let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
            let mut seed_override: Option<[u8; 32]> = None;
            let mut cfg = M2V2WhirConfig::FAST_TEST;
            let mut out_path: Option<String> = None;
            let mut json_path: Option<String> = None;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--tree" => { i += 1; tree_id = args[i].parse().unwrap(); }
                    "--note" => { i += 1; note_idx = args[i].parse().unwrap(); }
                    "--ctx" => { i += 1; ctx_hex = args[i].clone(); }
                    "--seed" => {
                        i += 1;
                        let b = hex_decode(&args[i]);
                        assert_eq!(b.len(), 32, "--seed must be 64 hex chars (32 bytes)");
                        seed_override = Some(b.try_into().unwrap());
                    }
                    "--zk-seed" => {
                        i += 1;
                        let z: u64 = args[i].parse().unwrap();
                        seed_override = Some(expand_zk_seed_u64(z));
                    }
                    "--pow" => { i += 1; cfg = M2V2WhirConfig::uniform_pow(args[i].parse().unwrap()); }
                    "--pow-prod" => { cfg = M2V2WhirConfig::PROD_128; }
                    "--out" => { i += 1; out_path = Some(args[i].clone()); }
                    "--json" => { i += 1; json_path = Some(args[i].clone()); }
                    other => { eprintln!("unknown arg: {}", other); usage(); }
                }
                i += 1;
            }

            let seed32 = seed_override.unwrap_or_else(read_os_csprng_seed32);
            let wit = build_m2_witness(tree_id, note_idx);
            let ctx_h: [u8; 32] = hex_decode(&ctx_hex).try_into().expect("ctx must be 32 bytes hex");
            let pub_in = PublicInputs {
                root: wit.root,
                nf: wit.nf,
                ctx: ctx_lanes_from_hash(&ctx_h),
            };
            let trace = build_m2_v2_trace(&wit);

            let t0 = Instant::now();
            let (proof, stats) = prove_m2_v2_with_seed32(&trace, &pub_in, &seed32, cfg, M2V2Defect::None);
            let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let tv = Instant::now();
            verify_m2_v2(&proof, &pub_in, cfg).expect("generated proof failed native verify_m2_v2!");
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            if let Some(p) = &out_path {
                fs::write(p, &proof).expect("failed to write proof");
            }
            let root_hex = hex_encode(&words_to_bytes32(&pub_in.root));
            let nf_hex = hex_encode(&words_to_bytes32(&pub_in.nf));
            let json = format!(
                "{{\n  \"tree\": {},\n  \"note\": {},\n  \"seedHex\": \"{}\",\n  \"foldPow\": {:?},\n  \"queryPow\": {:?},\n  \"rootHex\": \"{}\",\n  \"nfHex\": \"{}\",\n  \"ctxHex\": \"{}\",\n  \"rootWords\": {:?},\n  \"nfWords\": {:?},\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"proofBytes\": {},\n  \"gkrBytes\": {},\n  \"outerBytes\": {},\n  \"whirMetaBytes\": {},\n  \"finalPolyBytes\": {},\n  \"tree0Bytes\": {},\n  \"tree1Bytes\": {},\n  \"uniqueQ\": {:?},\n  \"sibCounts\": {:?},\n  \"proveMs\": {:.1},\n  \"verifyMs\": {:.2}\n}}\n",
                tree_id, note_idx, hex_encode(&seed32), cfg.fold_pow, cfg.query_pow,
                root_hex, nf_hex, ctx_hex,
                pub_in.root, pub_in.nf,
                pub_in.ctx[0].0, pub_in.ctx[1].0, pub_in.ctx[2].0, pub_in.ctx[3].0,
                stats.total_bytes, stats.gkr_bytes, stats.outer_bytes, stats.whir_meta_bytes,
                stats.final_poly_bytes, stats.tree0_bytes, stats.tree1_bytes,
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
            let mut cfg = M2V2WhirConfig::FAST_TEST;

            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--proof" => { i += 1; proof_path = args[i].clone(); }
                    "--root" => { i += 1; root_hex = args[i].clone(); }
                    "--nf" => { i += 1; nf_hex = args[i].clone(); }
                    "--ctx" => { i += 1; ctx_hex = args[i].clone(); }
                    "--pow" => { i += 1; cfg = M2V2WhirConfig::uniform_pow(args[i].parse().unwrap()); }
                    "--pow-prod" => { cfg = M2V2WhirConfig::PROD_128; }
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
            match verify_m2_v2(&proof, &pub_in, cfg) {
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
