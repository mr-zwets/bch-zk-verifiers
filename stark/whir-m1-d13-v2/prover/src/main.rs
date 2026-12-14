//! WHIR-M1-D13-v2 Prover & Independent Verifier CLI (zero-dependency pure Rust, WASI Preview 1 ready).
//!
//! Native CLI:
//!   self-test
//!   prove [--tree 0] [--note 318] [--ctx <64hex>] [--zk-seed <u64>] [--pow <bits|prod>] [--out <file.bin>] [--json <file.json>]
//!   verify --proof <file.bin> [--tree 0] [--note 318] [--ctx <64hex>] [--pow <bits|prod>]
//!
//! WASI Preview 1 (and native `<cmd> --stdio`) Open-System JSON+hex protocol:
//!   version | info | prove | verify | defects

mod fft;
mod field;
mod m1_compact;
mod merkle;
mod poseidon2;
mod sha256;
mod whir_d13;

use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::time::Instant;

use field::{F, P};
use m1_compact::{build_trace_compact, build_tree_witness, ctx_lanes_from_hash, PublicInputs};
use sha256::{hex_decode, hex_encode, sha256};
use whir_d13::{
    proof_sections, prove_d13, prove_d13_with_seed32, prove_defects_d13, verify_d13, WhirConfig,
    K0, LB0, M0, M_FINAL, Q0,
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

fn parse_pow_arg(s: &str) -> WhirConfig {
    if s == "prod" {
        WhirConfig::PROD_128
    } else {
        let b: u32 = s.parse().expect("invalid --pow value");
        WhirConfig::uniform_pow(b)
    }
}

fn run_self_test() {
    let t0 = Instant::now();
    field::self_test();
    sha256::self_test();
    poseidon2::self_test();
    fft::self_test();
    merkle::self_test();
    m1_compact::self_test();
    whir_d13::self_test();
    println!("[PASS] All whir-m1-d13-v2 self-tests passed in {:.2}s", t0.elapsed().as_secs_f64());
    if let Some(rss) = peak_rss_kb() {
        println!("[INFO] Peak RSS: {:.1} MB", (rss as f64) / 1024.0);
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
    buf[0..20].copy_from_slice(b"whir-m1-d13-v2-wseed");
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
    if cmd == "version" || cmd == "info" {
        let out = format!(
            "{{\"schema\":\"whir-m1-d13-v2\",\"format\":\"whir-m1-d13-v2\",\"statement\":\"private-spend/M1\",\"geometry\":{{\"m0\":{},\"lb0\":{},\"k0\":{},\"q0\":{},\"mFinal\":{}}},\"foldPow\":[{}],\"queryPow\":[{}]}}\n",
            M0, LB0, K0, Q0, M_FINAL,
            WhirConfig::PROD_128.fold_pow,
            WhirConfig::PROD_128.query_pow,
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
            let trace = build_trace_compact(&w);
            let (proof, stats) = prove_d13_with_seed32(&trace, &pub_in, &seed32, cfg);
            let secs = proof_sections(&stats, cfg);

            let mut out = String::with_capacity(proof.len() * 2 + 4096);
            out.push_str("{\"schema\":\"stark-open-prove-res-v1\",\"format\":\"whir-m1-d13-v2\",\"publicValues\":[");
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
                verify_d13(&proof, &pub_in, cfg)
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
            let trace = build_trace_compact(&w);
            let defects = prove_defects_d13(&trace, &pub_in, &seed32, cfg);

            let mut out = String::with_capacity(defects.len() * 52_000);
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
        eprintln!("Usage: whir-m1-d13-v2 <self-test|prove|verify|defects|version|info> [options]");
        std::process::exit(2);
    }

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
            let trace = build_trace_compact(&w);
            let t_prove = Instant::now();
            let (proof, stats) = prove_d13(&trace, &pub_in, zk_seed, cfg);
            let prove_s = t_prove.elapsed().as_secs_f64();

            let t_ver = Instant::now();
            verify_d13(&proof, &pub_in, cfg).expect("self-verify failed");
            let ver_ms = t_ver.elapsed().as_secs_f64() * 1000.0;
            let rss_mb = peak_rss_kb().map(|k| (k as f64) / 1024.0).unwrap_or(0.0);

            if let Some(ref p) = out_bin {
                fs::write(p, &proof).expect("failed writing proof binary");
            }
            if let Some(ref jp) = out_json {
                let proof_sha = hex_encode(&sha256(&proof));
                let dom_hex = hex_encode(&cfg.domain_header());
                let json = format!(
                    "{{\n  \"schema\": \"whir-m1-d13-v2\",\n  \"domainHeaderHex\": \"{}\",\n  \"geometry\": {{ \"m0\": {}, \"lb0\": {}, \"k0\": {}, \"q0\": {}, \"mFinal\": {} }},\n  \"tree\": {},\n  \"note\": {},\n  \"zkSeed\": {},\n  \"foldPow\": [{}],\n  \"queryPow\": [{}],\n  \"root\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"nf\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"ctxHex\": \"{}\",\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"proofBytes\": {},\n  \"proofSha256\": \"{}\",\n  \"uniqueQ0\": {},\n  \"sib0Count\": {},\n  \"sections\": {{\n    \"outerBytes\": {},\n    \"whirMetaBytes\": {},\n    \"finalPolyBytes\": {},\n    \"tree0Bytes\": {}\n  }},\n  \"proveSeconds\": {:.4},\n  \"verifyMs\": {:.3},\n  \"peakRssMB\": {:.1},\n  \"proofHex\": \"{}\"\n}}\n",
                    dom_hex,
                    M0, LB0, K0, Q0, M_FINAL,
                    tree_id, note_idx, zk_seed,
                    cfg.fold_pow, cfg.query_pow,
                    w.root[0].0, w.root[1].0, w.root[2].0, w.root[3].0,
                    w.nf[0].0, w.nf[1].0, w.nf[2].0, w.nf[3].0,
                    ctx_hex,
                    ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0,
                    stats.total_bytes, proof_sha,
                    stats.unique_q0, stats.sib0_count,
                    stats.outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes, stats.tree0_bytes,
                    prove_s, ver_ms, rss_mb,
                    hex_encode(&proof),
                );
                fs::write(jp, json).expect("failed writing json");
            }

            println!(
                "WHIR-M1-D13 PROVED & VERIFIED | tree=T{} note={} pow=({},{}) | proof={} B (outer={} B, whir={} B, final={} B, tree0={} B [u0={}, sib0={}]) | prove={:.3}s (total={:.3}s) | verify={:.2}ms | peakRSS={:.1} MB",
                tree_id, note_idx, cfg.fold_pow, cfg.query_pow,
                stats.total_bytes, stats.outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes,
                stats.tree0_bytes, stats.unique_q0, stats.sib0_count,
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
            match verify_d13(&proof, &pub_in, cfg) {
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
