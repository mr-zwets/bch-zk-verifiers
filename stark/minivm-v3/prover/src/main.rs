//! MiniVM-v3 Universal General-Program zkVM Prover & Independent Verifier CLI
//! (zero-dependency pure Rust, WASI Preview 1 + SIMD128 PoW ready).
//!
//! Geometry: M0=13, LB0=12, K0=6, Q0=17, M_FINAL=7, foldPow=[27], queryPow=[28]
//!           (129.00-bit std / 128.26-bit conservative Johnson soundness, Full B1-B3 ZK).
//!
//! Native CLI:
//!   self-test [--pow <bits|prod>]
//!   prove [--program rollup|fib|shr2] [--ctx <64hex>] [--zk-seed <u64>] [--pow <bits|prod>] [--out <file.bin>] [--json <file.json>]
//!   verify --proof <file.bin> --pub <json> [--pow <bits|prod>]
//!
//! WASI Preview 1 (and native `<cmd> --stdio`) Open-System JSON+hex protocol:
//!   version | info | prove | verify | defects

mod fft;
mod field;
mod merkle;
mod minivm;
mod sha256;
mod whir_vm;

use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::time::Instant;

use field::{EF, F, P};
use minivm::{
    ctx_lanes_from_hash, execute_trace, program_fibonacci, program_rollup_transfer,
    verify_trace_direct, Instr, Program, PublicInputs, N_COLS, N_MAIN, N_ROWS, N_STEPS, OP_EQZ,
    OP_JNZ, OP_SHR2, OP_WIT, POW7_22, SHR_Q, SHR_WB,
};
use sha256::{hex_encode, sha256};
use whir_vm::{
    expand_zk_seed_u64, frame_proof, hiding_ranks, proof_sections_framed, prove_defects_minivm_framed,
    prove_minivm, prove_minivm_with_seed32, verify_minivm, verify_minivm_framed, WhirConfig, K0,
    LB0, M0, M_FINAL, Q0,
};

fn hex_decode_checked(s: &str) -> Result<Vec<u8>, String> {
    let s = s.trim();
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
                while self.i < self.b.len()
                    && (self.b[self.i].is_ascii_digit()
                        || matches!(self.b[self.i], b'.' | b'e' | b'E' | b'+' | b'-'))
                {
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
    buf[0..20].copy_from_slice(b"minivm-d13-v03-wseed");
    buf[20..36].copy_from_slice(&raw);
    Ok(sha256(&buf))
}

fn parse_u64_field(item: &JsonVal, label: &str) -> Result<F, String> {
    let v = match item {
        JsonVal::Str(s) => s.parse::<u64>().map_err(|_| format!("invalid u64 string for {}", label))?,
        JsonVal::Num(n) => *n,
        _ => return Err(format!("expected decimal string or u64 for {}", label)),
    };
    if v >= P {
        return Err(format!("non-canonical {} >= P", label));
    }
    Ok(F(v))
}

fn parse_u64_raw(item: &JsonVal, label: &str) -> Result<u64, String> {
    match item {
        JsonVal::Str(s) => s.parse::<u64>().map_err(|_| format!("invalid u64 string for {}", label)),
        JsonVal::Num(n) => Ok(*n),
        _ => Err(format!("expected decimal string or u64 for {}", label)),
    }
}

fn public_values_16(pub_in: &PublicInputs) -> [u64; 16] {
    let mut out = [0u64; 16];
    for k in 0..4 {
        out[k] = u64::from_le_bytes(pub_in.prog_hash[8 * k..8 * k + 8].try_into().unwrap());
        out[4 + k] = pub_in.state_in[k].0;
        out[8 + k] = pub_in.state_out[k].0;
        out[12 + k] = pub_in.ctx[k].0;
    }
    out
}

fn parse_open_g1_prove_req(input: &str) -> Result<(Program, [F; 4], Vec<F>, [F; 4], [u8; 32]), String> {
    let v = JsonParser::new(input).parse_val()?;
    if v.get("schema").and_then(|x| x.as_str()) != Some("stark-open-prove-req-v1") {
        return Err("expected schema stark-open-prove-req-v1".into());
    }
    if v.get("statement").and_then(|x| x.as_str()) != Some("general-program/G1") {
        return Err("only statement general-program/G1 is supported".into());
    }
    let prog_name = v.get("programName").and_then(|x| x.as_str()).unwrap_or("program");
    let prog_hex = v.get("progBytesHex").and_then(|x| x.as_str()).ok_or("missing progBytesHex")?;
    let prog_raw = hex_decode_checked(prog_hex)?;
    let prog = Program::from_bytes(prog_name, &prog_raw)?;

    let st_arr = v.get("stateIn").and_then(|x| x.as_arr()).ok_or("missing stateIn")?;
    if st_arr.len() != 4 {
        return Err(format!("stateIn must have 4 elements, got {}", st_arr.len()));
    }
    let state_in = [
        parse_u64_field(&st_arr[0], "stateIn[0]")?,
        parse_u64_field(&st_arr[1], "stateIn[1]")?,
        parse_u64_field(&st_arr[2], "stateIn[2]")?,
        parse_u64_field(&st_arr[3], "stateIn[3]")?,
    ];

    let wit_arr = v.get("witnesses").and_then(|x| x.as_arr()).ok_or("missing witnesses")?;
    let mut witnesses = Vec::with_capacity(wit_arr.len());
    for (idx, item) in wit_arr.iter().enumerate() {
        witnesses.push(parse_u64_field(item, &format!("witnesses[{}]", idx))?);
    }

    let ctx_hex = v.get("ctxHex").and_then(|x| x.as_str()).ok_or("missing ctxHex")?;
    let ctx_bytes = hex_decode_checked(ctx_hex)?;
    if ctx_bytes.len() != 32 {
        return Err("ctxHex must be 32 bytes".into());
    }
    let ctx_arr: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_arr);

    let zk_hex = v.get("zkSeedHex").and_then(|x| x.as_str()).ok_or("missing zkSeedHex")?;
    let seed32 = expand_zk_seed_hex(zk_hex)?;
    Ok((prog, state_in, witnesses, ctx, seed32))
}

fn run_wasi_cmd(cmd: &str) -> Result<(), String> {
    if cmd == "version" || cmd == "info" {
        let out = format!(
            "{{\"schema\":\"minivm-whir-v3\",\"format\":\"minivm-whir-v3\",\"statement\":\"general-program/G1\",\"geometry\":{{\"m0\":{},\"lb0\":{},\"k0\":{},\"q0\":{},\"mFinal\":{}}},\"foldPow\":[{}],\"queryPow\":[{}]}}\n",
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
            let (prog, state_in, witnesses, ctx, seed32) = parse_open_g1_prove_req(&stdin_buf)?;
            let (trace, state_out, _halt_cycle) = execute_trace(&prog, state_in, &witnesses)?;
            let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
            let (inner_proof, stats) = prove_minivm_with_seed32(&trace, &prog, &pub_in, &seed32, cfg);
            let proof = frame_proof(&prog, &inner_proof);
            let secs = proof_sections_framed(&stats, cfg);
            let lanes = public_values_16(&pub_in);

            let mut out = String::with_capacity(proof.len() * 2 + 4096);
            out.push_str("{\"schema\":\"stark-open-prove-res-v1\",\"format\":\"minivm-whir-v3\",\"publicValues\":[");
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
                if v.get("statement").and_then(|x| x.as_str()) != Some("general-program/G1") {
                    return Err("unsupported statement".into());
                }
                let pvs = v.get("publicValues").and_then(|x| x.as_arr()).ok_or("missing publicValues")?;
                if pvs.len() != 16 {
                    return Err(format!("expected 16 publicValues, got {}", pvs.len()));
                }
                let mut prog_hash = [0u8; 32];
                for k in 0..4 {
                    let w = parse_u64_raw(&pvs[k], &format!("publicValues[{}]", k))?;
                    prog_hash[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
                }
                let mut state_in = [F::ZERO; 4];
                let mut state_out = [F::ZERO; 4];
                let mut ctx = [F::ZERO; 4];
                for k in 0..4 {
                    state_in[k] = parse_u64_field(&pvs[4 + k], &format!("stateIn[{}]", k))?;
                    state_out[k] = parse_u64_field(&pvs[8 + k], &format!("stateOut[{}]", k))?;
                    let c = parse_u64_raw(&pvs[12 + k], &format!("ctx[{}]", k))?;
                    if c >= (1u64 << 56) {
                        return Err(format!("CTX[{}] >= 2^56", k));
                    }
                    ctx[k] = F(c);
                }
                let pub_in = PublicInputs { prog_hash, state_in, state_out, ctx };
                let proof_hex = v.get("proofHex").and_then(|x| x.as_str()).ok_or("missing proofHex")?;
                let proof = hex_decode_checked(proof_hex)?;
                verify_minivm_framed(&proof, &pub_in, cfg)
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
            let (prog, state_in, witnesses, ctx, seed32) = parse_open_g1_prove_req(&stdin_buf)?;
            let (trace, state_out, _halt_cycle) = execute_trace(&prog, state_in, &witnesses)?;
            let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
            let defects = prove_defects_minivm_framed(&trace, &prog, &pub_in, &seed32, cfg);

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

// =========================================================================
// Native CLI for development, local proof generation & comprehensive tests
// =========================================================================

fn read_peak_rss_kb() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.trim().split_whitespace().next()?.parse().ok();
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

fn make_program_instance(which: &str) -> (Program, [F; 4], Vec<F>) {
    match which {
        // SHR2 with the largest source, result returned without ASSERT_Z
        "shr2" => {
            let code = [Instr::shr2(0, 1), Instr::shr2(2, 0), Instr::shr2(3, 3), Instr::halt()];
            (Program::from_slice("shr2_edges", &code), [F(0), F(P - 1), F(5), F(P - 2)], vec![])
        }
        "rollup" | "p1" => {
            let prog = program_rollup_transfer();
            let state_in = [F(500), F(200), F(100), F(0x123456789abcdef0)];
            let witnesses = vec![F(150), F(120)];
            (prog, state_in, witnesses)
        }
        "fib" | "p2" => {
            let prog = program_fibonacci();
            let state_in = [F(0), F(1), F(8), F(0x4243482032303236)];
            let witnesses = vec![];
            (prog, state_in, witnesses)
        }
        other => panic!("unknown program '{}': expected 'rollup', 'fib' or 'shr2'", other),
    }
}

fn cmd_prove(args: &[String]) {
    let mut prog_name = "rollup".to_string();
    let mut ctx_hex = "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a".to_string();
    let mut zk_seed: u64 = 146965675547963;
    let mut cfg = WhirConfig::PROD_128;
    let mut out_path = String::new();
    let mut json_path = String::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--program" => { prog_name = args[i + 1].clone(); i += 2; }
            "--ctx" => { ctx_hex = args[i + 1].clone(); i += 2; }
            "--zk-seed" => { zk_seed = args[i + 1].parse().unwrap(); i += 2; }
            "--pow" => { cfg = parse_pow_arg(&args[i + 1]); i += 2; }
            "--out" => { out_path = args[i + 1].clone(); i += 2; }
            "--json" => { json_path = args[i + 1].clone(); i += 2; }
            other => panic!("unknown arg {}", other),
        }
    }

    let (prog, state_in, witnesses) = make_program_instance(&prog_name);
    let (trace, state_out, halt_cycle) = execute_trace(&prog, state_in, &witnesses).expect("execute_trace failed");
    let ctx_bytes = hex_decode_checked(&ctx_hex).expect("bad --ctx");
    let ctx_hash: [u8; 32] = ctx_bytes.try_into().expect("ctx must be 32 bytes");
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };

    let t0 = Instant::now();
    let (proof, stats) = prove_minivm(&trace, &prog, &pub_in, zk_seed, cfg);
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    verify_minivm(&proof, &prog, &pub_in, cfg).expect("self-verify failed!");
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let peak_mb = read_peak_rss_kb().map(|k| k as f64 / 1024.0).unwrap_or(0.0);
    println!(
        "[PROVE] program={} halt_cycle={} pow=({},{}) proof={} B (outer={} whir={} fin={} t0={} q0={} sib0={}) prove={:.1} ms verify={:.2} ms peak_rss={:.1} MB",
        prog.name, halt_cycle, cfg.fold_pow, cfg.query_pow, stats.total_bytes,
        stats.outer_bytes, stats.whir_meta_bytes, stats.final_poly_bytes, stats.tree0_bytes,
        stats.unique_q0, stats.sib0_count, prove_ms, verify_ms, peak_mb
    );

    if !out_path.is_empty() {
        fs::write(&out_path, &proof).expect("write proof");
    }
    if !json_path.is_empty() {
        let json = format!(
            "{{\n  \"program\": \"{}\",\n  \"haltCycle\": {},\n  \"foldPow\": {},\n  \"queryPow\": {},\n  \"proofBytes\": {},\n  \"uniqueQ0\": {},\n  \"sib0Count\": {},\n  \"proveMs\": {:.2},\n  \"verifyMs\": {:.3},\n  \"peakRssMB\": {:.2},\n  \"progHashHex\": \"{}\",\n  \"progBytesHex\": \"{}\",\n  \"stateIn\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"stateOut\": [\"{}\", \"{}\", \"{}\", \"{}\"],\n  \"ctxHex\": \"{}\",\n  \"ctxLanes\": [\"{}\", \"{}\", \"{}\", \"{}\"]\n}}\n",
            prog.name, halt_cycle, cfg.fold_pow, cfg.query_pow, stats.total_bytes,
            stats.unique_q0, stats.sib0_count, prove_ms, verify_ms, peak_mb,
            hex_encode(&prog.hash), hex_encode(&prog.bytes),
            state_in[0].0, state_in[1].0, state_in[2].0, state_in[3].0,
            state_out[0].0, state_out[1].0, state_out[2].0, state_out[3].0,
            ctx_hex,
            ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0,
        );
        fs::write(&json_path, json).expect("write json");
    }
}

/// SHR2 on its own (`SHR2 r0, r1; HALT`, no ASSERT_Z behind it): the honest trace passes for edge and
/// pseudo-random sources, and every wrong quotient or remainder tried on that row is rejected.
fn shr2_floor_test(alpha: EF) {
    let prog = Program::from_slice("shr2_halt", &[Instr::shr2(0, 1), Instr::halt()]);
    let mut srcs = vec![0, 1, 2, 3, 4, 5, 7, 8, SHR_Q - 1, SHR_Q, SHR_Q + 1, P / 2, P - 6, P - 5, P - 4, P - 3, P - 2, P - 1];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..200 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        srcs.push(x % P);
    }
    let mut rejected = 0usize;
    for &src in &srcs {
        let state_in = [F::ZERO, F(src), F::ZERO, F::ZERO];
        let (trace, out, _) = execute_trace(&prog, state_in, &[]).unwrap();
        assert_eq!(out[0].0, src / 4);
        verify_trace_direct(&trace, &prog, &state_in, &out, alpha).expect("honest SHR2 rejected");
        // res must be floor(src/4): change it consistently on all rows, for the other remainders d
        // (res = (src - d)/4 in F_p) and for neighbours of the true quotient.
        let q = F(src / 4);
        let inv4 = F(4).inv();
        let mut wrong: Vec<(F, u64)> = (0..4).map(|d| (F(src).sub(F(d)).mul(inv4), d)).collect();
        for &(res, d) in &wrong {
            // the digits reach exactly 0..7^22 for either value of the bit (differences mod p);
            // only the true quotient is in that range
            let reachable = [0, SHR_WB + (d == 0) as u64].iter().any(|&w| res.sub(F(w)).0 < POW7_22);
            assert_eq!(reachable, res == q && d == src % 4);
        }
        wrong.push((q.add(F::ONE), src % 4));
        wrong.push((q.sub(F::ONE), src % 4));
        for (res, d) in wrong {
            if res == q { continue; }
            let mut bad = trace.clone();
            bad[29 * N_ROWS] = res;
            bad[30 * N_ROWS] = F((d == 0) as u64);
            for row in 1..N_STEPS { for c in [0, 27, 29] { bad[c * N_ROWS + row] = res; } }
            let mut bad_out = out;
            bad_out[0] = res;
            assert!(verify_trace_direct(&bad, &prog, &state_in, &bad_out, alpha).is_err(), "wrong SHR2 quotient accepted");
            rejected += 1;
        }
    }
    println!("  [PASS] SHR2 floor test: {} sources accepted with res = floor(src/4), {} wrong quotients rejected", srcs.len(), rejected);
}

/// The program loader used by `prove`, `defects` and `verify` accepts exactly the words of SPEC.md section 3:
/// all 65,536 values in one slot, and every slot with a set of valid and invalid words.
fn program_rule_test() {
    let base = program_rollup_transfer().bytes;
    let ok = |slot: usize, w: u16| {
        let mut b = base;
        b[2 * slot..2 * slot + 2].copy_from_slice(&w.to_le_bytes());
        Program::from_bytes("t", &b).is_ok()
    };
    let rule = |w: u16| w < 1024 && w % 16 <= 12;
    for w in 0..=u16::MAX { assert_eq!(ok(31, w), rule(w), "word {}", w); }
    for slot in 0..32 {
        for w in [0, 12, 13, 14, 15, 1020, 1021, 1023, 1024, 0x8000, 0xffff] { assert_eq!(ok(slot, w), rule(w)); }
    }
    println!("  [PASS] program rule: 65536 words in slot 31, 11 words in each slot");
}

fn cmd_self_test(args: &[String]) {
    let mut cfg = WhirConfig::FAST_TEST;
    for i in 0..args.len() {
        if args[i] == "--pow" && i + 1 < args.len() {
            cfg = parse_pow_arg(&args[i + 1]);
        }
    }
    sha256::self_test();
    program_rule_test();
    let ctx_bytes = hex_decode_checked("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a").unwrap();
    let ctx_hash: [u8; 32] = ctx_bytes.try_into().unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_hash);
    let alpha = EF([F(123456789), F(987654321), F(555555555)]);

    println!("=== MiniVM-v3 (Q0=17) Full Soundness, Mutation, Defect & Tamper Suite (pow={},{}) ===", cfg.fold_pow, cfg.query_pow);
    for (idx, pname) in ["rollup", "fib", "shr2"].iter().enumerate() {
        let (prog, state_in, witnesses) = make_program_instance(pname);
        let (trace, state_out, halt_cycle) = execute_trace(&prog, state_in, &witnesses).unwrap();
        verify_trace_direct(&trace, &prog, &state_in, &state_out, alpha).expect("direct AIR check failed");

        let mut tested = 0usize;
        let mut rejected = 0usize;
        for row in 0..N_STEPS {
            let pc = trace[8 * N_ROWS + row].0 as usize;
            let op = prog.instrs[pc].op;
            for col in 0..N_COLS {
                // Free by design: the WIT value; aux of EQZ/JNZ on a zero input (unused); digits of
                // rows that are not SHR2 (range-checked, otherwise unused).
                if col == 29 && op == OP_WIT { continue; }
                if col == 30 && (op == OP_EQZ || op == OP_JNZ) && trace[31 * N_ROWS + row] == F::ONE { continue; }
                if col >= N_MAIN && op != OP_SHR2 { continue; }
                let mut bad_trace = trace.clone();
                bad_trace[col * N_ROWS + row] = bad_trace[col * N_ROWS + row].add(F::ONE);
                tested += 1;
                if verify_trace_direct(&bad_trace, &prog, &state_in, &state_out, alpha).is_err() {
                    rejected += 1;
                } else {
                    panic!("UNDER-CONSTRAINED CELL! prog={} row={} col={}", prog.name, row, col);
                }
            }
        }
        println!("  [PASS] {} mutation sweep: {}/{} cells rejected", prog.name, rejected, tested);

        let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
        let seed32 = expand_zk_seed_u64(1000 + idx as u64);
        let (inner, stats) = prove_minivm_with_seed32(&trace, &prog, &pub_in, &seed32, cfg);
        let framed = frame_proof(&prog, &inner);
        verify_minivm_framed(&framed, &pub_in, cfg).expect("honest framed proof rejected!");
        let secs = proof_sections_framed(&stats, cfg);
        assert_eq!(secs.iter().map(|s| s.len).sum::<usize>(), framed.len());

        let defects = prove_defects_minivm_framed(&trace, &prog, &pub_in, &seed32, cfg);
        assert_eq!(defects.len(), if prog.instrs.iter().any(|i| i.op == OP_SHR2) { 8 } else { 7 });
        for d in &defects {
            assert_ne!(d.proof, framed, "defect {} identical to honest", d.kind);
            assert!(verify_minivm_framed(&d.proof, &pub_in, cfg).is_err(), "defect {} accepted!", d.kind);
        }
        println!(
            "  [PASS] {} WHIR-Q17 framed prove+verify ({} B, halt={}, {} sections) + {}/{} defects rejected!",
            prog.name, framed.len(), halt_cycle, secs.len(), defects.len(), defects.len()
        );
    }
    shr2_floor_test(alpha);
    println!("=== ALL MINIVM-V3 RUST SELF-TESTS PASSED ===");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: minivm-v3-prover <self-test|hiding-check|prove|version|info|verify|defects> [options]");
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
        "self-test" | "test" => cmd_self_test(&args[2..]),
        "prove" => cmd_prove(&args[2..]),
        "hiding-check" => {
            for seed in 1..=2u64 {
                let (rows, rr, ra) = hiding_ranks(seed);
                println!("hiding-check seed={}: {} revealed functionals, rank {} on random cells, {} on all cells (difference {}, expected 3)", seed, rows, rr, ra, ra - rr);
                assert_eq!(ra - rr, 3);
            }
        }
        other => {
            eprintln!("Unknown subcommand: {}", other);
            std::process::exit(2);
        }
    }
}
