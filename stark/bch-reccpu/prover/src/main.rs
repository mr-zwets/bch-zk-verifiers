use std::path::Path;
use std::time::Instant;

use bch_reccpu_prover::dm_gl16::{has_avx512f, permute, permute_8x, Gl16Transcript, T};
use bch_reccpu_prover::field::F;
use bch_reccpu_prover::inner_rv32im::{
    expand_zk_seed_u64, load_guest_instance, load_guest_instance_with_ctx, os_random_seed32,
    prove_inner_rv32_with_seed32, verify_inner_rv32, InnerRv32Proof, InnerWhirConfig, ProofDefect,
    PUB_STMT_BYTES,
};
use bch_reccpu_prover::emu::emulate_elf_chunked;
use bch_reccpu_prover::ivc_demos::load_ivc_guest_with_overrides;
use bch_reccpu_prover::ivc_tree::{next_ivc_chunk_count, prove_ivc_tree, IvcMode};
use bch_reccpu_prover::l1_plonk::{pub_stmt_16_to_bytes, verify_l1_plonk_trace_direct, L1P_N_ROWS};
use bch_reccpu_prover::l1_plonk_l0a::build_l0a_plonk_trace;
use bch_reccpu_prover::l1_plonk_l0b::build_l0b_l1_plonk_trace;
use bch_reccpu_prover::outer_gkr4::OUTER_PUB_STMT_BYTES;
use bch_reccpu_prover::outer_whir_plonk::{
    prove_outer_plonk, verify_outer_plonk, OuterPlonkConfig, OuterPlonkProof, L1P64_N_ROWS,
};
use bch_reccpu_prover::rv32im_air::{verify_trace_direct, InnerProfile, PublicStatement};
use bch_reccpu_prover::sha256::hex_encode;

fn parse_profile(val: &str) -> Option<InnerProfile> {
    match val {
        "auto" => None,
        "m16" | "l0a" | "L0a" => Some(InnerProfile::L0A_M16),
        "m20" | "l0b" | "L0b" => Some(InnerProfile::L0B_M20),
        "l0b-1tree" | "3b" => Some(InnerProfile::L0B_1TREE_LB9_2R),
        "l0b-p2" | "3b-p2" => Some(InnerProfile::L0B_1TREE_P2),
        "l0b-zk-p2" | "5" | "stage5" => Some(InnerProfile::L0B_M19_ZK_P2),
        other => panic!("invalid --profile '{}': expected 'auto', 'm16', 'm20', '3b', '3b-p2', or '5'", other),
    }
}

fn parse_inner_pow(val: &str, profile: InnerProfile) -> InnerWhirConfig {
    match val {
        "prod" => InnerWhirConfig::prod(profile),
        "dev8" => InnerWhirConfig::dev_pow8(profile),
        other => {
            let bits: u32 = other
                .parse()
                .unwrap_or_else(|_| panic!("invalid --pow '{}': expected 'dev8', 'prod', or integer bits", other));
            InnerWhirConfig::uniform_pow(profile, bits)
        }
    }
}

fn parse_outer_pow(val: &str) -> OuterPlonkConfig {
    match val {
        "prod" => OuterPlonkConfig::PROD_128,
        "dev8" => OuterPlonkConfig::DEV_POW8,
        other => {
            let bits: u32 = other
                .parse()
                .unwrap_or_else(|_| panic!("invalid --pow '{}': expected 'dev8', 'prod', or integer bits", other));
            OuterPlonkConfig::uniform_pow(bits)
        }
    }
}

fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    let s = s.trim().strip_prefix("0x").unwrap_or(s.trim());
    if s.len() % 2 != 0 {
        return Err(format!("odd hex length {}", s.len()));
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    let bytes = s.as_bytes();
    for i in (0..bytes.len()).step_by(2) {
        let hi = (bytes[i] as char).to_digit(16).ok_or_else(|| format!("bad hex at {}", i))?;
        let lo = (bytes[i + 1] as char).to_digit(16).ok_or_else(|| format!("bad hex at {}", i + 1))?;
        out.push(((hi << 4) | lo) as u8);
    }
    Ok(out)
}

fn parse_ctx_hex(s: &str) -> [F; 4] {
    let bytes = hex_decode(s).unwrap_or_else(|e| panic!("invalid --ctx hex: {}", e));
    match bytes.len() {
        28 => std::array::from_fn(|i| {
            let mut buf = [0u8; 8];
            buf[0..7].copy_from_slice(&bytes[7 * i..7 * i + 7]);
            F(u64::from_le_bytes(buf))
        }),
        32 => std::array::from_fn(|i| {
            assert_eq!(
                bytes[8 * i + 7],
                0,
                "--ctx limb {} MSB byte must be 0x00 (< 2^56), got 0x{:02x}",
                i,
                bytes[8 * i + 7]
            );
            let mut buf = [0u8; 8];
            buf[0..7].copy_from_slice(&bytes[8 * i..8 * i + 7]);
            F(u64::from_le_bytes(buf))
        }),
        n => panic!("--ctx must be 28 bytes (4×7B limbs) or 32 bytes (64 hex chars), got {} bytes", n),
    }
}

fn json_extract_str<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{}\"", key);
    let idx = json.find(&pat)?;
    let rest = &json[idx + pat.len()..];
    let colon = rest.find(':')?;
    let after_colon = rest[colon + 1..].trim_start();
    let after_q = after_colon.strip_prefix('"')?;
    let end_q = after_q.find('"')?;
    Some(&after_q[..end_q])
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

fn bench_avx512_pow(bits: u32) {
    let mut s_sc = [[F(1); T]; 8];
    let n_iters = 400_000usize;
    let t1 = Instant::now();
    for _ in 0..(n_iters / 8) {
        for lane in 0..8 {
            permute(&mut s_sc[lane]);
        }
    }
    let dt_sc = t1.elapsed().as_secs_f64();

    let mut s_vx = [[F(1); T]; 8];
    let t2 = Instant::now();
    for _ in 0..(n_iters / 8) {
        permute_8x(&mut s_vx);
    }
    let dt_vx = t2.elapsed().as_secs_f64();
    assert_eq!(s_sc, s_vx);

    let mut tr_base = Gl16Transcript::init();
    tr_base.absorb(&[F(0x1234_5678), F(0x9ABC_DEF0), F(0xDEAD_BEEF)]);

    let mut tr_sc = tr_base.clone();
    let t_psc = Instant::now();
    let n_sc = tr_sc.grind_pow_scalar(bits);
    let ms_psc = t_psc.elapsed().as_secs_f64() * 1000.0;

    let mut tr_vx = tr_base.clone();
    let t_pvx = Instant::now();
    let n_vx = tr_vx.grind_pow(bits);
    let ms_pvx = t_pvx.elapsed().as_secs_f64() * 1000.0;

    let mut chk1 = tr_base.clone();
    let mut chk2 = tr_base.clone();
    assert!(chk1.check_pow(bits, n_sc));
    assert!(chk2.check_pow(bits, n_vx));

    println!(
        "[AVX-512 BENCH avx512f={}] 1-thread 400k perms: scalar={:.2} ms ({:.2} M/s) vs avx512={:.2} ms ({:.2} M/s) => {:.2}x speedup",
        has_avx512f(),
        dt_sc * 1000.0,
        (n_iters as f64 / 1e6) / dt_sc,
        dt_vx * 1000.0,
        (n_iters as f64 / 1e6) / dt_vx,
        dt_sc / dt_vx,
    );
    println!(
        "  {}-bit multi-thread PoW: scalar={:.1} ms (nonce={}) vs avx512={:.1} ms (nonce={}) => {:.2}x speedup",
        bits, ms_psc, n_sc, ms_pvx, n_vx, ms_psc / ms_pvx,
    );
}

fn cmd_prove_1hop(program: &str, pow_str: &str, out_dir: &str, ctx_hex: Option<&str>, seed32: [u8; 32]) {
    let t_e2e = Instant::now();

    // 1. Inner L0a (`RV32IM M16`, `130.96 b` Full-ZK)
    let ctx_ovr = ctx_hex.map(parse_ctx_hex);
    let (_elf, exec, stmt, inner_tr) =
        load_guest_instance_with_ctx(program, Some(InnerProfile::L0A_M16), ctx_ovr);
    verify_trace_direct(&inner_tr, &stmt).expect("direct RV32IM trace verify failed");

    let inner_cfg = parse_inner_pow(pow_str, InnerProfile::L0A_M16);
    let t_in = Instant::now();
    let inner_proof = prove_inner_rv32_with_seed32(&inner_tr, &stmt, seed32, &inner_cfg, ProofDefect::None);
    let ms_in = t_in.elapsed().as_secs_f64() * 1000.0;
    let vt_in = verify_inner_rv32(&inner_proof, &stmt, &inner_cfg).expect("inner L0a verify failed");

    // 2. Compile L0a verifier into On-Chain `L1_PLONK` (`32,768 × 32w + 8p`)
    let t_c = Instant::now();
    let (l1_trace, l1_bd) = build_l0a_plonk_trace(&inner_proof, &stmt, &inner_cfg)
        .expect("build_l0a_plonk_trace failed");
    let ms_compile = t_c.elapsed().as_secs_f64() * 1000.0;
    verify_l1_plonk_trace_direct(&l1_trace).expect("direct L1_PLONK trace verify failed");
    let pub_stmt_bytes = pub_stmt_16_to_bytes(&l1_trace.pub_words);

    // 3. Outer 2-Tree `SHA256-WHIR` (`M_w = 20, M_pre = 18`) + `4-ary GKR-LogUp` (`7,344 B`)
    let outer_cfg = parse_outer_pow(pow_str);
    let (outer_proof, stats) =
        prove_outer_plonk(&l1_trace, outer_cfg).expect("prove_outer_plonk failed");

    // 4. Independent Rust verification + codec roundtrip
    let outer_bin = outer_proof.to_bytes(&outer_cfg);
    let decoded = OuterPlonkProof::from_bytes(&outer_bin, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("OuterPlonkProof::from_bytes roundtrip failed");
    assert_eq!(decoded, outer_proof);

    let tv = Instant::now();
    let vtr = verify_outer_plonk(&decoded, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk failed");
    let ms_verify = tv.elapsed().as_secs_f64() * 1000.0;

    // 5. Write all artifacts into `out_dir`
    let dir = Path::new(out_dir);
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("mkdir {}: {}", out_dir, e));

    std::fs::write(dir.join("outer_proof.bin"), &outer_bin).expect("write outer_proof.bin");
    std::fs::write(
        dir.join("outer_proof.json"),
        outer_proof.to_json_string(&stats.rt_pre, &pub_stmt_bytes, &outer_cfg),
    )
    .expect("write outer_proof.json");
    std::fs::write(dir.join("pub_stmt.bin"), &pub_stmt_bytes).expect("write pub_stmt.bin");
    let rt_pre_json = format!(
        concat!(
            "{{\n",
            "  \"schema\": \"bch-l1plonk-32w8p-rtpre-v1\",\n",
            "  \"program\": \"{}\",\n",
            "  \"pow\": \"{}\",\n",
            "  \"fold_pow\": [{}, {}, {}],\n",
            "  \"query_pow\": [{}, {}, {}],\n",
            "  \"domain_header_hex\": \"{}\",\n",
            "  \"rt_pre\": \"{}\",\n",
            "  \"rt_w\": \"{}\",\n",
            "  \"used_rows\": {},\n",
            "  \"total_rows\": {},\n",
            "  \"num_wires\": {}\n",
            "}}\n"
        ),
        program,
        pow_str,
        outer_cfg.fold_pow[0], outer_cfg.fold_pow[1], outer_cfg.fold_pow[2],
        outer_cfg.query_pow[0], outer_cfg.query_pow[1], outer_cfg.query_pow[2],
        hex_encode(&outer_cfg.domain_header()),
        hex_encode(&stats.rt_pre),
        hex_encode(&outer_proof.rt_w),
        l1_bd.total_used,
        L1P_N_ROWS,
        l1_trace.num_wires,
    );
    std::fs::write(dir.join("rt_pre.json"), rt_pre_json).expect("write rt_pre.json");
    std::fs::write(
        dir.join("parity.json"),
        vtr.to_parity_json(
            &stats.rt_pre,
            &outer_proof.rt_w,
            &pub_stmt_bytes,
            &outer_proof.w_eval,
            &outer_proof.p_eval,
            &outer_proof.w_next_eval,
        ),
    )
    .expect("write parity.json");

    let bd = &stats.breakdown;
    let rss_str = read_peak_rss_mb()
        .map(|m| format!("{:.1} MB", m))
        .unwrap_or_else(|| "n/a".to_string());
    println!(
        "[PROVE-1HOP {} pow={}] PASS! out={} | cycles={} rom={} init={} | L0a={:.2}s ({} perms) | L1_PLONK={}/{} ({:.1}%, spare={}, compile={:.1}ms) | Outer={:.2}s (pre={:.2}s w={:.2}s gkr={:.2}s zc={:.2}s sh={:.2}s whir={:.2}s) | E2E={:.2}s | verify={:.2}ms | peak_rss={}",
        program,
        pow_str,
        out_dir,
        exec.steps.len(),
        stmt.rom.len(),
        stmt.elf_init.len(),
        ms_in / 1000.0,
        vt_in.total_dm_gl16_perms,
        l1_bd.total_used,
        L1P_N_ROWS,
        100.0 * l1_bd.total_used as f64 / L1P_N_ROWS as f64,
        L1P_N_ROWS - l1_bd.total_used,
        ms_compile,
        stats.ms_total / 1000.0,
        stats.ms_tree_pre / 1000.0,
        stats.ms_tree_w / 1000.0,
        stats.ms_gkr4 / 1000.0,
        stats.ms_zc / 1000.0,
        stats.ms_sh / 1000.0,
        stats.ms_whir / 1000.0,
        t_e2e.elapsed().as_secs_f64(),
        ms_verify,
        rss_str,
    );
    println!(
        "  proof={} B ({:.2} KB) | gkr4={} zc={} sh={} whir={} | w=({}+{}) pre=({}+{}) t1=({}+{}) t2=({}+{}) | sibs={:?} | rt_pre={}",
        bd.total_bytes,
        bd.total_bytes as f64 / 1024.0,
        bd.gkr4_bytes,
        bd.zc_and_evals_bytes,
        bd.shift_bytes,
        bd.whir_sc_and_final_bytes,
        bd.leaves_w_bytes, bd.sibs_w_bytes,
        bd.leaves_pre_bytes, bd.sibs_pre_bytes,
        bd.leaves_t1_bytes, bd.sibs_t1_bytes,
        bd.leaves_t2_bytes, bd.sibs_t2_bytes,
        bd.sib_counts,
        hex_encode(&stats.rt_pre),
    );
}

fn cmd_prove_3b(program: &str, pow_str: &str, out_dir: &str, ctx_hex: Option<&str>, seed32: [u8; 32]) {
    cmd_prove_3b_profile(program, pow_str, out_dir, ctx_hex, seed32, InnerProfile::L0B_1TREE_LB9_2R, "3b");
}

fn cmd_prove_3b_p2(program: &str, pow_str: &str, out_dir: &str, ctx_hex: Option<&str>, seed32: [u8; 32]) {
    cmd_prove_3b_profile(program, pow_str, out_dir, ctx_hex, seed32, InnerProfile::L0B_1TREE_P2, "3b-p2");
}

fn cmd_prove_5(program: &str, pow_str: &str, out_dir: &str, ctx_hex: Option<&str>, seed32: [u8; 32]) {
    cmd_prove_3b_profile(program, pow_str, out_dir, ctx_hex, seed32, InnerProfile::L0B_M19_ZK_P2, "5");
}

fn cmd_prove_3b_profile(
    program: &str,
    pow_str: &str,
    out_dir: &str,
    ctx_hex: Option<&str>,
    seed32: [u8; 32],
    profile: InnerProfile,
    stage_label: &str,
) {
    let t_e2e = Instant::now();

    // 1. Inner L0b (`L0B_1TREE_LB9_2R`, `L0B_1TREE_P2`, or Stage 5 Full-ZK `L0B_M19_ZK_P2`)
    let ctx_ovr = ctx_hex.map(parse_ctx_hex);
    let (_elf, exec, stmt, inner_tr) =
        load_guest_instance_with_ctx(program, Some(profile), ctx_ovr);
    verify_trace_direct(&inner_tr, &stmt).expect("direct RV32IM trace verify failed");

    let inner_cfg = parse_inner_pow(pow_str, profile);
    let t_in = Instant::now();
    let inner_proof = prove_inner_rv32_with_seed32(&inner_tr, &stmt, seed32, &inner_cfg, ProofDefect::None);
    let ms_in = t_in.elapsed().as_secs_f64() * 1000.0;
    let vt_in =
        verify_inner_rv32(&inner_proof, &stmt, &inner_cfg).expect("inner L0b 1-tree verify failed");

    // 2. Compile L0b 1-tree verifier directly into 100%-unchanged On-Chain `L1_PLONK_32K` (`32,768 × 32w + 8p`)
    let t_c = Instant::now();
    let (l1_trace, l1_bd) = build_l0b_l1_plonk_trace(&inner_proof, &stmt, &inner_cfg)
        .expect("build_l0b_l1_plonk_trace failed");
    let ms_compile = t_c.elapsed().as_secs_f64() * 1000.0;
    verify_l1_plonk_trace_direct(&l1_trace).expect("direct L1_PLONK trace verify failed");
    let pub_stmt_bytes = pub_stmt_16_to_bytes(&l1_trace.pub_words);

    // 3. Outer 2-Tree `SHA256-WHIR` (`M_w = 20, M_pre = 18`) + `4-ary GKR-LogUp` (`7,344 B`) — 100% unchanged!
    let outer_cfg = parse_outer_pow(pow_str);
    let (outer_proof, stats) =
        prove_outer_plonk(&l1_trace, outer_cfg).expect("prove_outer_plonk failed");

    // 4. Independent Rust verification + codec roundtrip
    let outer_bin = outer_proof.to_bytes(&outer_cfg);
    let decoded =
        OuterPlonkProof::from_bytes(&outer_bin, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
            .expect("OuterPlonkProof::from_bytes roundtrip failed");
    assert_eq!(decoded, outer_proof);

    let tv = Instant::now();
    let vtr = verify_outer_plonk(&decoded, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk failed");
    let ms_verify = tv.elapsed().as_secs_f64() * 1000.0;

    // 5. Write exact same directory artifact format consumed by unchanged `onchain/tx.mjs`
    let dir = Path::new(out_dir);
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("mkdir {}: {}", out_dir, e));

    std::fs::write(dir.join("outer_proof.bin"), &outer_bin).expect("write outer_proof.bin");
    std::fs::write(
        dir.join("outer_proof.json"),
        outer_proof.to_json_string(&stats.rt_pre, &pub_stmt_bytes, &outer_cfg),
    )
    .expect("write outer_proof.json");
    std::fs::write(dir.join("pub_stmt.bin"), &pub_stmt_bytes).expect("write pub_stmt.bin");
    let prog_hash_hex = hex_encode(&pub_stmt_bytes[0..40]);
    let rt_pre_json = format!(
        concat!(
            "{{\n",
            "  \"schema\": \"bch-l1plonk-32w8p-rtpre-v1\",\n",
            "  \"stage\": \"{}\",\n",
            "  \"inner_profile\": \"{}\",\n",
            "  \"program\": \"{}\",\n",
            "  \"prog_hash_gl16\": \"{}\",\n",
            "  \"pow\": \"{}\",\n",
            "  \"fold_pow\": [{}, {}, {}],\n",
            "  \"query_pow\": [{}, {}, {}],\n",
            "  \"domain_header_hex\": \"{}\",\n",
            "  \"rt_pre\": \"{}\",\n",
            "  \"rt_w\": \"{}\",\n",
            "  \"used_rows\": {},\n",
            "  \"total_rows\": {},\n",
            "  \"num_wires\": {}\n",
            "}}\n"
        ),
        stage_label,
        profile.name,
        program,
        prog_hash_hex,
        pow_str,
        outer_cfg.fold_pow[0], outer_cfg.fold_pow[1], outer_cfg.fold_pow[2],
        outer_cfg.query_pow[0], outer_cfg.query_pow[1], outer_cfg.query_pow[2],
        hex_encode(&outer_cfg.domain_header()),
        hex_encode(&stats.rt_pre),
        hex_encode(&outer_proof.rt_w),
        l1_bd.total_used,
        L1P_N_ROWS,
        l1_trace.num_wires,
    );
    std::fs::write(dir.join("rt_pre.json"), rt_pre_json).expect("write rt_pre.json");
    std::fs::write(
        dir.join("parity.json"),
        vtr.to_parity_json(
            &stats.rt_pre,
            &outer_proof.rt_w,
            &pub_stmt_bytes,
            &outer_proof.w_eval,
            &outer_proof.p_eval,
            &outer_proof.w_next_eval,
        ),
    )
    .expect("write parity.json");

    let bd = &stats.breakdown;
    let rss_str = read_peak_rss_mb()
        .map(|m| format!("{:.1} MB", m))
        .unwrap_or_else(|| "n/a".to_string());
    println!(
        "[PROVE-{} {} pow={}] PASS! out={} | cycles={} rom={} init={} p2_calls={} | L0b={:.2}s ({} perms) | L1_PLONK={}/{} ({:.1}%, spare={}, compile={:.1}ms) | Outer={:.2}s (pre={:.2}s w={:.2}s gkr={:.2}s zc={:.2}s sh={:.2}s whir={:.2}s) | E2E={:.2}s | verify={:.2}ms | peak_rss={}",
        stage_label.to_uppercase(),
        program,
        pow_str,
        out_dir,
        exec.steps.len(),
        stmt.rom.len(),
        stmt.elf_init.len(),
        exec.p2_calls.len(),
        ms_in / 1000.0,
        vt_in.total_dm_gl16_perms,
        l1_bd.total_used,
        L1P_N_ROWS,
        100.0 * l1_bd.total_used as f64 / L1P_N_ROWS as f64,
        l1_bd.spare_rows,
        ms_compile,
        stats.ms_total / 1000.0,
        stats.ms_tree_pre / 1000.0,
        stats.ms_tree_w / 1000.0,
        stats.ms_gkr4 / 1000.0,
        stats.ms_zc / 1000.0,
        stats.ms_sh / 1000.0,
        stats.ms_whir / 1000.0,
        t_e2e.elapsed().as_secs_f64(),
        ms_verify,
        rss_str,
    );
    println!(
        "  proof={} B ({:.2} KB) | prog_hash={} | rt_pre={} | sibs={:?}",
        bd.total_bytes,
        bd.total_bytes as f64 / 1024.0,
        prog_hash_hex,
        hex_encode(&stats.rt_pre),
        bd.sib_counts,
    );
}

fn cmd_emu_ivc(
    program: &str,
    ctx_hex: Option<&str>,
    elf_path: Option<&str>,
    witness_path: Option<&str>,
) {
    let ctx_f = ctx_hex.map(parse_ctx_hex).unwrap_or([F::ZERO; 4]);
    let ctx_u64 = ctx_f.map(|x| x.0);
    let (elf, pub_in, wit, exp_opt, _default_k) = load_ivc_guest_with_overrides(
        program,
        ctx_u64,
        elf_path.map(Path::new),
        witness_path.map(Path::new),
    )
    .expect("load_ivc_guest_with_overrides failed");

    let max_cycles = 64 * 4095;
    let exec = emulate_elf_chunked(&elf, &pub_in, &wit, &ctx_u64, max_cycles, 0)
        .expect("emulate_elf_chunked failed");
    let stmt0 = PublicStatement::from_elf_chunk(&elf, &exec.chunks[0], &pub_in, ctx_f)
        .expect("PublicStatement::from_elf_chunk failed");
    let mut prog_hash_bytes = [0u8; 40];
    for i in 0..5 {
        prog_hash_bytes[8 * i..8 * i + 8].copy_from_slice(&stmt0.prog_hash_gl16[i].0.to_le_bytes());
    }
    let mut pub_out_bytes = [0u8; 32];
    for i in 0..8 {
        let w = *exec.pub_outputs.get(&(i as u32)).unwrap_or(&0);
        if let Some(exp) = exp_opt {
            assert_eq!(w, exp[i], "emu-ivc pub_out[{}] mismatch", i);
        }
        pub_out_bytes[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    let active_chunks = exec.chunks.len();
    let k_chunks = next_ivc_chunk_count(active_chunks).unwrap_or(0);
    println!(
        "{{\"program\":\"{}\",\"exit_code\":{},\"total_cycles\":{},\"total_p2_calls\":{},\"active_chunks\":{},\"k_chunks\":{},\"rom_words\":{},\"init_words\":{},\"prog_hash_gl16\":\"{}\",\"pub_out_hex\":\"{}\"}}",
        program,
        exec.exit_code,
        exec.total_cycles,
        exec.total_p2_calls,
        active_chunks,
        k_chunks,
        elf.code_words.len(),
        elf.init_words.len(),
        hex_encode(&prog_hash_bytes),
        hex_encode(&pub_out_bytes),
    );
}

fn cmd_prove_ivc(
    program: &str,
    pow_str: &str,
    out_dir: &str,
    ctx_hex: Option<&str>,
    forced_k: Option<usize>,
    elf_path: Option<&str>,
    witness_path: Option<&str>,
) {
    let mode = match pow_str {
        "prod" | "prod128" => IvcMode::Prod128,
        "dev8" | "dev" => IvcMode::Dev8,
        other => panic!("prove-ivc --pow expects 'dev8' or 'prod', got '{}'", other),
    };
    let ctx_f = ctx_hex.map(parse_ctx_hex).unwrap_or([F::ZERO; 4]);
    let ctx_u64 = ctx_f.map(|x| x.0);

    let (elf, pub_in, wit, exp_opt, _default_k) = load_ivc_guest_with_overrides(
        program,
        ctx_u64,
        elf_path.map(Path::new),
        witness_path.map(Path::new),
    )
    .expect("load_ivc_guest_with_overrides failed");
    let out = prove_ivc_tree(&elf, &pub_in, &wit, ctx_u64, forced_k, mode)
        .expect("prove_ivc_tree failed");

    // Cross-check expected public outputs
    assert_eq!(out.pub_stmt.n_pub_out as usize, 8, "IVC guest must emit 8 pub_out words");
    let mut pub_out_bytes = [0u8; 32];
    for k in 0..8 {
        if let Some(exp_out) = exp_opt {
            assert_eq!(out.pub_stmt.pub_out[k], (k as u32, exp_out[k]), "pub_out[{}] mismatch", k);
        }
        pub_out_bytes[4 * k..4 * k + 4].copy_from_slice(&out.pub_stmt.pub_out[k].1.to_le_bytes());
    }
    let pub_out_hex = hex_encode(&pub_out_bytes);

    let outer_cfg = mode.outer_cfg();
    let outer_bin = out.proof.to_bytes(&outer_cfg);
    let decoded = OuterPlonkProof::from_bytes(&outer_bin, &out.rt_pre, &out.pub_stmt_bytes, &outer_cfg)
        .expect("OuterPlonkProof::from_bytes roundtrip failed");
    assert_eq!(decoded, out.proof);

    let tv = Instant::now();
    let _vtr = verify_outer_plonk(&decoded, &out.rt_pre, &out.pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk (64K) failed");
    let ms_verify = tv.elapsed().as_secs_f64() * 1000.0;

    let dir = Path::new(out_dir);
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("mkdir {}: {}", out_dir, e));
    std::fs::write(dir.join("outer_proof.bin"), &outer_bin).expect("write outer_proof.bin");
    std::fs::write(dir.join("pub_stmt.bin"), &out.pub_stmt_bytes).expect("write pub_stmt.bin");

    let prog_hash_hex = hex_encode(&out.pub_stmt_bytes[0..40]);
    let rt_pre_hex = hex_encode(&out.rt_pre);
    let st = &out.stats;
    let bd = &st.outer_stats.breakdown;
    let rss_str = read_peak_rss_mb()
        .map(|m| format!("{:.1} MB", m))
        .unwrap_or_else(|| "n/a".to_string());

    let rt_pre_json = format!(
        concat!(
            "{{\n",
            "  \"schema\": \"bch-l1plonk-64k-ivc-rtpre-v1\",\n",
            "  \"stage\": \"ivc\",\n",
            "  \"program\": \"{}\",\n",
            "  \"prog_hash_gl16\": \"{}\",\n",
            "  \"pub_out_hex\": \"{}\",\n",
            "  \"pow\": \"{}\",\n",
            "  \"k_chunks\": {},\n",
            "  \"active_chunks\": {},\n",
            "  \"total_cycles\": {},\n",
            "  \"total_p2_calls\": {},\n",
            "  \"tree_levels\": {},\n",
            "  \"fold_pow\": [{}, {}, {}],\n",
            "  \"query_pow\": [{}, {}, {}],\n",
            "  \"domain_header_hex\": \"{}\",\n",
            "  \"rt_pre\": \"{}\",\n",
            "  \"rt_w\": \"{}\",\n",
            "  \"used_rows\": {},\n",
            "  \"total_rows\": {},\n",
            "  \"proof_bytes\": {},\n",
            "  \"ms_chunks\": {:.1},\n",
            "  \"ms_leaf2\": {:.1},\n",
            "  \"ms_node2\": {:.1},\n",
            "  \"ms_root64_build\": {:.1},\n",
            "  \"ms_outer_64k\": {:.1},\n",
            "  \"ms_total\": {:.1}\n",
            "}}\n"
        ),
        program,
        prog_hash_hex,
        pub_out_hex,
        pow_str,
        st.k_chunks,
        st.active_chunks,
        st.total_cycles,
        st.total_p2_calls,
        st.tree_levels,
        outer_cfg.fold_pow[0], outer_cfg.fold_pow[1], outer_cfg.fold_pow[2],
        outer_cfg.query_pow[0], outer_cfg.query_pow[1], outer_cfg.query_pow[2],
        hex_encode(&outer_cfg.domain_header()),
        rt_pre_hex,
        hex_encode(&out.proof.rt_w),
        st.root64_used_rows,
        L1P64_N_ROWS,
        outer_bin.len(),
        st.ms_chunks,
        st.ms_leaf2,
        st.ms_node2,
        st.ms_root64_build,
        st.ms_outer_64k,
        st.ms_total,
    );
    std::fs::write(dir.join("rt_pre.json"), rt_pre_json).expect("write rt_pre.json");

    println!(
        "[PROVE-IVC {} pow={} K={}] PASS! out={} | cycles={} p2={} active_chunks={} | ROOT64={}/{} | proof={} B ({:.2} KB) | chunks={:.2}s leaf2={:.2}s node2={:.2}s outer64={:.2}s total={:.2}s | verify={:.2}ms | peak_rss={}",
        program,
        pow_str,
        st.k_chunks,
        out_dir,
        st.total_cycles,
        st.total_p2_calls,
        st.active_chunks,
        st.root64_used_rows,
        L1P64_N_ROWS,
        bd.total_bytes,
        bd.total_bytes as f64 / 1024.0,
        st.ms_chunks / 1000.0,
        st.ms_leaf2 / 1000.0,
        st.ms_node2 / 1000.0,
        st.ms_outer_64k / 1000.0,
        st.ms_total / 1000.0,
        ms_verify,
        rss_str,
    );
    println!(
        "  prog_hash={} | rt_pre={} | sibs={:?}",
        prog_hash_hex,
        rt_pre_hex,
        bd.sib_counts,
    );
}

fn cmd_verify_ivc(in_dir: &str, pow_override: Option<&str>) {
    let dir = Path::new(in_dir);
    let outer_bin = std::fs::read(dir.join("outer_proof.bin"))
        .unwrap_or_else(|e| panic!("read outer_proof.bin: {}", e));
    let pub_vec = std::fs::read(dir.join("pub_stmt.bin"))
        .unwrap_or_else(|e| panic!("read pub_stmt.bin: {}", e));
    assert_eq!(pub_vec.len(), OUTER_PUB_STMT_BYTES, "pub_stmt.bin must be 128 B");
    let mut pub_stmt_bytes = [0u8; OUTER_PUB_STMT_BYTES];
    pub_stmt_bytes.copy_from_slice(&pub_vec);

    let rt_json = std::fs::read_to_string(dir.join("rt_pre.json"))
        .unwrap_or_else(|e| panic!("read rt_pre.json: {}", e));
    let rt_pre_hex = json_extract_str(&rt_json, "rt_pre").expect("missing rt_pre in rt_pre.json");
    let rt_pre_vec = hex_decode(rt_pre_hex).expect("bad rt_pre hex");
    let rt_pre: [u8; 32] = rt_pre_vec.try_into().expect("rt_pre must be 32 bytes");
    let pow_str = pow_override
        .or_else(|| json_extract_str(&rt_json, "pow"))
        .unwrap_or("dev8");
    let outer_cfg = match pow_str {
        "prod" | "prod128" => OuterPlonkConfig::PROD_128_64K,
        "dev8" | "dev" => OuterPlonkConfig::DEV_POW8_64K,
        other => panic!("verify-ivc --pow expects 'dev8' or 'prod', got '{}'", other),
    };

    let t0 = Instant::now();
    let proof = OuterPlonkProof::from_bytes(&outer_bin, &rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("OuterPlonkProof::from_bytes failed");
    let _vtr = verify_outer_plonk(&proof, &rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk (64K) failed");
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[VERIFY-IVC PASS] dir={} pow={} | proof={} B | verify={:.2}ms | rt_pre={}",
        in_dir,
        pow_str,
        outer_bin.len(),
        ms,
        hex_encode(&rt_pre),
    );
}

fn cmd_verify_1hop(in_dir: &str, pow_override: Option<&str>) {
    let dir = Path::new(in_dir);
    let outer_bin = std::fs::read(dir.join("outer_proof.bin"))
        .unwrap_or_else(|e| panic!("read outer_proof.bin: {}", e));
    let pub_vec = std::fs::read(dir.join("pub_stmt.bin"))
        .unwrap_or_else(|e| panic!("read pub_stmt.bin: {}", e));
    assert_eq!(pub_vec.len(), OUTER_PUB_STMT_BYTES, "pub_stmt.bin must be 128 B");
    let mut pub_stmt_bytes = [0u8; OUTER_PUB_STMT_BYTES];
    pub_stmt_bytes.copy_from_slice(&pub_vec);

    let rt_json = std::fs::read_to_string(dir.join("rt_pre.json"))
        .unwrap_or_else(|e| panic!("read rt_pre.json: {}", e));
    let rt_pre_hex = json_extract_str(&rt_json, "rt_pre").expect("missing rt_pre in rt_pre.json");
    let rt_pre_vec = hex_decode(rt_pre_hex).expect("bad rt_pre hex");
    let rt_pre: [u8; 32] = rt_pre_vec.try_into().expect("rt_pre must be 32 bytes");
    let pow_str = pow_override
        .or_else(|| json_extract_str(&rt_json, "pow"))
        .unwrap_or("dev8");
    let outer_cfg = parse_outer_pow(pow_str);

    let t0 = Instant::now();
    let proof = OuterPlonkProof::from_bytes(&outer_bin, &rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("OuterPlonkProof::from_bytes failed");
    let vtr = verify_outer_plonk(&proof, &rt_pre, &pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk failed");
    let ms = t0.elapsed().as_secs_f64() * 1000.0;

    println!(
        "[VERIFY-1HOP PASS] dir={} pow={} | proof={} B | verify={:.2}ms | rt_pre={} | rt_w={} | q=[{},{},{}]",
        in_dir,
        pow_str,
        outer_bin.len(),
        ms,
        hex_encode(&rt_pre),
        hex_encode(&proof.rt_w),
        vtr.q0_u.len(),
        vtr.q1_u.len(),
        vtr.q2_u.len(),
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().map(|s| s.as_str()).unwrap_or("bench");

    let mut program = "rollup".to_string();
    let mut profile_str = "auto".to_string();
    let mut pow_str: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut dir_path: Option<String> = None;
    let mut ctx_hex: Option<String> = None;
    let mut elf_path: Option<String> = None;
    let mut witness_path: Option<String> = None;
    let mut seed_opt: Option<u64> = None;
    let mut forced_k: Option<usize> = None;
    let mut pow_bench_bits = 24u32;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--program" | "-p" => {
                i += 1;
                program = args[i].clone();
            }
            "--profile" => {
                i += 1;
                profile_str = args[i].clone();
            }
            "--pow" => {
                i += 1;
                pow_str = Some(args[i].clone());
            }
            "--out" | "-o" => {
                i += 1;
                out_path = Some(args[i].clone());
            }
            "--dir" | "-d" => {
                i += 1;
                dir_path = Some(args[i].clone());
            }
            "--ctx" => {
                i += 1;
                ctx_hex = Some(args[i].clone());
            }
            "--elf" => {
                i += 1;
                elf_path = Some(args[i].clone());
            }
            "--witness" => {
                i += 1;
                witness_path = Some(args[i].clone());
            }
            "--stage" => {
                i += 1;
                if args[i] == "5" {
                    profile_str = "5".to_string();
                } else {
                    profile_str = args[i].clone();
                }
            }
            "--seed" => {
                i += 1;
                seed_opt = Some(args[i].parse().expect("invalid --seed"));
            }
            "--k" => {
                i += 1;
                forced_k = Some(args[i].parse().expect("invalid --k"));
            }
            "--bits" => {
                i += 1;
                pow_bench_bits = args[i].parse().expect("invalid --bits");
            }
            other => panic!("unknown argument '{}'", other),
        }
        i += 1;
    }

    let resolve_seed32 = || -> [u8; 32] {
        match seed_opt {
            Some(s) => expand_zk_seed_u64(s),
            None => os_random_seed32().expect("failed to obtain 256-bit CSPRNG entropy from /dev/urandom"),
        }
    };

    match cmd {
        "bench-pow" => {
            bench_avx512_pow(pow_bench_bits);
        }
        "prove-1hop" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let out_dir = out_path.as_deref().expect("prove-1hop requires --out <dir>");
            cmd_prove_1hop(&program, p_str, out_dir, ctx_hex.as_deref(), resolve_seed32());
        }
        "verify-1hop" | "verify-3b" | "verify-3b-p2" | "verify-5" => {
            let in_dir = dir_path
                .as_deref()
                .or(out_path.as_deref())
                .expect("verify-1hop/verify-3b/verify-3b-p2/verify-5 requires --dir <dir>");
            cmd_verify_1hop(in_dir, pow_str.as_deref());
        }
        "prove-3b" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let out_dir = out_path.as_deref().expect("prove-3b requires --out <dir>");
            cmd_prove_3b(&program, p_str, out_dir, ctx_hex.as_deref(), resolve_seed32());
        }
        "prove-3b-p2" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let out_dir = out_path.as_deref().expect("prove-3b-p2 requires --out <dir>");
            cmd_prove_3b_p2(&program, p_str, out_dir, ctx_hex.as_deref(), resolve_seed32());
        }
        "prove-5" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let out_dir = out_path.as_deref().expect("prove-5 requires --out <dir>");
            cmd_prove_5(&program, p_str, out_dir, ctx_hex.as_deref(), resolve_seed32());
        }
        "emu-ivc" => {
            cmd_emu_ivc(&program, ctx_hex.as_deref(), elf_path.as_deref(), witness_path.as_deref());
        }
        "prove-ivc" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let out_dir = out_path.as_deref().expect("prove-ivc requires --out <dir>");
            cmd_prove_ivc(
                &program,
                p_str,
                out_dir,
                ctx_hex.as_deref(),
                forced_k,
                elf_path.as_deref(),
                witness_path.as_deref(),
            );
        }
        "verify-ivc" => {
            let in_dir = dir_path
                .as_deref()
                .or(out_path.as_deref())
                .expect("verify-ivc requires --dir <dir>");
            cmd_verify_ivc(in_dir, pow_str.as_deref());
        }
        "bench" | "prove" => {
            let p_str = pow_str.as_deref().unwrap_or("dev8");
            let progs: Vec<&str> = if program == "all" {
                vec!["fib", "rollup", "sha256"]
            } else {
                vec![program.as_str()]
            };
            let prof_ovr = parse_profile(&profile_str);
            for prog in progs {
                let (_elf, exec, stmt, trace) = load_guest_instance(prog, prof_ovr);
                verify_trace_direct(&trace, &stmt).expect("direct trace verify failed");
                let cfg = parse_inner_pow(p_str, stmt.profile);

                let tp = Instant::now();
                let proof = prove_inner_rv32_with_seed32(&trace, &stmt, resolve_seed32(), &cfg, ProofDefect::None);
                let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

                let raw = proof.to_bytes();
                let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes roundtrip failed");
                assert_eq!(proof, dec);

                let tv = Instant::now();
                let vt = verify_inner_rv32(&dec, &stmt, &cfg).expect("inner verify failed");
                let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

                if let Some(ref out) = out_path {
                    std::fs::write(out, &raw)
                        .unwrap_or_else(|e| panic!("failed to write {}: {}", out, e));
                }

                let rss_str = read_peak_rss_mb()
                    .map(|m| format!("{:.1} MB", m))
                    .unwrap_or_else(|| "n/a".to_string());

                println!(
                    "[BCH-RECCPU {} {} pow={}] avx512={} | cycles={} rom={} init={} | proof={} B | PUB={} B | prove={:.1} ms | verify={:.2} ms | perms={} | peak_rss={}",
                    stmt.profile.name,
                    prog,
                    p_str,
                    has_avx512f(),
                    exec.steps.len(),
                    stmt.rom.len(),
                    stmt.elf_init.len(),
                    raw.len(),
                    PUB_STMT_BYTES,
                    prove_ms,
                    verify_ms,
                    vt.total_dm_gl16_perms,
                    rss_str,
                );
            }
        }
        other => {
            eprintln!("Usage: bch-reccpu-prover [prove-1hop|verify-1hop|prove-3b|verify-3b|prove-3b-p2|verify-3b-p2|prove-5|verify-5|bench|prove|bench-pow] [--program fib|rollup|sha256|rust_sha256|rust_rollup_compact|rust_rollup_p2|rust_rollup_pq_signed|private_pool|private_rollup|all] [--pow dev8|prod|<bits>] [--out <dir>] [--dir <dir>] [--ctx <hex32>] [--seed <u64>]");
            panic!("unknown subcommand '{}'", other);
        }
    }
}
