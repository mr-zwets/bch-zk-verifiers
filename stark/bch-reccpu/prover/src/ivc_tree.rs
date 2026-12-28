#![allow(dead_code)]
//! Complete Multi-Chunk Binary-Tree IVC Prover & Verifier (`K ∈ {2, 4, 8, 16, 32, 64}` chunks,
//! up to `262,080` RV32IM cycles + `8,192` native Poseidon2 calls) settling directly on-chain
//! via **`L1_PLONK_64K`** (`65,536 × (32w + 8p)`, `128.3298 b` outer SHA-256 WHIR -> **`128.3113 b` E2E** at `K = 64`!).
//!
//! ## Exact 3-Tier Pure-`L1_PLONK` Architecture (ZERO `WCPU`, ONE PLONK AIR Everywhere!)
//! - **Tier 0 (`L0B_CHUNK_P2`):** `8,192 × 64`, `m0 = 19`, `142.6600 b` (`pow <= 28`), up to `4,095` cycles + `128` P2/chunk.
//! - **Tier 1 (`IVC_PLONK_128K`):** `131,072 × (32w + 8p)`, `m_w = 22`, `140.9800 b` (`pow <= 28`):
//!     * `IVC_LEAF2` (`80,134 / 131,072`, `+50,938` spare): verifies `2 × L0B_CHUNK_P2`.
//!     * `IVC_NODE2` (`118,273 / 131,072`, `+12,799` spare): verifies `2 × IVC_PLONK_128K` (`LEAF2` or `NODE2`).
//! - **Tier 2 (`L1_PLONK_64K`):** `65,536 × (32w + 8p)`, `m_w = 21`, `128.3298 b` outer SHA-256 WHIR (`pow <= 28`):
//!     * `IVC_ROOT_64K` (`59,572 / 65,536`, `+5,964` spare): verifies `1 × IVC_PLONK_128K` (`LEAF2` for `K = 2`,
//!       `NODE2` for `K ∈ {4, 8, 16, 32, 64}`), anchors `state_in == INIT_STATE_HASH`, `v_self_hash == RT_PRE_NODE2`,
//!       `halted_out == 1`, `exit_code == 0`, and emits canonical `PubStmtBytes` (`128 B`)!

use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use crate::dm_gl16::Digest5;
use crate::elf::ElfImage;
use crate::emu::{emulate_elf_chunked, CHUNK_PC_INIT, SYSCALL_HALT};
use crate::field::F;
use crate::inner_rv32im::{
    prove_inner_rv32, verify_inner_rv32, InnerWhirConfig, ProofDefect, PubStmtBytes, MAX_PUB_IN,
    MAX_PUB_OUT,
};
use crate::ivc_plonk::{
    prove_ivc_plonk, verify_ivc_plonk, IvcPlonkPrecomp, IvcPlonkProfile, IvcPlonkProof,
    IvcPlonkWhirConfig,
};
use crate::ivc_plonk_ver::{build_ivc_node2_trace, build_ivc_root_64k_trace};
use crate::ivc_stmt::NodeStatement;
use crate::l1_plonk::{pub_stmt_16_to_bytes, verify_l1_plonk_trace_direct};
use crate::l1_plonk_l0b::build_ivc_leaf2_trace;
use crate::outer_whir_plonk_64k::{
    precompute_outer_plonk_64k_rt_pre, prove_outer_plonk_64k_with_precomp, verify_outer_plonk_64k,
    OuterPlonk64KConfig, OuterPlonk64KPrecomp, OuterPlonk64KProof, OuterPlonk64KStats,
};
use crate::rv32im_air::{build_rv32im_chunk_trace, PublicStatement};

/// Security / PoW mode for the entire 3-tier IVC pipeline.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum IvcMode {
    /// Fast development / test mode (`pow = 8` on all 3 tiers).
    Dev8,
    /// Full 128-bit production mode (`pow = 28` on all 3 tiers -> `128.3113 b` E2E at `K = 64`!).
    Prod128,
}

impl IvcMode {
    #[inline]
    pub fn inner_cfg(self) -> InnerWhirConfig {
        match self {
            IvcMode::Dev8 => InnerWhirConfig::dev_pow8_l0b_chunk_p2(),
            IvcMode::Prod128 => InnerWhirConfig::prod_l0b_chunk_p2(),
        }
    }

    #[inline]
    pub fn p128k_cfg(self) -> IvcPlonkWhirConfig {
        match self {
            IvcMode::Dev8 => IvcPlonkWhirConfig::dev_pow8(IvcPlonkProfile::P128K),
            IvcMode::Prod128 => IvcPlonkWhirConfig {
                profile: IvcPlonkProfile::P128K,
                fold_pow: IvcPlonkProfile::P128K.prod_fold_pow,
                query_pow: IvcPlonkProfile::P128K.prod_query_pow,
            },
        }
    }

    #[inline]
    pub fn outer_cfg(self) -> OuterPlonk64KConfig {
        match self {
            IvcMode::Dev8 => OuterPlonk64KConfig::DEV_POW8,
            IvcMode::Prod128 => OuterPlonk64KConfig::PROD_128,
        }
    }
}

/// Static universal precomputations for a given `IvcMode` (100% independent of guest ELF & `K`!).
pub struct IvcTreePrecomp {
    pub mode: IvcMode,
    pub leaf2_precomp: IvcPlonkPrecomp,
    pub node2_precomp: IvcPlonkPrecomp,
    pub root64_precomp: OuterPlonk64KPrecomp,
}

impl IvcTreePrecomp {
    #[inline] pub fn rt_pre_leaf2(&self) -> Digest5 { self.leaf2_precomp.rt_pre }
    #[inline] pub fn rt_pre_node2(&self) -> Digest5 { self.node2_precomp.rt_pre }
    #[inline] pub fn rt_pre_root64(&self) -> [u8; 32] { self.root64_precomp.rt_pre }
}

/// Build a minimal valid 3-instruction RV32IM `ElfImage` (`HALT(0)` at `0x0001_0000`)
/// used ONLY to materialize static universal `p_rows` (`rt_pre_leaf2`, `rt_pre_node2`, `rt_pre_root64`).
fn dummy_halt_elf() -> ElfImage {
    let enc_i = |imm: i32, rs1: u32, funct3: u32, rd: u32, opcode: u32| -> u32 {
        (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
    };
    let code = vec![
        enc_i(0, 0, 0, 10, 0x13),                   // addi x10, x0, 0 (exit_code = 0)
        enc_i(SYSCALL_HALT as i32, 0, 0, 17, 0x13), // addi x17, x0, SYSCALL_HALT
        0x0000_0073u32,                             // ecall
    ];
    let mut code_words = BTreeMap::new();
    let mut init_words = BTreeMap::new();
    for (i, &w) in code.iter().enumerate() {
        let addr = CHUNK_PC_INIT + 4 * (i as u32);
        code_words.insert(addr, w);
        init_words.insert(addr, w);
    }
    ElfImage {
        pc_init: CHUNK_PC_INIT,
        segments: Vec::new(),
        init_words,
        code_words,
        prog_hash: [0u8; 32],
    }
}

static PRECOMP_DEV8: OnceLock<Mutex<Option<IvcTreePrecomp>>> = OnceLock::new();
static PRECOMP_PROD: OnceLock<Mutex<Option<IvcTreePrecomp>>> = OnceLock::new();

/// Initialize (or reuse) universal static `IvcTreePrecomp` for `mode`.
/// `rt_pre_leaf2`, `rt_pre_node2`, and `rt_pre_root64` depend ONLY on `mode`
/// (100% universal across every guest ELF and every `K ∈ {2, 4, 8, 16, 32, 64}`!).
pub fn ensure_ivc_precomp(mode: IvcMode) -> Result<(Digest5, Digest5, [u8; 32]), String> {
    let lock = match mode {
        IvcMode::Dev8 => PRECOMP_DEV8.get_or_init(|| Mutex::new(None)),
        IvcMode::Prod128 => PRECOMP_PROD.get_or_init(|| Mutex::new(None)),
    };
    let mut guard = lock.lock().unwrap();
    if let Some(ref pc) = *guard {
        return Ok((pc.rt_pre_leaf2(), pc.rt_pre_node2(), pc.rt_pre_root64()));
    }

    let t0 = Instant::now();
    let inner_cfg = mode.inner_cfg();
    let p128_cfg = mode.p128k_cfg();
    let elf = dummy_halt_elf();
    let ctx_u64 = [0u64; 4];
    let ctx_f = [F::ZERO; 4];

    let exec = emulate_elf_chunked(&elf, &[], &[], &ctx_u64, 16_384, 4)?;
    assert_eq!(exec.chunks.len(), 4);

    let mut c_proofs = Vec::with_capacity(4);
    let mut c_stmts = Vec::with_capacity(4);
    for (ci, ch) in exec.chunks.iter().enumerate() {
        let stmt = PublicStatement::from_elf_chunk(&elf, ch, &[], ctx_f)?;
        let tr = build_rv32im_chunk_trace(ch, &stmt);
        let prf = prove_inner_rv32(&tr, &stmt, 0x5052_4500 + ci as u64, &inner_cfg, ProofDefect::None);
        if ci == 0 {
            verify_inner_rv32(&prf, &stmt, &inner_cfg)?;
        }
        c_proofs.push(prf);
        c_stmts.push(stmt);
    }

    // 1. Static `IVC_LEAF2` precomp
    let (tr_l0, st_l0) = build_ivc_leaf2_trace(&c_proofs[0], &c_stmts[0], &c_proofs[1], &c_stmts[1], &inner_cfg)?;
    let leaf2_precomp = IvcPlonkPrecomp::build(IvcPlonkProfile::P128K, &tr_l0.p_rows);
    let rt_pre_leaf2 = leaf2_precomp.rt_pre;
    let (prf_l0, _) = prove_ivc_plonk(&tr_l0, &leaf2_precomp, p128_cfg)?;
    drop(tr_l0);

    let (tr_l1, st_l1) = build_ivc_leaf2_trace(&c_proofs[2], &c_stmts[2], &c_proofs[3], &c_stmts[3], &inner_cfg)?;
    let (prf_l1, _) = prove_ivc_plonk(&tr_l1, &leaf2_precomp, p128_cfg)?;
    drop(tr_l1);
    drop(c_proofs);

    // 2. Static `IVC_NODE2` precomp (`p_rows` depend only on `(rt_pre_leaf2, p128_cfg)`, not `v_self_hash`)
    let (tr_n_tmp, _) = build_ivc_node2_trace(
        rt_pre_leaf2,
        [F::ZERO; 5],
        &prf_l0,
        &st_l0,
        true,
        &prf_l1,
        &st_l1,
        true,
        p128_cfg,
    )?;
    let node2_precomp = IvcPlonkPrecomp::build(IvcPlonkProfile::P128K, &tr_n_tmp.p_rows);
    let rt_pre_node2 = node2_precomp.rt_pre;
    drop(tr_n_tmp);

    let (tr_n0, st_n0) = build_ivc_node2_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &prf_l0,
        &st_l0,
        true,
        &prf_l1,
        &st_l1,
        true,
        p128_cfg,
    )?;
    let (prf_n0, _) = prove_ivc_plonk(&tr_n0, &node2_precomp, p128_cfg)?;
    drop(tr_n0);
    drop(prf_l0);
    drop(prf_l1);

    // 3. Static `IVC_ROOT_64K` (`L1_PLONK_64K`) precomp
    let (tr_r64, _pub16) = build_ivc_root_64k_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &prf_n0,
        &st_n0,
        false,
        p128_cfg,
    )?;
    let root64_precomp = precompute_outer_plonk_64k_rt_pre(&tr_r64);
    let rt_pre_root64 = root64_precomp.rt_pre;
    drop(tr_r64);
    drop(prf_n0);

    eprintln!(
        "[IVC Precomp {:?}] ready in {:.2}s | rt_pre_root64={}",
        mode,
        t0.elapsed().as_secs_f64(),
        crate::sha256::hex_encode(&rt_pre_root64),
    );
    *guard = Some(IvcTreePrecomp {
        mode,
        leaf2_precomp,
        node2_precomp,
        root64_precomp,
    });
    Ok((rt_pre_leaf2, rt_pre_node2, rt_pre_root64))
}

#[derive(Clone, Debug)]
pub struct IvcTreeStats {
    pub k_chunks: usize,
    pub active_chunks: usize,
    pub total_cycles: usize,
    pub total_p2_calls: usize,
    pub tree_levels: usize,
    pub root64_used_rows: usize,
    pub rt_pre_leaf2: Digest5,
    pub rt_pre_node2: Digest5,
    pub rt_pre_root64: [u8; 32],
    pub elf_boot_hash: Digest5,
    pub ms_exec: f64,
    pub ms_chunks: f64,
    pub ms_leaf2: f64,
    pub ms_node2: f64,
    pub ms_root64_build: f64,
    pub ms_outer_64k: f64,
    pub ms_total: f64,
    pub outer_stats: OuterPlonk64KStats,
}

pub struct IvcTreeOutput {
    pub proof: OuterPlonk64KProof,
    pub pub_stmt: PubStmtBytes,
    pub pub_stmt_bytes: [u8; 128],
    pub rt_pre: [u8; 32],
    pub stats: IvcTreeStats,
}

/// Choose the smallest power of two `K ∈ {2, 4, 8, 16, 32, 64}` `>= min_chunks`.
pub fn next_ivc_chunk_count(min_chunks: usize) -> Result<usize, String> {
    let mut k = 2usize;
    while k < min_chunks {
        k <<= 1;
    }
    if k > 64 {
        return Err(format!("IVC requires {} chunks > max K = 64", min_chunks));
    }
    Ok(k)
}

/// End-to-end Multi-Chunk Binary-Tree IVC Prover (`K ∈ {2, 4, 8, 16, 32, 64}`):
/// `L0B_CHUNK_P2 -> IVC_PLONK_128K [LEAF2 + NODE2*] -> L1_PLONK_64K [IVC_ROOT_64K]`.
///
/// Drops every intermediate chunk / tree-level proof and trace promptly so peak RSS stays `<= 6.5 GiB`.
pub fn prove_ivc_tree(
    elf: &ElfImage,
    pub_inputs: &[u32],
    priv_inputs: &[u32],
    ctx_u64: [u64; 4],
    forced_k: Option<usize>,
    mode: IvcMode,
) -> Result<IvcTreeOutput, String> {
    let t_total = Instant::now();
    if pub_inputs.len() > MAX_PUB_IN {
        return Err(format!("pub_inputs len {} > MAX_PUB_IN {}", pub_inputs.len(), MAX_PUB_IN));
    }
    let inner_cfg = mode.inner_cfg();
    let p128_cfg = mode.p128k_cfg();
    let outer_cfg = mode.outer_cfg();
    let ctx_f = ctx_u64.map(F);

    // 0. Ensure universal static precomputations (`rt_pre_leaf2`, `rt_pre_node2`, `rt_pre_root64`)
    let _ = ensure_ivc_precomp(mode)?;

    // 1. Execute ELF into chunks (auto-choosing K ∈ {2, 4, 8, 16, 32, 64} unless `forced_k` is given)
    let t_exec = Instant::now();
    let max_cycles = 64 * 4095;
    let exec_probe = emulate_elf_chunked(elf, pub_inputs, priv_inputs, &ctx_u64, max_cycles, 0)?;
    let active_chunks = exec_probe.chunks.len();
    let k_chunks = if let Some(fk) = forced_k {
        if !fk.is_power_of_two() || fk < 2 || fk > 64 {
            return Err(format!("forced_k must be power-of-2 in 2..=64, got {}", fk));
        }
        if fk < active_chunks {
            return Err(format!("forced_k={} < active_chunks={}", fk, active_chunks));
        }
        fk
    } else {
        next_ivc_chunk_count(active_chunks)?
    };
    let exec = if exec_probe.chunks.len() == k_chunks {
        exec_probe
    } else {
        emulate_elf_chunked(elf, pub_inputs, priv_inputs, &ctx_u64, max_cycles, k_chunks)?
    };
    assert_eq!(exec.chunks.len(), k_chunks);
    let total_cycles: usize = exec.chunks.iter().map(|c| c.steps.len()).sum();
    let total_p2_calls: usize = exec.chunks.iter().map(|c| c.p2_calls.len()).sum();
    let ms_exec = t_exec.elapsed().as_secs_f64() * 1000.0;

    // 2. Pairwise Tier 0 (`L0B_CHUNK_P2`) + Tier 1a (`IVC_LEAF2`) — streaming per pair so only 2 chunk traces live at once!
    let lock = match mode {
        IvcMode::Dev8 => PRECOMP_DEV8.get().unwrap(),
        IvcMode::Prod128 => PRECOMP_PROD.get().unwrap(),
    };
    let guard = lock.lock().unwrap();
    let pc = guard.as_ref().unwrap();
    let rt_pre_leaf2 = pc.rt_pre_leaf2();
    let rt_pre_node2 = pc.rt_pre_node2();
    let rt_pre_root64 = pc.rt_pre_root64();

    let n_leaf2 = k_chunks / 2;
    let mut cur_level: Vec<(IvcPlonkProof, NodeStatement, bool)> = Vec::with_capacity(n_leaf2);
    let mut ms_chunks = 0.0f64;
    let mut ms_leaf2 = 0.0f64;
    let mut elf_boot_hash = [F::ZERO; 5];

    for pair_idx in 0..n_leaf2 {
        let i_l = 2 * pair_idx;
        let i_r = i_l + 1;

        let tc = Instant::now();
        let ch_l = &exec.chunks[i_l];
        let st_l = PublicStatement::from_elf_chunk(elf, ch_l, pub_inputs, ctx_f)?;
        if pair_idx == 0 {
            elf_boot_hash = st_l.prog_hash_gl16;
        }
        let tr_l = build_rv32im_chunk_trace(ch_l, &st_l);
        let prf_l = prove_inner_rv32(&tr_l, &st_l, 0x4956_4300 + i_l as u64, &inner_cfg, ProofDefect::None);
        drop(tr_l);

        let ch_r = &exec.chunks[i_r];
        let st_r = PublicStatement::from_elf_chunk(elf, ch_r, pub_inputs, ctx_f)?;
        let tr_r = build_rv32im_chunk_trace(ch_r, &st_r);
        let prf_r = prove_inner_rv32(&tr_r, &st_r, 0x4956_4300 + i_r as u64, &inner_cfg, ProofDefect::None);
        drop(tr_r);
        ms_chunks += tc.elapsed().as_secs_f64() * 1000.0;

        let tl = Instant::now();
        let (tr_leaf2, st_leaf2) = build_ivc_leaf2_trace(&prf_l, &st_l, &prf_r, &st_r, &inner_cfg)?;
        drop(prf_l);
        drop(prf_r);
        let (prf_leaf2, _) = prove_ivc_plonk(&tr_leaf2, &pc.leaf2_precomp, p128_cfg)?;
        drop(tr_leaf2);
        ms_leaf2 += tl.elapsed().as_secs_f64() * 1000.0;

        eprintln!(
            "[IVC {:?}] LEAF2 {}/{} done (chunks {}..={})",
            mode,
            pair_idx + 1,
            n_leaf2,
            i_l,
            i_r
        );
        cur_level.push((prf_leaf2, st_leaf2, true));
    }

    let mut pub_in_arr = [0u32; MAX_PUB_IN];
    pub_in_arr[..pub_inputs.len()].copy_from_slice(pub_inputs);
    let mut pub_out_arr = [(0u32, 0u32); MAX_PUB_OUT];
    for (k, (&out_idx, &out_val)) in exec.pub_outputs.iter().enumerate() {
        if k >= MAX_PUB_OUT {
            return Err(format!("pub_outputs len {} > MAX_PUB_OUT {}", exec.pub_outputs.len(), MAX_PUB_OUT));
        }
        pub_out_arr[k] = (out_idx, out_val);
    }
    let pub_stmt = PubStmtBytes {
        prog_hash_gl16: elf_boot_hash,
        pc_init: CHUNK_PC_INIT,
        exit_code: exec.exit_code,
        n_pub_in: pub_inputs.len() as u8,
        n_pub_out: exec.pub_outputs.len() as u8,
        pub_in: pub_in_arr,
        pub_out: pub_out_arr,
        ctx: ctx_f,
    };

    // 3. Tier 1b (`IVC_NODE2`): fold binary tree bottom-up until 1 root `P128K` proof remains!
    let t_node2 = Instant::now();
    let mut tree_levels = 1usize; // LEAF2 = level 1
    while cur_level.len() > 1 {
        let n_parents = cur_level.len() / 2;
        let mut next_level = Vec::with_capacity(n_parents);
        let mut iter = cur_level.into_iter();
        for p_idx in 0..n_parents {
            let (prf_l, st_l, is_leaf_l) = iter.next().unwrap();
            let (prf_r, st_r, is_leaf_r) = iter.next().unwrap();
            let (tr_node, st_node) = build_ivc_node2_trace(
                rt_pre_leaf2,
                rt_pre_node2,
                &prf_l,
                &st_l,
                is_leaf_l,
                &prf_r,
                &st_r,
                is_leaf_r,
                p128_cfg,
            )?;
            drop(prf_l);
            drop(prf_r);
            let (prf_node, _) = prove_ivc_plonk(&tr_node, &pc.node2_precomp, p128_cfg)?;
            drop(tr_node);
            eprintln!(
                "[IVC {:?}] NODE2 lvl={} {}/{} done",
                mode,
                tree_levels + 1,
                p_idx + 1,
                n_parents
            );
            next_level.push((prf_node, st_node, false));
        }
        cur_level = next_level;
        tree_levels += 1;
    }
    let ms_node2 = t_node2.elapsed().as_secs_f64() * 1000.0;

    // 4. Tier 2 (`IVC_ROOT_64K` -> On-Chain `L1_PLONK_64K` SHA-256 Outer WHIR!)
    let (root_prf, root_stmt, root_is_leaf2) = cur_level.pop().unwrap();
    let exp_rt_pre = if root_is_leaf2 { rt_pre_leaf2 } else { rt_pre_node2 };
    verify_ivc_plonk(&root_prf, &exp_rt_pre, &root_stmt.to_node_pub_words(), p128_cfg)?;
    root_stmt.verify_matches_pub_stmt_bytes(&pub_stmt)?;

    let t_r64 = Instant::now();
    let (root64_tr, pub_stmt_16) = build_ivc_root_64k_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &root_prf,
        &root_stmt,
        root_is_leaf2,
        p128_cfg,
    )?;
    drop(root_prf);
    let root64_used_rows = root64_tr.used_rows;
    let ms_root64_build = t_r64.elapsed().as_secs_f64() * 1000.0;

    verify_l1_plonk_trace_direct(&root64_tr)?;

    let pub_stmt_bytes = pub_stmt_16_to_bytes(&pub_stmt_16);
    let root64_precomp = pc.root64_precomp.clone();
    drop(guard);

    let t_out = Instant::now();
    let (proof, outer_stats) =
        prove_outer_plonk_64k_with_precomp(&root64_tr, outer_cfg, Some(&root64_precomp))?;
    drop(root64_tr);
    let ms_outer_64k = t_out.elapsed().as_secs_f64() * 1000.0;

    verify_outer_plonk_64k(&proof, &rt_pre_root64, &pub_stmt_bytes, &outer_cfg)?;

    let ms_total = t_total.elapsed().as_secs_f64() * 1000.0;
    Ok(IvcTreeOutput {
        proof,
        pub_stmt,
        pub_stmt_bytes,
        rt_pre: rt_pre_root64,
        stats: IvcTreeStats {
            k_chunks,
            active_chunks,
            total_cycles,
            total_p2_calls,
            tree_levels,
            root64_used_rows,
            rt_pre_leaf2,
            rt_pre_node2,
            rt_pre_root64,
            elf_boot_hash,
            ms_exec,
            ms_chunks,
            ms_leaf2,
            ms_node2,
            ms_root64_build,
            ms_outer_64k,
            ms_total,
            outer_stats,
        },
    })
}
