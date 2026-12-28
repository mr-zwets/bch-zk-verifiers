#![allow(dead_code)]
//! On-Chain **`L1_PLONK`** (`32K` / `64K`, `32w + 8p`) 2-Tree Batched `SHA256-WHIR` + `4-ary GKR-LogUp`
//! Prover, Independent Verifier, and Parity Exporter.
//!
//! Parameterized cleanly via [`OuterPlonkParams`] (`PLONK32_PARAMS` for 1-tx `L1_PLONK_32K`,
//! `PLONK64_PARAMS` for 2-tx IVC `L1_PLONK_64K`).
//!
//! ## Locked Parameters (`whir_bits.py` `multifold_conservative = True`, STRICT `pow <= 28`, `caps = [0, 0, 0]`)
//! - **32K (`PLONK32_PARAMS`):** `LOG_ROWS = 15`, `M_w = 20`, `M_pre = 18`, `K = [5, 4, 4]`, `ds = [2, 1]`,
//!   `H = [25, 24, 23]`, `Q = [21, 16, 13]`, `M_FINAL = 7` (`128 EFs = 3,072 B`).
//! - **64K (`PLONK64_PARAMS`):** `LOG_ROWS = 16`, `M_w = 21`, `M_pre = 19`, `K = [5, 4, 4]`, `ds = [2, 2]`,
//!   `H = [26, 25, 23]`, `Q = [21, 16, 14]`, `M_FINAL = 8` (`256 EFs = 6,144 B`).
//! - Prod PoW: `fp = [28, 28, 28]`, `qp = [28, 28, 28]`.
//! - Streaming coset FFT + early `drop(tree_w)` / `drop(tree_pre)` / `drop(tree1)` keeps peak RSS low.

use std::time::Instant;

use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::{build_eq_table, eval_eq};
use crate::inner_rv32im::{eval_mono_mle, eval_poly_at_base, eval_poly_ef, pow_vec_base, pow_vec_ef};
use crate::l1_plonk::{
    build_l1p_gkr_leaves, eval_l1p_air, eval_l1p_combined, eval_l1p_leaf, eval_row_lo9,
    pub_stmt_16_to_bytes, L1PlonkTrace, L1P_DEG_ZC, L1P_LOG_COLS_P, L1P_LOG_COLS_W, L1P_LOG_NEXT_W,
    L1P_LOG_ROWS, L1P_M_PRE, L1P_M_W, L1P_N_COLS_P, L1P_N_COLS_W, L1P_N_NEXT_W,
};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::outer_gkr4::{
    bridge_gkr4_to_reccpu_chals, outer_gkr4_geom, peek_outer_gkr4_chals, prove_outer_gkr4,
    verify_outer_gkr4, OUTER_PUB_STMT_BYTES,
};
use crate::fft::interpolate_deg9;
use crate::rv32im_air::{build_shift_t_table, eval_shift_t, shift_row};
use crate::sha256::{hex_encode, Transcript};

pub const L1P64_LOG_ROWS: usize = 16;
pub const L1P64_N_ROWS: usize = 1usize << L1P64_LOG_ROWS; // 65,536

pub const PLONK_LB0: usize = 10;
pub const PLONK_LOG_N_W: usize = L1P_M_W + PLONK_LB0; // 30
pub const PLONK_LOG_N_PRE: usize = L1P_M_PRE + PLONK_LB0; // 28

pub const PLONK_K_W: usize = 5;
pub const PLONK_K_PRE: usize = 3;
pub const PLONK_K1: usize = 4;
pub const PLONK_K2: usize = 4;
pub const PLONK_DS0: usize = 2;
pub const PLONK_DS1: usize = 1;

pub const PLONK_M1: usize = L1P_M_W - PLONK_K_W; // 15
pub const PLONK_M2: usize = PLONK_M1 - PLONK_K1; // 11
pub const PLONK_M_FINAL: usize = PLONK_M2 - PLONK_K2; // 7
pub const PLONK_FINAL_LEN: usize = 1usize << PLONK_M_FINAL; // 128 EFs = 3,072 B

pub const PLONK_LOG_N1: usize = PLONK_LOG_N_W - PLONK_DS0; // 28
pub const PLONK_LOG_N2: usize = PLONK_LOG_N1 - PLONK_DS1; // 27
pub const PLONK_TREE0_H: usize = PLONK_LOG_N_W - PLONK_K_W; // 25 (== PLONK_LOG_N_PRE - PLONK_K_PRE!)
pub const PLONK_TREE1_H: usize = PLONK_LOG_N1 - PLONK_K1; // 24
pub const PLONK_TREE2_H: usize = PLONK_LOG_N2 - PLONK_K2; // 23

pub const PLONK_LEAF_W_ELEMS: usize = 1usize << PLONK_K_W; // 32 base F (256 B)
pub const PLONK_LEAF_PRE_ELEMS: usize = 1usize << PLONK_K_PRE; // 8 base F (64 B)
pub const PLONK_LEAF1_ELEMS: usize = 1usize << PLONK_K1; // 16 EF (384 B)
pub const PLONK_LEAF2_ELEMS: usize = 1usize << PLONK_K2; // 16 EF (384 B)

pub const PLONK_Q0: usize = 21;
pub const PLONK_Q1: usize = 16;
pub const PLONK_Q2: usize = 13;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct OuterPlonkParams {
    pub tag: [u8; 10],
    pub log_rows: usize,
    pub lb0: usize,
    pub k_w: usize,
    pub k_pre: usize,
    pub k1: usize,
    pub k2: usize,
    pub ds0: usize,
    pub ds1: usize,
    pub q0: usize,
    pub q1: usize,
    pub q2: usize,
    /// When `true` (64K / H0=26), drop `tree_pre` before allocating `tree_w` so two 4 GiB trees
    /// are never resident in RAM simultaneously.
    pub drop_tree_pre_before_w: bool,
}

impl OuterPlonkParams {
    #[inline] pub const fn n_rows(&self) -> usize { 1usize << self.log_rows }
    #[inline] pub const fn m_w(&self) -> usize { self.log_rows + L1P_LOG_COLS_W }
    #[inline] pub const fn m_pre(&self) -> usize { self.log_rows + L1P_LOG_COLS_P }
    #[inline] pub const fn log_n_w(&self) -> usize { self.m_w() + self.lb0 }
    #[inline] pub const fn log_n_pre(&self) -> usize { self.m_pre() + self.lb0 }
    #[inline] pub const fn m1(&self) -> usize { self.m_w() - self.k_w }
    #[inline] pub const fn m2(&self) -> usize { self.m1() - self.k1 }
    #[inline] pub const fn m_final(&self) -> usize { self.m2() - self.k2 }
    #[inline] pub const fn final_len(&self) -> usize { 1usize << self.m_final() }
    #[inline] pub const fn log_n1(&self) -> usize { self.log_n_w() - self.ds0 }
    #[inline] pub const fn log_n2(&self) -> usize { self.log_n1() - self.ds1 }
    #[inline] pub const fn tree0_h(&self) -> usize { self.log_n_w() - self.k_w }
    #[inline] pub const fn tree1_h(&self) -> usize { self.log_n1() - self.k1 }
    #[inline] pub const fn tree2_h(&self) -> usize { self.log_n2() - self.k2 }
}

pub const PLONK32_PARAMS: OuterPlonkParams = OuterPlonkParams {
    tag: *b"l1plonk32\x01",
    log_rows: L1P_LOG_ROWS,
    lb0: PLONK_LB0,
    k_w: PLONK_K_W,
    k_pre: PLONK_K_PRE,
    k1: PLONK_K1,
    k2: PLONK_K2,
    ds0: PLONK_DS0,
    ds1: PLONK_DS1,
    q0: PLONK_Q0,
    q1: PLONK_Q1,
    q2: PLONK_Q2,
    drop_tree_pre_before_w: false,
};

pub const PLONK64_PARAMS: OuterPlonkParams = OuterPlonkParams {
    tag: *b"l1plonk64\x01",
    log_rows: L1P64_LOG_ROWS,
    lb0: 10,
    k_w: PLONK_K_W,
    k_pre: PLONK_K_PRE,
    k1: PLONK_K1,
    k2: PLONK_K2,
    ds0: 2,
    ds1: 2,
    q0: 21,
    q1: 16,
    q2: 14,
    drop_tree_pre_before_w: true,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct OuterPlonkConfig {
    pub params: OuterPlonkParams,
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl OuterPlonkConfig {
    /// Production 128-bit 32K outer WHIR config (`128.44 b` outer + `130.96 b` inner = **`128.21 b` E2E conservative Johnson**, STRICT `pow <= 28`!).
    pub const PROD_128: Self = Self {
        params: PLONK32_PARAMS,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    /// Fast 32K dev/test config (`--pow dev8`).
    pub const DEV_POW8: Self = Self {
        params: PLONK32_PARAMS,
        fold_pow: [8, 8, 8],
        query_pow: [8, 8, 8],
    };

    /// Production 128-bit 64K outer WHIR config (`128.3298 b` outer -> **`128.3113 b` E2E** at `K = 64`, STRICT `pow <= 28`!).
    pub const PROD_128_64K: Self = Self {
        params: PLONK64_PARAMS,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    /// Fast 64K dev/test config (`--pow dev8`).
    pub const DEV_POW8_64K: Self = Self {
        params: PLONK64_PARAMS,
        fold_pow: [8, 8, 8],
        query_pow: [8, 8, 8],
    };

    pub fn uniform_pow(bits: u32) -> Self {
        Self::uniform_pow_with(PLONK32_PARAMS, bits)
    }

    pub fn uniform_pow_with(params: OuterPlonkParams, bits: u32) -> Self {
        Self {
            params,
            fold_pow: [bits, bits, bits],
            query_pow: [bits, bits, bits],
        }
    }

    /// Exact 32-byte domain header absorbed before `(rt_pre, rt_w)`.
    pub fn domain_header(&self) -> [u8; 32] {
        let p = &self.params;
        let mut h = [0u8; 32];
        h[0..10].copy_from_slice(&p.tag);
        h[10] = p.m_w() as u8;
        h[11] = p.m_pre() as u8;
        h[12] = p.lb0 as u8;
        h[13] = p.k_w as u8;
        h[14] = p.k_pre as u8;
        h[15] = p.k1 as u8;
        h[16] = p.k2 as u8;
        h[17] = p.ds0 as u8;
        h[18] = p.ds1 as u8;
        h[19] = p.q0 as u8;
        h[20] = p.q1 as u8;
        h[21] = p.q2 as u8;
        h[22] = p.m_final() as u8;
        h[23] = L1P_DEG_ZC as u8;
        h[24] = self.fold_pow[0] as u8;
        h[25] = self.fold_pow[1] as u8;
        h[26] = self.fold_pow[2] as u8;
        h[27] = self.query_pow[0] as u8;
        h[28] = self.query_pow[1] as u8;
        h[29] = self.query_pow[2] as u8;
        h[30] = p.log_rows as u8;
        h[31] = L1P_N_NEXT_W as u8;
        h
    }
}

fn outer_plonk_threads() -> usize {
    std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(8))
        .clamp(1, 12)
}

// ========================================================================= Column-LSB Helpers & Analytic w0

/// Column-LSB encoding of `w_rows` (`2^{log_rows} × 32`) into `2^{m_w}` base `F`: `f_w[(row << 5) | col]`.
pub fn trace_to_fw_evals(trace: &L1PlonkTrace) -> Vec<F> {
    let n_rows = trace.w_rows.len();
    let mut out = vec![F::ZERO; n_rows << L1P_LOG_COLS_W];
    for r in 0..n_rows {
        let base = r << L1P_LOG_COLS_W;
        out[base..base + L1P_N_COLS_W].copy_from_slice(&trace.w_rows[r]);
    }
    out
}

/// Column-LSB encoding of `p_rows` (`2^{log_rows} × 8`) into `2^{m_pre}` base `F`: `f_pre[(row << 3) | col]`.
pub fn trace_to_fpre_evals(trace: &L1PlonkTrace) -> Vec<F> {
    let n_rows = trace.p_rows.len();
    let mut out = vec![F::ZERO; n_rows << L1P_LOG_COLS_P];
    for r in 0..n_rows {
        let base = r << L1P_LOG_COLS_P;
        out[base..base + L1P_N_COLS_P].copy_from_slice(&trace.p_rows[r]);
    }
    out
}

/// Analytic initial WHIR weight `w0(z)` for Column-LSB `L1_PLONK` (`M_w = log_rows + 5`, `z_col = z[0..5]`, `z_row = z[5..M_w]`):
/// `w0(z) = eq(r_zc, z_row) * prod_{b=0..5} (1 - z_b + gamma_col^{2^b} * z_b)`
///        `+ eta * eq(r_sh, z_row) * (1 - z_4) * prod_{b=0..4} (1 - z_b + beta_sh^{2^b} * z_b)`.
pub fn eval_w0_plonk(
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let log_rows = r_zc.len();
    debug_assert_eq!(r_sh.len(), log_rows);
    debug_assert_eq!(z.len(), log_rows + L1P_LOG_COLS_W);
    let z_row = &z[L1P_LOG_COLS_W..];

    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..L1P_LOG_COLS_W {
        let zb = z[b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        if b + 1 < L1P_LOG_COLS_W {
            gp = gp.square();
        }
    }

    let mut col_w_beta = EF::ONE.sub(z[L1P_LOG_COLS_W - 1]); // (1 - z[4]) gates col < 16!
    let mut bp = beta_sh;
    for b in 0..L1P_LOG_NEXT_W {
        let zb = z[b];
        col_w_beta = col_w_beta.mul(EF::ONE.sub(zb).add(bp.mul(zb)));
        if b + 1 < L1P_LOG_NEXT_W {
            bp = bp.square();
        }
    }

    eval_eq(r_zc, z_row)
        .mul(col_w_gamma)
        .add(eta.mul(eval_eq(r_sh, z_row).mul(col_w_beta)))
}

fn fold_leaf_base(leaf: &[F], leaf_idx: usize, log_n: usize, alphas: &[EF]) -> EF {
    let k = alphas.len();
    assert_eq!(leaf.len(), 1usize << k);
    let w_n_inv = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = w_n_inv.pow(leaf_idx as u64);
    let w_k_inv = F::two_adic_generator(k).inv();
    let half_a0 = alphas[0].scale(F(INV_2).mul(y_base_inv));
    let mut cur = vec![EF::ZERO; 1usize << (k - 1)];
    for m in 0..(1usize << (k - 1)) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w_k_inv.pow(bitrev(m, k - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();
    for s in 1..k {
        let pairs = 1usize << (k - 1 - s);
        let w_inv = F::two_adic_generator(k - s).inv();
        let half_as = alphas[s].scale(F(INV_2).mul(y_base_inv));
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

fn fold_leaf_ef(leaf: &[EF], leaf_idx: usize, log_n: usize, alphas: &[EF]) -> EF {
    let k = alphas.len();
    assert_eq!(leaf.len(), 1usize << k);
    let w_inv_n = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = w_inv_n.pow(leaf_idx as u64);
    let mut cur = leaf.to_vec();
    for s in 0..k {
        let pairs = 1usize << (k - 1 - s);
        let w_inv = F::two_adic_generator(k - s).inv();
        let half_as = alphas[s].scale(F(INV_2).mul(y_base_inv));
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

// ========================================================================= Streaming SHA-256 Merkle Builders

fn build_tree_base_streaming(f_mono: &[F], m: usize, log_n: usize, k_fold: usize) -> MerkleTree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - k_fold);
    let leaf_elems = 1usize << k_fold;
    let tree_h = log_n - k_fold;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_fold)).collect();

    let n_threads = outer_plonk_threads();

    let mut leaf_hashes = vec![[0u8; 32]; 1usize << tree_h];
    let cosets_per_batch = (n_threads * 2).min(n_cosets);
    let mut batch_start = 0usize;
    while batch_start < n_cosets {
        let batch_end = (batch_start + cosets_per_batch).min(n_cosets);
        let count = batch_end - batch_start;
        let per_t = (count + n_threads - 1) / n_threads;
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let st = batch_start + t * per_t;
                let en = (st + per_t).min(batch_end);
                if st >= en {
                    continue;
                }
                let tw_ref = &tw;
                let br_ref = &bitrevs;
                hs.push(s.spawn(move || {
                    let mut buf = vec![F::ZERO; coset_len];
                    let mut leaf_bytes = vec![0u8; leaf_elems * 8];
                    let mut local = Vec::with_capacity(en - st);
                    let mut shift = w_n.pow(st as u64);
                    for c in st..en {
                        eval_coset_base(f_mono, m, shift, tw_ref, &mut buf);
                        let mut hashes_c = vec![[0u8; 32]; q_per_coset];
                        for q in 0..q_per_coset {
                            for pos in 0..leaf_elems {
                                let v = buf[q + (br_ref[pos] << (m - k_fold))];
                                leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                            }
                            hashes_c[q] = hash_leaf(&leaf_bytes);
                        }
                        local.push((c, hashes_c));
                        shift = shift.mul(w_n);
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for batch in results {
            for (c, hashes_c) in batch {
                for q in 0..q_per_coset {
                    leaf_hashes[(q << ell) | c] = hashes_c[q];
                }
            }
        }
        batch_start = batch_end;
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree_base_leaf(
    f_mono: &[F],
    m: usize,
    log_n: usize,
    k_fold: usize,
    leaf_idx: usize,
    tw: &[F],
) -> Vec<F> {
    let ell = log_n - m;
    let c = leaf_idx & ((1 << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n = F::two_adic_generator(log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![F::ZERO; 1 << m];
    eval_coset_base(f_mono, m, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_fold;
    let mut vals = vec![F::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    vals
}

fn build_tree_ef_streaming(f_mono: &[EF], m: usize, log_n: usize, k_fold: usize) -> MerkleTree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - k_fold);
    let leaf_elems = 1usize << k_fold;
    let tree_h = log_n - k_fold;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_fold)).collect();

    let n_threads = outer_plonk_threads();

    let mut leaf_hashes = vec![[0u8; 32]; 1usize << tree_h];
    let cosets_per_batch = (n_threads * 4).min(n_cosets);
    let mut batch_start = 0usize;
    while batch_start < n_cosets {
        let batch_end = (batch_start + cosets_per_batch).min(n_cosets);
        let count = batch_end - batch_start;
        let per_t = (count + n_threads - 1) / n_threads;
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let st = batch_start + t * per_t;
                let en = (st + per_t).min(batch_end);
                if st >= en {
                    continue;
                }
                let tw_ref = &tw;
                let br_ref = &bitrevs;
                hs.push(s.spawn(move || {
                    let mut buf = vec![EF::ZERO; coset_len];
                    let mut leaf_bytes = vec![0u8; leaf_elems * 24];
                    let mut local = Vec::with_capacity(en - st);
                    let mut shift = w_n.pow(st as u64);
                    for c in st..en {
                        eval_coset_ef(f_mono, m, shift, tw_ref, &mut buf);
                        let mut hashes_c = vec![[0u8; 32]; q_per_coset];
                        for q in 0..q_per_coset {
                            for pos in 0..leaf_elems {
                                let v = buf[q + (br_ref[pos] << (m - k_fold))];
                                leaf_bytes[24 * pos..24 * pos + 24]
                                    .copy_from_slice(&v.to_le_bytes());
                            }
                            hashes_c[q] = hash_leaf(&leaf_bytes);
                        }
                        local.push((c, hashes_c));
                        shift = shift.mul(w_n);
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for batch in results {
            for (c, hashes_c) in batch {
                for q in 0..q_per_coset {
                    leaf_hashes[(q << ell) | c] = hashes_c[q];
                }
            }
        }
        batch_start = batch_end;
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree_ef_leaf(
    f_mono: &[EF],
    m: usize,
    log_n: usize,
    k_fold: usize,
    leaf_idx: usize,
    tw: &[F],
) -> Vec<EF> {
    let ell = log_n - m;
    let c = leaf_idx & ((1 << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n = F::two_adic_generator(log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << m];
    eval_coset_ef(f_mono, m, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_fold;
    let mut vals = vec![EF::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    vals
}

fn fold_deg2_step(
    f_evals: &mut Vec<EF>,
    w_evals: &mut Vec<EF>,
    tr: &mut Transcript,
    pow_bits: u32,
) -> ([EF; 2], u64, EF) {
    let half = f_evals.len() / 2;
    assert_eq!(w_evals.len(), half * 2);

    let (c0, c2) = if half >= 4096 {
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .min(16);
        let chunk = (half + n_threads - 1) / n_threads;
        let partials: Vec<(EF, EF)> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let start = t * chunk;
                let end = (start + chunk).min(half);
                if start >= end {
                    continue;
                }
                let f_ref = f_evals.as_slice();
                let w_ref = w_evals.as_slice();
                hs.push(s.spawn(move || {
                    let mut lc0 = EF::ZERO;
                    let mut lc2 = EF::ZERO;
                    for i in start..end {
                        let f0 = f_ref[2 * i];
                        let f1 = f_ref[2 * i + 1];
                        let w0 = w_ref[2 * i];
                        let w1 = w_ref[2 * i + 1];
                        lc0 = lc0.add(f0.mul(w0));
                        lc2 = lc2.add(f1.sub(f0).mul(w1.sub(w0)));
                    }
                    (lc0, lc2)
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut s0 = EF::ZERO;
        let mut s2 = EF::ZERO;
        for (a, b) in partials {
            s0 = s0.add(a);
            s2 = s2.add(b);
        }
        (s0, s2)
    } else {
        let mut lc0 = EF::ZERO;
        let mut lc2 = EF::ZERO;
        for i in 0..half {
            let f0 = f_evals[2 * i];
            let f1 = f_evals[2 * i + 1];
            let w0 = w_evals[2 * i];
            let w1 = w_evals[2 * i + 1];
            lc0 = lc0.add(f0.mul(w0));
            lc2 = lc2.add(f1.sub(f0).mul(w1.sub(w0)));
        }
        (lc0, lc2)
    };

    tr.observe_efs(&[c0, c2]);
    let nonce = tr.grind_pow(pow_bits);
    let alpha = tr.squeeze_ef();

    let mut nf = vec![EF::ZERO; half];
    let mut nw = vec![EF::ZERO; half];
    if half >= 8192 {
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .min(16);
        let chunk = (half + n_threads - 1) / n_threads;
        std::thread::scope(|s| {
            for (t, (fc, wc)) in nf.chunks_mut(chunk).zip(nw.chunks_mut(chunk)).enumerate() {
                let start = t * chunk;
                let f_ref = f_evals.as_slice();
                let w_ref = w_evals.as_slice();
                s.spawn(move || {
                    for k in 0..fc.len() {
                        let i = start + k;
                        let f0 = f_ref[2 * i];
                        let f1 = f_ref[2 * i + 1];
                        let w0 = w_ref[2 * i];
                        let w1 = w_ref[2 * i + 1];
                        fc[k] = f0.add(alpha.mul(f1.sub(f0)));
                        wc[k] = w0.add(alpha.mul(w1.sub(w0)));
                    }
                });
            }
        });
    } else {
        for i in 0..half {
            let f0 = f_evals[2 * i];
            let f1 = f_evals[2 * i + 1];
            let w0 = w_evals[2 * i];
            let w1 = w_evals[2 * i + 1];
            nf[i] = f0.add(alpha.mul(f1.sub(f0)));
            nw[i] = w0.add(alpha.mul(w1.sub(w0)));
        }
    }
    *f_evals = nf;
    *w_evals = nw;

    ([c0, c2], nonce, alpha)
}

// ========================================================================= Proof Struct, Codec, Stats & Parity

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterPlonkProof {
    pub rt_w: [u8; 32],
    /// Exact SHA-256 `4-ary GKR-LogUp` proof (`logLeaves = log_rows`, bit-exact with `gkr4_cashvm.mjs`!).
    pub gkr4_bytes: Vec<u8>,
    /// `log_rows` rounds of `[c0, c2..=c9]` (`DEG_ZC = 9`).
    pub zc_polys: Vec<[EF; L1P_DEG_ZC]>,
    pub w_eval: [EF; L1P_N_COLS_W],
    pub p_eval: [EF; L1P_N_COLS_P],
    pub w_next_eval: [EF; L1P_N_NEXT_W],
    /// `log_rows` rounds of `[c0, c2]`.
    pub sh_polys: Vec<[EF; 2]>,
    pub sigma_shift: EF,
    pub sigma_shift_pre: EF,

    // WHIR Round 0 (`K_w = 5, K_pre = 3`, 1 fold PoW at `s == 0`)
    pub r0_sc: [[EF; 2]; PLONK_K_W],
    pub r0_pow: u64,
    pub rt1: [u8; 32],
    pub y_ood_0: EF,
    pub q0_pow: u64,

    // WHIR Round 1 (`K1 = 4`, 1 fold PoW at `s == 0`)
    pub r1_sc: [[EF; 2]; PLONK_K1],
    pub r1_pow: u64,
    pub rt2: [u8; 32],
    pub y_ood_1: EF,
    pub q1_pow: u64,

    // WHIR Round 2 (`K2 = 4`, 1 fold PoW at `s == 0`) + `a_final` (`2^{m_final}` EFs) + Final SC (`m_final` rounds)
    pub r2_sc: [[EF; 2]; PLONK_K2],
    pub r2_pow: u64,
    pub a_final: Vec<EF>,
    pub fin_sc: Vec<[EF; 2]>,
    pub q2_pow: u64,

    // Pruned SHA-256 Merkle Openings (`caps = [0, 0, 0]`, sorted unique indices, 0 B leaf salts)
    pub t0_w_leaves: Vec<[F; PLONK_LEAF_W_ELEMS]>,
    pub t0_w_sibs: Vec<[u8; 32]>,
    pub t0_p_leaves: Vec<[F; PLONK_LEAF_PRE_ELEMS]>,
    pub t0_p_sibs: Vec<[u8; 32]>,
    pub t1_leaves: Vec<[EF; PLONK_LEAF1_ELEMS]>,
    pub t1_sibs: Vec<[u8; 32]>,
    pub t2_leaves: Vec<[EF; PLONK_LEAF2_ELEMS]>,
    pub t2_sibs: Vec<[u8; 32]>,
}

#[derive(Clone, Debug)]
pub struct OuterPlonkBreakdown {
    pub total_bytes: usize,
    pub gkr4_bytes: usize,
    pub zc_and_evals_bytes: usize,
    pub shift_bytes: usize,
    pub whir_sc_and_final_bytes: usize,
    pub leaves_w_bytes: usize,
    pub sibs_w_bytes: usize,
    pub leaves_pre_bytes: usize,
    pub sibs_pre_bytes: usize,
    pub leaves_t1_bytes: usize,
    pub sibs_t1_bytes: usize,
    pub leaves_t2_bytes: usize,
    pub sibs_t2_bytes: usize,
    pub sib_counts: [usize; 4], // [w, pre, t1, t2]
}

#[derive(Clone, Debug)]
pub struct OuterPlonkStats {
    pub rt_pre: [u8; 32],
    pub ms_tree_pre: f64,
    pub ms_tree_w: f64,
    pub ms_gkr4: f64,
    pub ms_zc: f64,
    pub ms_sh: f64,
    pub ms_whir: f64,
    pub ms_total: f64,
    pub breakdown: OuterPlonkBreakdown,
}

#[derive(Clone, Debug)]
pub struct OuterPlonkVerifyTrace {
    pub st_gkr_init: [u8; 32],
    pub st_after_gkr: [u8; 32],
    pub gamma_lu: EF,
    pub beta_lu: EF,
    pub gamma_air: EF,
    pub beta_air: EF,
    pub lam_air: EF,
    pub r_leaf: Vec<EF>,
    pub gkr_final_claim: EF,
    pub alpha_air: EF,
    pub alpha_lu: EF,
    pub tau_zc: Vec<EF>,
    pub r_zc: Vec<EF>,
    pub row_lo9: EF,
    pub air_eval: EF,
    pub p_leaf_eval: EF,
    pub q_leaf_eval: EF,
    pub zc_combined_eval: EF,
    pub beta_sh: EF,
    pub r_sh: Vec<EF>,
    pub gamma_col: EF,
    pub eta: EF,
    pub beta_pre: EF,
    pub q0_u: Vec<usize>,
    pub q1_u: Vec<usize>,
    pub q2_u: Vec<usize>,
    pub w0_eval: EF,
    pub w_final: EF,
    pub f_final: EF,
    pub whir_claim_final: EF,
}

impl OuterPlonkProof {
    pub fn size_breakdown(&self, cfg: &OuterPlonkConfig) -> OuterPlonkBreakdown {
        let p = &cfg.params;
        let gkr4_bytes = self.gkr4_bytes.len();
        let zc_and_evals_bytes = (p.log_rows * L1P_DEG_ZC + L1P_N_COLS_W + L1P_N_COLS_P + L1P_N_NEXT_W) * 24;
        let shift_bytes = (p.log_rows * 2 + 2) * 24;
        let pow_bytes = (cfg.fold_pow.iter().filter(|&&b| b > 0).count()
            + cfg.query_pow.iter().filter(|&&b| b > 0).count())
            * 8;
        let whir_sc_and_final_bytes = 32 // rt_w
            + ((p.k_w + p.k1 + p.k2 + p.m_final()) * 2 + 2 + p.final_len()) * 24
            + 64 // rt1 + rt2
            + pow_bytes;
        let leaves_w_bytes = self.t0_w_leaves.len() * PLONK_LEAF_W_ELEMS * 8;
        let sibs_w_bytes = 2 + self.t0_w_sibs.len() * 32;
        let leaves_pre_bytes = self.t0_p_leaves.len() * PLONK_LEAF_PRE_ELEMS * 8;
        let sibs_pre_bytes = 2 + self.t0_p_sibs.len() * 32;
        let leaves_t1_bytes = self.t1_leaves.len() * PLONK_LEAF1_ELEMS * 24;
        let sibs_t1_bytes = 2 + self.t1_sibs.len() * 32;
        let leaves_t2_bytes = self.t2_leaves.len() * PLONK_LEAF2_ELEMS * 24;
        let sibs_t2_bytes = 2 + self.t2_sibs.len() * 32;
        let total_bytes = gkr4_bytes
            + zc_and_evals_bytes
            + shift_bytes
            + whir_sc_and_final_bytes
            + leaves_w_bytes
            + sibs_w_bytes
            + leaves_pre_bytes
            + sibs_pre_bytes
            + leaves_t1_bytes
            + sibs_t1_bytes
            + leaves_t2_bytes
            + sibs_t2_bytes;
        OuterPlonkBreakdown {
            total_bytes,
            gkr4_bytes,
            zc_and_evals_bytes,
            shift_bytes,
            whir_sc_and_final_bytes,
            leaves_w_bytes,
            sibs_w_bytes,
            leaves_pre_bytes,
            sibs_pre_bytes,
            leaves_t1_bytes,
            sibs_t1_bytes,
            leaves_t2_bytes,
            sibs_t2_bytes,
            sib_counts: [
                self.t0_w_sibs.len(),
                self.t0_p_sibs.len(),
                self.t1_sibs.len(),
                self.t2_sibs.len(),
            ],
        }
    }

    pub fn to_bytes(&self, cfg: &OuterPlonkConfig) -> Vec<u8> {
        let mut out = Vec::with_capacity(84_000);
        out.extend_from_slice(&self.rt_w);
        out.extend_from_slice(&self.gkr4_bytes);
        for rd in &self.zc_polys {
            for e in rd {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        for e in &self.w_eval {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for e in &self.p_eval {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for e in &self.w_next_eval {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for rd in &self.sh_polys {
            for e in rd {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.sigma_shift.to_le_bytes());
        out.extend_from_slice(&self.sigma_shift_pre.to_le_bytes());

        for (s, rd) in self.r0_sc.iter().enumerate() {
            out.extend_from_slice(&rd[0].to_le_bytes());
            out.extend_from_slice(&rd[1].to_le_bytes());
            if s == 0 && cfg.fold_pow[0] > 0 {
                out.extend_from_slice(&self.r0_pow.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.rt1);
        out.extend_from_slice(&self.y_ood_0.to_le_bytes());
        if cfg.query_pow[0] > 0 {
            out.extend_from_slice(&self.q0_pow.to_le_bytes());
        }

        for (s, rd) in self.r1_sc.iter().enumerate() {
            out.extend_from_slice(&rd[0].to_le_bytes());
            out.extend_from_slice(&rd[1].to_le_bytes());
            if s == 0 && cfg.fold_pow[1] > 0 {
                out.extend_from_slice(&self.r1_pow.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.rt2);
        out.extend_from_slice(&self.y_ood_1.to_le_bytes());
        if cfg.query_pow[1] > 0 {
            out.extend_from_slice(&self.q1_pow.to_le_bytes());
        }

        for (s, rd) in self.r2_sc.iter().enumerate() {
            out.extend_from_slice(&rd[0].to_le_bytes());
            out.extend_from_slice(&rd[1].to_le_bytes());
            if s == 0 && cfg.fold_pow[2] > 0 {
                out.extend_from_slice(&self.r2_pow.to_le_bytes());
            }
        }
        for e in &self.a_final {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for rd in &self.fin_sc {
            out.extend_from_slice(&rd[0].to_le_bytes());
            out.extend_from_slice(&rd[1].to_le_bytes());
        }
        if cfg.query_pow[2] > 0 {
            out.extend_from_slice(&self.q2_pow.to_le_bytes());
        }

        for leaf in &self.t0_w_leaves {
            for v in leaf {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t0_w_sibs.len() as u16).to_le_bytes());
        for h in &self.t0_w_sibs {
            out.extend_from_slice(h);
        }

        for leaf in &self.t0_p_leaves {
            for v in leaf {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t0_p_sibs.len() as u16).to_le_bytes());
        for h in &self.t0_p_sibs {
            out.extend_from_slice(h);
        }

        for leaf in &self.t1_leaves {
            for e in leaf {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t1_sibs.len() as u16).to_le_bytes());
        for h in &self.t1_sibs {
            out.extend_from_slice(h);
        }

        for leaf in &self.t2_leaves {
            for e in leaf {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t2_sibs.len() as u16).to_le_bytes());
        for h in &self.t2_sibs {
            out.extend_from_slice(h);
        }

        debug_assert_eq!(out.len(), self.size_breakdown(cfg).total_bytes);
        out
    }

    pub fn from_bytes(
        data: &[u8],
        rt_pre: &[u8; 32],
        pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
        cfg: &OuterPlonkConfig,
    ) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            if *pos + n > data.len() {
                return Err(format!("OuterPlonkProof truncated at {} (need {})", *pos, n));
            }
            let s = &data[*pos..*pos + n];
            *pos += n;
            Ok(s)
        };
        let take_32 = |pos: &mut usize| -> Result<[u8; 32], String> {
            let s = take(pos, 32)?;
            let mut b = [0u8; 32];
            b.copy_from_slice(s);
            Ok(b)
        };
        let take_u64 = |pos: &mut usize| -> Result<u64, String> {
            let s = take(pos, 8)?;
            Ok(u64::from_le_bytes(s.try_into().unwrap()))
        };
        let take_u16 = |pos: &mut usize| -> Result<u16, String> {
            let s = take(pos, 2)?;
            Ok(u16::from_le_bytes(s.try_into().unwrap()))
        };
        let take_f = |pos: &mut usize| -> Result<F, String> {
            let s = take(pos, 8)?;
            F::from_le_bytes_checked(s).ok_or_else(|| format!("non-canonical F at {}", *pos - 8))
        };
        let take_ef = |pos: &mut usize| -> Result<EF, String> {
            let s = take(pos, 24)?;
            EF::from_le_bytes_checked(s).ok_or_else(|| format!("non-canonical EF at {}", *pos - 24))
        };

        let p = &cfg.params;
        let rt_w = take_32(&mut pos)?;
        let gkr_geo = outer_gkr4_geom(p.log_rows);
        let gkr4_bytes = take(&mut pos, gkr_geo.proof_bytes)?.to_vec();

        // Replay transcript strictly to recover `q0_u.len()`, `q1_u.len()`, `q2_u.len()`
        let mut tr = Transcript::new(&cfg.domain_header());
        tr.observe_bytes(rt_pre);
        tr.observe_bytes(&rt_w);
        let st_gkr_init = tr.st;
        let gkr_v = verify_outer_gkr4(p.log_rows, &gkr4_bytes, pub_stmt_bytes, &st_gkr_init)?;
        tr.st = gkr_v.st_final;

        let _ = tr.squeeze_ef(); // alpha_air
        let _ = tr.squeeze_ef(); // alpha_lu
        for _ in 0..p.log_rows {
            let _ = tr.squeeze_ef();
        }
        let mut zc_polys = vec![[EF::ZERO; L1P_DEG_ZC]; p.log_rows];
        for rd in &mut zc_polys {
            let start = pos;
            for e in rd.iter_mut() {
                *e = take_ef(&mut pos)?;
            }
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let eval_start = pos;
        let mut w_eval = [EF::ZERO; L1P_N_COLS_W];
        for e in &mut w_eval {
            *e = take_ef(&mut pos)?;
        }
        let mut p_eval = [EF::ZERO; L1P_N_COLS_P];
        for e in &mut p_eval {
            *e = take_ef(&mut pos)?;
        }
        let mut w_next_eval = [EF::ZERO; L1P_N_NEXT_W];
        for e in &mut w_next_eval {
            *e = take_ef(&mut pos)?;
        }
        tr.observe_bytes(&data[eval_start..pos]);

        let _ = tr.squeeze_ef(); // beta_sh
        let mut sh_polys = vec![[EF::ZERO; 2]; p.log_rows];
        for rd in &mut sh_polys {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let sh_ev_start = pos;
        let sigma_shift = take_ef(&mut pos)?;
        let sigma_shift_pre = take_ef(&mut pos)?;
        tr.observe_bytes(&data[sh_ev_start..pos]);

        let _ = tr.squeeze_ef(); // gamma_col
        let _ = tr.squeeze_ef(); // eta
        let _ = tr.squeeze_ef(); // beta_pre

        // Round 0
        let mut r0_sc = [[EF::ZERO; 2]; PLONK_K_W];
        let mut r0_pow = 0u64;
        for (s, rd) in r0_sc.iter_mut().enumerate() {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[0] > 0 {
                r0_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r0_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let rt1 = take_32(&mut pos)?;
        tr.observe_bytes(&rt1);
        let _ = tr.squeeze_ef(); // z_ood_0
        let ood0_start = pos;
        let y_ood_0 = take_ef(&mut pos)?;
        tr.observe_bytes(&data[ood0_start..pos]);
        let q0_pow = if cfg.query_pow[0] > 0 {
            let n = take_u64(&mut pos)?;
            tr.advance_pow_unchecked(n);
            n
        } else {
            0
        };
        let mut q0_u = tr.squeeze_queries(p.q0, ((1u32 << p.tree0_h()) - 1) as u32);
        q0_u.sort_unstable();
        q0_u.dedup();
        let _ = tr.squeeze_ef(); // gamma_0

        // Round 1
        let mut r1_sc = [[EF::ZERO; 2]; PLONK_K1];
        let mut r1_pow = 0u64;
        for (s, rd) in r1_sc.iter_mut().enumerate() {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[1] > 0 {
                r1_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r1_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let rt2 = take_32(&mut pos)?;
        tr.observe_bytes(&rt2);
        let _ = tr.squeeze_ef(); // z_ood_1
        let ood1_start = pos;
        let y_ood_1 = take_ef(&mut pos)?;
        tr.observe_bytes(&data[ood1_start..pos]);
        let q1_pow = if cfg.query_pow[1] > 0 {
            let n = take_u64(&mut pos)?;
            tr.advance_pow_unchecked(n);
            n
        } else {
            0
        };
        let mut q1_u = tr.squeeze_queries(p.q1, ((1u32 << p.tree1_h()) - 1) as u32);
        q1_u.sort_unstable();
        q1_u.dedup();
        let _ = tr.squeeze_ef(); // gamma_1

        // Round 2 + Final SC
        let mut r2_sc = [[EF::ZERO; 2]; PLONK_K2];
        let mut r2_pow = 0u64;
        for (s, rd) in r2_sc.iter_mut().enumerate() {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[2] > 0 {
                r2_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r2_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let af_start = pos;
        let mut a_final = vec![EF::ZERO; p.final_len()];
        for e in &mut a_final {
            *e = take_ef(&mut pos)?;
        }
        tr.observe_bytes(&data[af_start..pos]);
        let mut fin_sc = vec![[EF::ZERO; 2]; p.m_final()];
        for rd in &mut fin_sc {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let q2_pow = if cfg.query_pow[2] > 0 {
            let n = take_u64(&mut pos)?;
            tr.advance_pow_unchecked(n);
            n
        } else {
            0
        };
        let mut q2_u = tr.squeeze_queries(p.q2, ((1u32 << p.tree2_h()) - 1) as u32);
        q2_u.sort_unstable();
        q2_u.dedup();

        // Openings: Tree_w, Tree_pre, Tree1, Tree2
        let mut t0_w_leaves = Vec::with_capacity(q0_u.len());
        for _ in 0..q0_u.len() {
            let mut leaf = [F::ZERO; PLONK_LEAF_W_ELEMS];
            for v in &mut leaf {
                *v = take_f(&mut pos)?;
            }
            t0_w_leaves.push(leaf);
        }
        let sib_w_n = take_u16(&mut pos)? as usize;
        let mut t0_w_sibs = Vec::with_capacity(sib_w_n);
        for _ in 0..sib_w_n {
            t0_w_sibs.push(take_32(&mut pos)?);
        }

        let mut t0_p_leaves = Vec::with_capacity(q0_u.len());
        for _ in 0..q0_u.len() {
            let mut leaf = [F::ZERO; PLONK_LEAF_PRE_ELEMS];
            for v in &mut leaf {
                *v = take_f(&mut pos)?;
            }
            t0_p_leaves.push(leaf);
        }
        let sib_p_n = take_u16(&mut pos)? as usize;
        let mut t0_p_sibs = Vec::with_capacity(sib_p_n);
        for _ in 0..sib_p_n {
            t0_p_sibs.push(take_32(&mut pos)?);
        }

        let mut t1_leaves = Vec::with_capacity(q1_u.len());
        for _ in 0..q1_u.len() {
            let mut leaf = [EF::ZERO; PLONK_LEAF1_ELEMS];
            for e in &mut leaf {
                *e = take_ef(&mut pos)?;
            }
            t1_leaves.push(leaf);
        }
        let sib1_n = take_u16(&mut pos)? as usize;
        let mut t1_sibs = Vec::with_capacity(sib1_n);
        for _ in 0..sib1_n {
            t1_sibs.push(take_32(&mut pos)?);
        }

        let mut t2_leaves = Vec::with_capacity(q2_u.len());
        for _ in 0..q2_u.len() {
            let mut leaf = [EF::ZERO; PLONK_LEAF2_ELEMS];
            for e in &mut leaf {
                *e = take_ef(&mut pos)?;
            }
            t2_leaves.push(leaf);
        }
        let sib2_n = take_u16(&mut pos)? as usize;
        let mut t2_sibs = Vec::with_capacity(sib2_n);
        for _ in 0..sib2_n {
            t2_sibs.push(take_32(&mut pos)?);
        }

        if pos != data.len() {
            return Err(format!("OuterPlonkProof trailing bytes: {}", data.len() - pos));
        }

        Ok(Self {
            rt_w,
            gkr4_bytes,
            zc_polys,
            w_eval,
            p_eval,
            w_next_eval,
            sh_polys,
            sigma_shift,
            sigma_shift_pre,
            r0_sc,
            r0_pow,
            rt1,
            y_ood_0,
            q0_pow,
            r1_sc,
            r1_pow,
            rt2,
            y_ood_1,
            q1_pow,
            r2_sc,
            r2_pow,
            a_final,
            fin_sc,
            q2_pow,
            t0_w_leaves,
            t0_w_sibs,
            t0_p_leaves,
            t0_p_sibs,
            t1_leaves,
            t1_sibs,
            t2_leaves,
            t2_sibs,
        })
    }

    pub fn to_json_string(
        &self,
        rt_pre: &[u8; 32],
        pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
        cfg: &OuterPlonkConfig,
    ) -> String {
        let ef_hex = |e: &EF| format!("\"{}\"", hex_encode(&e.to_le_bytes()));
        let ef_arr = |es: &[EF]| -> String {
            let items: Vec<String> = es.iter().map(ef_hex).collect();
            format!("[{}]", items.join(","))
        };
        let sib_arr = |hs: &[[u8; 32]]| -> String {
            let items: Vec<String> = hs.iter().map(|h| format!("\"{}\"", hex_encode(h))).collect();
            format!("[{}]", items.join(","))
        };
        let zc_arr: Vec<String> = self.zc_polys.iter().map(|rd| ef_arr(rd)).collect();
        let sh_arr: Vec<String> = self.sh_polys.iter().map(|rd| ef_arr(rd)).collect();
        let r0_arr: Vec<String> = self.r0_sc.iter().map(|rd| ef_arr(rd)).collect();
        let r1_arr: Vec<String> = self.r1_sc.iter().map(|rd| ef_arr(rd)).collect();
        let r2_arr: Vec<String> = self.r2_sc.iter().map(|rd| ef_arr(rd)).collect();
        let fin_arr: Vec<String> = self.fin_sc.iter().map(|rd| ef_arr(rd)).collect();

        let t0w_arr: Vec<String> = self
            .t0_w_leaves
            .iter()
            .map(|leaf| {
                let mut buf = [0u8; PLONK_LEAF_W_ELEMS * 8];
                for (i, v) in leaf.iter().enumerate() {
                    buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
                }
                format!("\"{}\"", hex_encode(&buf))
            })
            .collect();
        let t0p_arr: Vec<String> = self
            .t0_p_leaves
            .iter()
            .map(|leaf| {
                let mut buf = [0u8; PLONK_LEAF_PRE_ELEMS * 8];
                for (i, v) in leaf.iter().enumerate() {
                    buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
                }
                format!("\"{}\"", hex_encode(&buf))
            })
            .collect();
        let t1_arr: Vec<String> = self.t1_leaves.iter().map(|l| ef_arr(l)).collect();
        let t2_arr: Vec<String> = self.t2_leaves.iter().map(|l| ef_arr(l)).collect();

        let bd = self.size_breakdown(cfg);
        format!(
            concat!(
                "{{\n",
                "  \"schema\": \"bch-l1plonk-32w8p-outer-v1\",\n",
                "  \"domain_header_hex\": \"{}\",\n",
                "  \"fold_pow\": [{}, {}, {}],\n",
                "  \"query_pow\": [{}, {}, {}],\n",
                "  \"total_proof_bytes\": {},\n",
                "  \"rt_pre\": \"{}\",\n",
                "  \"rt_w\": \"{}\",\n",
                "  \"pub_stmt_hex\": \"{}\",\n",
                "  \"gkr4_hex\": \"{}\",\n",
                "  \"zc_polys\": [{}],\n",
                "  \"w_eval\": {},\n",
                "  \"p_eval\": {},\n",
                "  \"w_next_eval\": {},\n",
                "  \"sh_polys\": [{}],\n",
                "  \"sigma_shift\": {},\n",
                "  \"sigma_shift_pre\": {},\n",
                "  \"r0_sc\": [{}],\n",
                "  \"r0_pow\": {},\n",
                "  \"rt1\": \"{}\",\n",
                "  \"y_ood_0\": {},\n",
                "  \"q0_pow\": {},\n",
                "  \"r1_sc\": [{}],\n",
                "  \"r1_pow\": {},\n",
                "  \"rt2\": \"{}\",\n",
                "  \"y_ood_1\": {},\n",
                "  \"q1_pow\": {},\n",
                "  \"r2_sc\": [{}],\n",
                "  \"r2_pow\": {},\n",
                "  \"a_final\": {},\n",
                "  \"fin_sc\": [{}],\n",
                "  \"q2_pow\": {},\n",
                "  \"t0_w_leaves\": [{}],\n",
                "  \"t0_w_sibs\": {},\n",
                "  \"t0_p_leaves\": [{}],\n",
                "  \"t0_p_sibs\": {},\n",
                "  \"t1_leaves\": [{}],\n",
                "  \"t1_sibs\": {},\n",
                "  \"t2_leaves\": [{}],\n",
                "  \"t2_sibs\": {}\n",
                "}}\n"
            ),
            hex_encode(&cfg.domain_header()),
            cfg.fold_pow[0], cfg.fold_pow[1], cfg.fold_pow[2],
            cfg.query_pow[0], cfg.query_pow[1], cfg.query_pow[2],
            bd.total_bytes,
            hex_encode(rt_pre),
            hex_encode(&self.rt_w),
            hex_encode(pub_stmt_bytes),
            hex_encode(&self.gkr4_bytes),
            zc_arr.join(","),
            ef_arr(&self.w_eval),
            ef_arr(&self.p_eval),
            ef_arr(&self.w_next_eval),
            sh_arr.join(","),
            ef_hex(&self.sigma_shift),
            ef_hex(&self.sigma_shift_pre),
            r0_arr.join(","),
            self.r0_pow,
            hex_encode(&self.rt1),
            ef_hex(&self.y_ood_0),
            self.q0_pow,
            r1_arr.join(","),
            self.r1_pow,
            hex_encode(&self.rt2),
            ef_hex(&self.y_ood_1),
            self.q1_pow,
            r2_arr.join(","),
            self.r2_pow,
            ef_arr(&self.a_final),
            fin_arr.join(","),
            self.q2_pow,
            t0w_arr.join(","),
            sib_arr(&self.t0_w_sibs),
            t0p_arr.join(","),
            sib_arr(&self.t0_p_sibs),
            t1_arr.join(","),
            sib_arr(&self.t1_sibs),
            t2_arr.join(","),
            sib_arr(&self.t2_sibs),
        )
    }
}

impl OuterPlonkVerifyTrace {
    pub fn to_parity_json(
        &self,
        rt_pre: &[u8; 32],
        rt_w: &[u8; 32],
        pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
        w_eval: &[EF; L1P_N_COLS_W],
        p_eval: &[EF; L1P_N_COLS_P],
        w_next_eval: &[EF; L1P_N_NEXT_W],
    ) -> String {
        let ef_hex = |e: &EF| format!("\"{}\"", hex_encode(&e.to_le_bytes()));
        let ef_arr = |es: &[EF]| -> String {
            let items: Vec<String> = es.iter().map(ef_hex).collect();
            format!("[{}]", items.join(","))
        };
        let u_arr = |us: &[usize]| -> String {
            let items: Vec<String> = us.iter().map(|x| x.to_string()).collect();
            format!("[{}]", items.join(","))
        };
        format!(
            concat!(
                "{{\n",
                "  \"schema\": \"bch-l1plonk-32w8p-parity-v1\",\n",
                "  \"log_rows\": {},\n",
                "  \"rt_pre\": \"{}\",\n",
                "  \"rt_w\": \"{}\",\n",
                "  \"pub_stmt_hex\": \"{}\",\n",
                "  \"st_gkr_init\": \"{}\",\n",
                "  \"st_after_gkr\": \"{}\",\n",
                "  \"gamma_lu\": {},\n",
                "  \"beta_lu\": {},\n",
                "  \"gamma_air\": {},\n",
                "  \"beta_air\": {},\n",
                "  \"lam_air\": {},\n",
                "  \"r_leaf\": {},\n",
                "  \"gkr_final_claim\": {},\n",
                "  \"alpha_air\": {},\n",
                "  \"alpha_lu\": {},\n",
                "  \"tau_zc\": {},\n",
                "  \"r_zc\": {},\n",
                "  \"row_lo9\": {},\n",
                "  \"w_eval\": {},\n",
                "  \"p_eval\": {},\n",
                "  \"w_next_eval\": {},\n",
                "  \"air_eval\": {},\n",
                "  \"p_leaf_eval\": {},\n",
                "  \"q_leaf_eval\": {},\n",
                "  \"zc_combined_eval\": {},\n",
                "  \"beta_sh\": {},\n",
                "  \"r_sh\": {},\n",
                "  \"gamma_col\": {},\n",
                "  \"eta\": {},\n",
                "  \"beta_pre\": {},\n",
                "  \"q0_u\": {},\n",
                "  \"q1_u\": {},\n",
                "  \"q2_u\": {},\n",
                "  \"w0_eval\": {},\n",
                "  \"w_final\": {},\n",
                "  \"f_final\": {},\n",
                "  \"whir_claim_final\": {}\n",
                "}}\n"
            ),
            self.r_zc.len(),
            hex_encode(rt_pre),
            hex_encode(rt_w),
            hex_encode(pub_stmt_bytes),
            hex_encode(&self.st_gkr_init),
            hex_encode(&self.st_after_gkr),
            ef_hex(&self.gamma_lu),
            ef_hex(&self.beta_lu),
            ef_hex(&self.gamma_air),
            ef_hex(&self.beta_air),
            ef_hex(&self.lam_air),
            ef_arr(&self.r_leaf),
            ef_hex(&self.gkr_final_claim),
            ef_hex(&self.alpha_air),
            ef_hex(&self.alpha_lu),
            ef_arr(&self.tau_zc),
            ef_arr(&self.r_zc),
            ef_hex(&self.row_lo9),
            ef_arr(w_eval),
            ef_arr(p_eval),
            ef_arr(w_next_eval),
            ef_hex(&self.air_eval),
            ef_hex(&self.p_leaf_eval),
            ef_hex(&self.q_leaf_eval),
            ef_hex(&self.zc_combined_eval),
            ef_hex(&self.beta_sh),
            ef_arr(&self.r_sh),
            ef_hex(&self.gamma_col),
            ef_hex(&self.eta),
            ef_hex(&self.beta_pre),
            u_arr(&self.q0_u),
            u_arr(&self.q1_u),
            u_arr(&self.q2_u),
            ef_hex(&self.w0_eval),
            ef_hex(&self.w_final),
            ef_hex(&self.f_final),
            ef_hex(&self.whir_claim_final),
        )
    }
}

// ========================================================================= 2-Tree Outer Prover

#[derive(Clone, Debug)]
pub struct OuterPlonkPrecomp {
    pub rt_pre: [u8; 32],
}

pub fn precompute_outer_plonk_rt_pre(
    trace: &L1PlonkTrace,
    params: OuterPlonkParams,
) -> OuterPlonkPrecomp {
    assert_eq!(trace.log_rows, params.log_rows);
    let mut fpre_mono = trace_to_fpre_evals(trace);
    evals_to_monomials_base(&mut fpre_mono, params.m_pre());
    let tree_pre = build_tree_base_streaming(&fpre_mono, params.m_pre(), params.log_n_pre(), params.k_pre);
    let rt_pre = tree_pre.root();
    drop(tree_pre);
    OuterPlonkPrecomp { rt_pre }
}

pub fn prove_outer_plonk(
    trace: &L1PlonkTrace,
    cfg: OuterPlonkConfig,
) -> Result<(OuterPlonkProof, OuterPlonkStats), String> {
    prove_outer_plonk_with_precomp(trace, cfg, None)
}

pub fn prove_outer_plonk_with_precomp(
    trace: &L1PlonkTrace,
    cfg: OuterPlonkConfig,
    precomp: Option<&OuterPlonkPrecomp>,
) -> Result<(OuterPlonkProof, OuterPlonkStats), String> {
    let t_total = Instant::now();
    let p = cfg.params;
    assert_eq!(
        trace.log_rows, p.log_rows,
        "prove_outer_plonk trace.log_rows ({}) != cfg.params.log_rows ({})",
        trace.log_rows, p.log_rows
    );
    let pub_stmt_bytes = pub_stmt_16_to_bytes(&trace.pub_words);

    // 0a. Commit preprocessed `Tree_pre`. When `drop_tree_pre_before_w` is set (64K / H0=26),
    //     drop `tree_pre` immediately (or reuse `precomp`) so two 4 GiB trees are never live together.
    let t_pre = Instant::now();
    let fpre_evals = trace_to_fpre_evals(trace);
    let mut fpre_mono = fpre_evals.clone();
    evals_to_monomials_base(&mut fpre_mono, p.m_pre());
    let (rt_pre, mut tree_pre_opt) = if let Some(pc) = precomp {
        (pc.rt_pre, None)
    } else {
        let tp = build_tree_base_streaming(&fpre_mono, p.m_pre(), p.log_n_pre(), p.k_pre);
        let r = tp.root();
        if p.drop_tree_pre_before_w {
            drop(tp);
            (r, None)
        } else {
            (r, Some(tp))
        }
    };
    let ms_tree_pre = t_pre.elapsed().as_secs_f64() * 1000.0;

    // 0b. Commit witness `Tree_w`
    let t_w = Instant::now();
    let fw_evals = trace_to_fw_evals(trace);
    let mut fw_mono = fw_evals.clone();
    evals_to_monomials_base(&mut fw_mono, p.m_w());
    let tree_w = build_tree_base_streaming(&fw_mono, p.m_w(), p.log_n_w(), p.k_w);
    let rt_w = tree_w.root();
    let ms_tree_w = t_w.elapsed().as_secs_f64() * 1000.0;

    // 1. Transcript Init + Outer SHA-256 `4-ary GKR-LogUp` (bit-exact with `gkr4_cashvm.mjs`!)
    let t_gkr = Instant::now();
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&rt_pre);
    tr.observe_bytes(&rt_w);
    let st_gkr_init = tr.st;

    let (gamma_lu, beta_lu) = peek_outer_gkr4_chals(&st_gkr_init, &pub_stmt_bytes);
    let (gamma_air, beta_air) = bridge_gkr4_to_reccpu_chals(gamma_lu, beta_lu);
    let (p_raw, q_raw) = build_l1p_gkr_leaves(&trace.w_rows, &trace.p_rows, beta_air, gamma_air);
    let p_gkr: Vec<EF> = p_raw.iter().map(|v| v.neg()).collect();

    let gkr_res = prove_outer_gkr4(p.log_rows, &p_gkr, &q_raw, &pub_stmt_bytes, &st_gkr_init)?;
    let gkr4_bytes = gkr_res.proof_bytes;
    let r_leaf = gkr_res.r_leaf;
    let lam_air = gkr_res.lam_final.neg();
    tr.st = gkr_res.st_final;
    let ms_gkr4 = t_gkr.elapsed().as_secs_f64() * 1000.0;

    // 2. `log_rows`-Round Deg-9 Zerocheck (`L1_PLONK` 160-constraint AIR + 4-frac GKR4 Leaf)
    let t_zc = Instant::now();
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = vec![EF::ZERO; p.log_rows];
    for t in &mut tau_zc {
        *t = tr.squeeze_ef();
    }

    let n_rows = p.n_rows();
    let mut w_tbl: Vec<Vec<EF>> = (0..L1P_N_COLS_W)
        .map(|c| (0..n_rows).map(|r| EF::from_base(trace.w_rows[r][c])).collect())
        .collect();
    let mut p_tbl: Vec<Vec<EF>> = (0..L1P_N_COLS_P)
        .map(|c| (0..n_rows).map(|r| EF::from_base(trace.p_rows[r][c])).collect())
        .collect();
    let mut wn_tbl: Vec<Vec<EF>> = (0..L1P_N_NEXT_W)
        .map(|c| {
            (0..n_rows)
                .map(|r| EF::from_base(trace.w_rows[shift_row(r, n_rows)][c]))
                .collect()
        })
        .collect();
    let mut eq_tau_tbl = build_eq_table(&tau_zc);
    let mut eq_leaf_tbl = build_eq_table(&r_leaf);

    let mut r_zc = vec![EF::ZERO; p.log_rows];
    let mut zc_polys = vec![[EF::ZERO; L1P_DEG_ZC]; p.log_rows];
    let mut zc_claim = alpha_lu.mul(gkr_res.final_claim.neg());

    let n_threads = outer_plonk_threads();

    for round in 0..p.log_rows {
        let half = 1usize << (p.log_rows - 1 - round);
        let rem_bits = p.log_rows - 1 - round;
        let eval_range = |b_start: usize, b_end: usize| -> [EF; L1P_DEG_ZC + 1] {
            let mut ys = [EF::ZERO; L1P_DEG_ZC + 1];
            let mut x_pt = vec![EF::ZERO; p.log_rows];
            for k in 0..round {
                x_pt[k] = r_zc[k];
            }
            let mut cur_w = [EF::ZERO; L1P_N_COLS_W];
            let mut d_w = [EF::ZERO; L1P_N_COLS_W];
            let mut cur_p = [EF::ZERO; L1P_N_COLS_P];
            let mut d_p = [EF::ZERO; L1P_N_COLS_P];
            let mut cur_wn = [EF::ZERO; L1P_N_NEXT_W];
            let mut d_wn = [EF::ZERO; L1P_N_NEXT_W];

            for b in b_start..b_end {
                for bit in 0..rem_bits {
                    x_pt[round + 1 + bit] = if ((b >> bit) & 1) == 1 { EF::ONE } else { EF::ZERO };
                }
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let mut cur_et = eq_tau_tbl[i0];
                let d_et = eq_tau_tbl[i1].sub(cur_et);
                let mut cur_el = eq_leaf_tbl[i0];
                let d_el = eq_leaf_tbl[i1].sub(cur_el);
                for c in 0..L1P_N_COLS_W {
                    let v0 = w_tbl[c][i0];
                    cur_w[c] = v0;
                    d_w[c] = w_tbl[c][i1].sub(v0);
                }
                for c in 0..L1P_N_COLS_P {
                    let v0 = p_tbl[c][i0];
                    cur_p[c] = v0;
                    d_p[c] = p_tbl[c][i1].sub(v0);
                }
                for c in 0..L1P_N_NEXT_W {
                    let v0 = wn_tbl[c][i0];
                    cur_wn[c] = v0;
                    d_wn[c] = wn_tbl[c][i1].sub(v0);
                }

                for t in 0..=L1P_DEG_ZC {
                    x_pt[round] = EF::from_base(F(t as u64));
                    let term = eval_l1p_combined(
                        &cur_w, &cur_wn, &cur_p, &x_pt, cur_et, cur_el, alpha_air, alpha_lu,
                        beta_air, gamma_air, lam_air,
                    );
                    ys[t] = ys[t].add(term);

                    if t < L1P_DEG_ZC {
                        cur_et = cur_et.add(d_et);
                        cur_el = cur_el.add(d_el);
                        for c in 0..L1P_N_COLS_W {
                            cur_w[c] = cur_w[c].add(d_w[c]);
                        }
                        for c in 0..L1P_N_COLS_P {
                            cur_p[c] = cur_p[c].add(d_p[c]);
                        }
                        for c in 0..L1P_N_NEXT_W {
                            cur_wn[c] = cur_wn[c].add(d_wn[c]);
                        }
                    }
                }
            }
            ys
        };

        let ys = if half >= 64 {
            let chunk = (half + n_threads - 1) / n_threads;
            let partials: Vec<[EF; L1P_DEG_ZC + 1]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let start = t * chunk;
                    let end = (start + chunk).min(half);
                    if start < end {
                        let er = &eval_range;
                        hs.push(s.spawn(move || er(start, end)));
                    }
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut sum = [EF::ZERO; L1P_DEG_ZC + 1];
            for p_ys in partials {
                for t in 0..=L1P_DEG_ZC {
                    sum[t] = sum[t].add(p_ys[t]);
                }
            }
            sum
        } else {
            eval_range(0, half)
        };

        let coeffs = interpolate_deg9(&ys);
        let send = [
            coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8],
            coeffs[9],
        ];
        zc_polys[round] = send;
        tr.observe_efs(&send);

        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for &c in &send[1..] {
            c1 = c1.sub(c);
        }
        debug_assert_eq!(c1, coeffs[1], "Zerocheck round {} claim mismatch!", round);
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&coeffs, ri);

        // Fold tables along ri
        let mut n_et = vec![EF::ZERO; half];
        let mut n_el = vec![EF::ZERO; half];
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            n_et[b] = eq_tau_tbl[i0].add(ri.mul(eq_tau_tbl[i1].sub(eq_tau_tbl[i0])));
            n_el[b] = eq_leaf_tbl[i0].add(ri.mul(eq_leaf_tbl[i1].sub(eq_leaf_tbl[i0])));
        }
        eq_tau_tbl = n_et;
        eq_leaf_tbl = n_el;

        for c in 0..L1P_N_COLS_W {
            let mut nw = vec![EF::ZERO; half];
            for b in 0..half {
                let v0 = w_tbl[c][2 * b];
                nw[b] = v0.add(ri.mul(w_tbl[c][2 * b + 1].sub(v0)));
            }
            w_tbl[c] = nw;
        }
        for c in 0..L1P_N_COLS_P {
            let mut np = vec![EF::ZERO; half];
            for b in 0..half {
                let v0 = p_tbl[c][2 * b];
                np[b] = v0.add(ri.mul(p_tbl[c][2 * b + 1].sub(v0)));
            }
            p_tbl[c] = np;
        }
        for c in 0..L1P_N_NEXT_W {
            let mut nwn = vec![EF::ZERO; half];
            for b in 0..half {
                let v0 = wn_tbl[c][2 * b];
                nwn[b] = v0.add(ri.mul(wn_tbl[c][2 * b + 1].sub(v0)));
            }
            wn_tbl[c] = nwn;
        }
    }

    let w_eval: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| w_tbl[c][0]);
    let p_eval: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| p_tbl[c][0]);
    let w_next_eval: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| wn_tbl[c][0]);
    {
        let mut all_ev = Vec::with_capacity(L1P_N_COLS_W + L1P_N_COLS_P + L1P_N_NEXT_W);
        all_ev.extend_from_slice(&w_eval);
        all_ev.extend_from_slice(&p_eval);
        all_ev.extend_from_slice(&w_next_eval);
        tr.observe_efs(&all_ev);
    }
    let ms_zc = t_zc.elapsed().as_secs_f64() * 1000.0;

    // 3. 15-Round Deg-2 Shift Sumcheck (`w_next[0..16]`)
    let t_sh = Instant::now();
    let beta_sh = tr.squeeze_ef();
    let mut bpows = [EF::ONE; L1P_N_NEXT_W];
    for j in 1..L1P_N_NEXT_W {
        bpows[j] = bpows[j - 1].mul(beta_sh);
    }
    let mut sh_f = vec![EF::ZERO; n_rows];
    for r in 0..n_rows {
        let mut acc = EF::ZERO;
        for j in 0..L1P_N_NEXT_W {
            acc = acc.add(bpows[j].scale(trace.w_rows[r][j]));
        }
        sh_f[r] = acc;
    }
    let mut sh_t = build_shift_t_table(&r_zc);
    let mut sh_polys = vec![[EF::ZERO; 2]; p.log_rows];
    let mut r_sh = vec![EF::ZERO; p.log_rows];
    for round in 0..p.log_rows {
        let (send, _, ri) = fold_deg2_step(&mut sh_f, &mut sh_t, &mut tr, 0);
        sh_polys[round] = send;
        r_sh[round] = ri;
    }
    let sigma_shift = sh_f[0];

    // Compute `sigma_shift_pre = sum_{c<8} beta_sh^c * f_pre(c, r_sh)` (`24 B` — enables 1 shared `w0(z)`!)
    let eq_r_sh = build_eq_table(&r_sh);
    let mut sigma_shift_pre = EF::ZERO;
    for r in 0..n_rows {
        let mut row_acc = EF::ZERO;
        for c in 0..L1P_N_COLS_P {
            row_acc = row_acc.add(bpows[c].scale(trace.p_rows[r][c]));
        }
        sigma_shift_pre = sigma_shift_pre.add(eq_r_sh[r].mul(row_acc));
    }
    tr.observe_efs(&[sigma_shift, sigma_shift_pre]);
    let ms_sh = t_sh.elapsed().as_secs_f64() * 1000.0;

    // 4. Batched 2-Tree WHIR Initial Table (`f0 = f_w + beta_pre * f_pre_pad`)
    let t_whir = Instant::now();
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_pre = tr.squeeze_ef();

    let eq_r_zc = build_eq_table(&r_zc);
    let mut gpows = [EF::ONE; L1P_N_COLS_W];
    for c in 1..L1P_N_COLS_W {
        gpows[c] = gpows[c - 1].mul(gamma_col);
    }

    let mut w_cur = vec![EF::ZERO; 1usize << p.m_w()];
    let mut f_cur = vec![EF::ZERO; 1usize << p.m_w()];
    for r in 0..n_rows {
        let base_w = r << L1P_LOG_COLS_W;
        let base_p = r << L1P_LOG_COLS_P;
        let eqz = eq_r_zc[r];
        let eqs_eta = eta.mul(eq_r_sh[r]);
        for c in 0..L1P_N_COLS_W {
            let mut wv = eqz.mul(gpows[c]);
            if c < L1P_N_NEXT_W {
                wv = wv.add(eqs_eta.mul(bpows[c]));
            }
            w_cur[base_w | c] = wv;

            let mut fv = EF::from_base(fw_evals[base_w | c]);
            if c < L1P_N_COLS_P {
                fv = fv.add(beta_pre.scale(fpre_evals[base_p | c]));
            }
            f_cur[base_w | c] = fv;
        }
    }
    drop(fw_evals);
    drop(fpre_evals);

    // 5. WHIR Round 0 (`K_w = 5`, fold PoW at `s == 0`) -> `f_1` (`M1`), `Tree1` (`H1`)
    let mut r0_sc = [[EF::ZERO; 2]; PLONK_K_W];
    let mut r0_pow = 0u64;
    let mut alphas_0 = [EF::ZERO; PLONK_K_W];
    for s in 0..PLONK_K_W {
        let pbits = if s == 0 { cfg.fold_pow[0] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r0_sc[s] = send;
        if s == 0 {
            r0_pow = nonce;
        }
        alphas_0[s] = a;
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, p.m1());
    let tree1 = build_tree_ef_streaming(&f1_mono, p.m1(), p.log_n1(), p.k1);
    let rt1 = tree1.root();
    tr.observe_bytes(&rt1);

    let z_ood_0 = tr.squeeze_ef();
    let y_ood_0 = eval_poly_ef(&f1_mono, z_ood_0);
    tr.observe_ef(y_ood_0);
    let q0_pow = tr.grind_pow(cfg.query_pow[0]);
    let mut q0_u = tr.squeeze_queries(p.q0, ((1u32 << p.tree0_h()) - 1) as u32);
    q0_u.sort_unstable();
    q0_u.dedup();
    let gamma_0 = tr.squeeze_ef();

    // Open `q0_u` in BOTH `Tree_w` & `Tree_pre` and DROP both immediately to keep RSS low!
    let tw_w = precompute_twiddles(p.m_w());
    let tw_pre = precompute_twiddles(p.m_pre());
    let t0_w_leaves: Vec<[F; PLONK_LEAF_W_ELEMS]> = q0_u
        .iter()
        .map(|&idx| {
            open_tree_base_leaf(&fw_mono, p.m_w(), p.log_n_w(), p.k_w, idx, &tw_w)
                .try_into()
                .unwrap()
        })
        .collect();
    let t0_p_leaves: Vec<[F; PLONK_LEAF_PRE_ELEMS]> = q0_u
        .iter()
        .map(|&idx| {
            open_tree_base_leaf(&fpre_mono, p.m_pre(), p.log_n_pre(), p.k_pre, idx, &tw_pre)
                .try_into()
                .unwrap()
        })
        .collect();
    let t0_w_sibs = tree_w.open_pruned(&q0_u);
    drop(tree_w);
    let tree_pre = match tree_pre_opt.take() {
        Some(tp) => tp,
        None => {
            let tp = build_tree_base_streaming(&fpre_mono, p.m_pre(), p.log_n_pre(), p.k_pre);
            debug_assert_eq!(tp.root(), rt_pre, "OuterPlonkPrecomp rt_pre mismatch!");
            tp
        }
    };
    let t0_p_sibs = tree_pre.open_pruned(&q0_u);
    drop(tree_pre);
    drop(fw_mono);
    drop(fpre_mono);
    drop(tw_w);
    drop(tw_pre);

    // Update `w_cur` with OOD_0 + `q0_u` constraints
    let scale_pre = beta_pre
        .mul(EF::ONE.sub(alphas_0[3]))
        .mul(EF::ONE.sub(alphas_0[4]));
    let w_t0 = F::two_adic_generator(p.tree0_h());
    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_0, p.m1()));
        for i in 0..w_cur.len() {
            w_cur[i] = w_cur[i].add(gamma_0.mul(ood_eq[i]));
        }
        let mut gpow = gamma_0.square();
        for (j, &idx) in q0_u.iter().enumerate() {
            let u_j = w_t0.pow(idx as u64);
            let fw_fold = fold_leaf_base(&t0_w_leaves[j], idx, p.log_n_w(), &alphas_0);
            let fp_fold = fold_leaf_base(&t0_p_leaves[j], idx, p.log_n_pre(), &alphas_0[0..p.k_pre]);
            let combined_fold = fw_fold.add(scale_pre.mul(fp_fold));
            debug_assert_eq!(
                combined_fold,
                eval_poly_at_base(&f1_mono, u_j),
                "Round 0 2-tree batched fold mismatch at query {} (idx={})",
                j,
                idx
            );
            let u_eq = build_eq_table(&pow_vec_base(u_j, p.m1()));
            for i in 0..w_cur.len() {
                w_cur[i] = w_cur[i].add(gpow.mul(u_eq[i]));
            }
            gpow = gpow.mul(gamma_0);
        }
    }

    // 6. WHIR Round 1 (`K1 = 4`, fold PoW at `s == 0`) -> `f_2` (`M2`), `Tree2` (`H2`)
    let mut r1_sc = [[EF::ZERO; 2]; PLONK_K1];
    let mut r1_pow = 0u64;
    let mut alphas_1 = [EF::ZERO; PLONK_K1];
    for s in 0..PLONK_K1 {
        let pbits = if s == 0 { cfg.fold_pow[1] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r1_sc[s] = send;
        if s == 0 {
            r1_pow = nonce;
        }
        alphas_1[s] = a;
    }

    let mut f2_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f2_mono, p.m2());
    let tree2 = build_tree_ef_streaming(&f2_mono, p.m2(), p.log_n2(), p.k2);
    let rt2 = tree2.root();
    tr.observe_bytes(&rt2);

    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = eval_poly_ef(&f2_mono, z_ood_1);
    tr.observe_ef(y_ood_1);
    let q1_pow = tr.grind_pow(cfg.query_pow[1]);
    let mut q1_u = tr.squeeze_queries(p.q1, ((1u32 << p.tree1_h()) - 1) as u32);
    q1_u.sort_unstable();
    q1_u.dedup();
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(p.m1());
    let t1_leaves: Vec<[EF; PLONK_LEAF1_ELEMS]> = q1_u
        .iter()
        .map(|&idx| {
            open_tree_ef_leaf(&f1_mono, p.m1(), p.log_n1(), p.k1, idx, &tw1)
                .try_into()
                .unwrap()
        })
        .collect();
    let t1_sibs = tree1.open_pruned(&q1_u);
    drop(tree1);
    drop(f1_mono);
    drop(tw1);

    let w_t1 = F::two_adic_generator(p.tree1_h());
    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_1, p.m2()));
        for i in 0..w_cur.len() {
            w_cur[i] = w_cur[i].add(gamma_1.mul(ood_eq[i]));
        }
        let mut gpow = gamma_1.square();
        for (j, &idx) in q1_u.iter().enumerate() {
            let u_j = w_t1.pow(idx as u64);
            debug_assert_eq!(
                fold_leaf_ef(&t1_leaves[j], idx, p.log_n1(), &alphas_1),
                eval_poly_at_base(&f2_mono, u_j),
                "Round 1 leaf fold mismatch at query {}",
                j
            );
            let u_eq = build_eq_table(&pow_vec_base(u_j, p.m2()));
            for i in 0..w_cur.len() {
                w_cur[i] = w_cur[i].add(gpow.mul(u_eq[i]));
            }
            gpow = gpow.mul(gamma_1);
        }
    }

    // 7. WHIR Round 2 (`K2 = 4`, fold PoW at `s == 0`) -> `a_final` (`2^{m_final}` EFs), Final SC (`m_final` rounds)
    let mut r2_sc = [[EF::ZERO; 2]; PLONK_K2];
    let mut r2_pow = 0u64;
    let mut alphas_2 = [EF::ZERO; PLONK_K2];
    for s in 0..PLONK_K2 {
        let pbits = if s == 0 { cfg.fold_pow[2] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r2_sc[s] = send;
        if s == 0 {
            r2_pow = nonce;
        }
        alphas_2[s] = a;
    }

    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, p.m_final());
    tr.observe_efs(&a_final);

    let mut fin_sc = vec![[EF::ZERO; 2]; p.m_final()];
    for s in 0..p.m_final() {
        let (send, _, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, 0);
        fin_sc[s] = send;
    }

    let q2_pow = tr.grind_pow(cfg.query_pow[2]);
    let mut q2_u = tr.squeeze_queries(p.q2, ((1u32 << p.tree2_h()) - 1) as u32);
    q2_u.sort_unstable();
    q2_u.dedup();

    let tw2 = precompute_twiddles(p.m2());
    let t2_leaves: Vec<[EF; PLONK_LEAF2_ELEMS]> = q2_u
        .iter()
        .map(|&idx| {
            open_tree_ef_leaf(&f2_mono, p.m2(), p.log_n2(), p.k2, idx, &tw2)
                .try_into()
                .unwrap()
        })
        .collect();
    let t2_sibs = tree2.open_pruned(&q2_u);
    drop(tree2);
    drop(f2_mono);
    drop(tw2);

    let ms_whir = t_whir.elapsed().as_secs_f64() * 1000.0;
    let ms_total = t_total.elapsed().as_secs_f64() * 1000.0;

    let proof = OuterPlonkProof {
        rt_w,
        gkr4_bytes,
        zc_polys,
        w_eval,
        p_eval,
        w_next_eval,
        sh_polys,
        sigma_shift,
        sigma_shift_pre,
        r0_sc,
        r0_pow,
        rt1,
        y_ood_0,
        q0_pow,
        r1_sc,
        r1_pow,
        rt2,
        y_ood_1,
        q1_pow,
        r2_sc,
        r2_pow,
        a_final,
        fin_sc,
        q2_pow,
        t0_w_leaves,
        t0_w_sibs,
        t0_p_leaves,
        t0_p_sibs,
        t1_leaves,
        t1_sibs,
        t2_leaves,
        t2_sibs,
    };
    let breakdown = proof.size_breakdown(&cfg);
    let stats = OuterPlonkStats {
        rt_pre,
        ms_tree_pre,
        ms_tree_w,
        ms_gkr4,
        ms_zc,
        ms_sh,
        ms_whir,
        ms_total,
        breakdown,
    };
    Ok((proof, stats))
}

// ========================================================================= Independent Verifier

pub fn verify_outer_plonk(
    proof: &OuterPlonkProof,
    rt_pre: &[u8; 32],
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    cfg: &OuterPlonkConfig,
) -> Result<OuterPlonkVerifyTrace, String> {
    let p = cfg.params;
    if proof.zc_polys.len() != p.log_rows
        || proof.sh_polys.len() != p.log_rows
        || proof.a_final.len() != p.final_len()
        || proof.fin_sc.len() != p.m_final()
    {
        return Err("OuterPlonkProof shape mismatch vs OuterPlonkParams".into());
    }

    // 1. Transcript + SHA-256 `4-ary GKR-LogUp` (`logLeaves = log_rows`)
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(rt_pre);
    tr.observe_bytes(&proof.rt_w);
    let st_gkr_init = tr.st;

    let gkr_v = verify_outer_gkr4(p.log_rows, &proof.gkr4_bytes, pub_stmt_bytes, &st_gkr_init)?;
    let (gamma_air, beta_air) = bridge_gkr4_to_reccpu_chals(gkr_v.gamma_lu, gkr_v.beta_lu);
    let r_leaf = gkr_v.r_leaf;
    let lam_air = gkr_v.lam_final.neg();
    let st_after_gkr = gkr_v.st_final;
    tr.st = st_after_gkr;

    // 2. `log_rows`-Round Deg-9 Zerocheck (`L1_PLONK` 160-constraint AIR + 4-frac Leaf)
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = vec![EF::ZERO; p.log_rows];
    for t in &mut tau_zc {
        *t = tr.squeeze_ef();
    }

    let mut zc_claim = alpha_lu.mul(gkr_v.final_claim.neg());
    let mut r_zc = vec![EF::ZERO; p.log_rows];
    for round in 0..p.log_rows {
        let send = &proof.zc_polys[round];
        tr.observe_efs(send);
        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for &c in &send[1..] {
            c1 = c1.sub(c);
        }
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        let full = [
            send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7], send[8],
        ];
        zc_claim = eval_poly_ef(&full, ri);
    }

    {
        let mut all_ev = Vec::with_capacity(L1P_N_COLS_W + L1P_N_COLS_P + L1P_N_NEXT_W);
        all_ev.extend_from_slice(&proof.w_eval);
        all_ev.extend_from_slice(&proof.p_eval);
        all_ev.extend_from_slice(&proof.w_next_eval);
        tr.observe_efs(&all_ev);
    }

    let eq_tau = eval_eq(&tau_zc, &r_zc);
    let eq_leaf = eval_eq(&r_leaf, &r_zc);
    let row_lo9 = eval_row_lo9(&r_zc);
    let air_eval = eval_l1p_air(&proof.w_eval, &proof.w_next_eval, &proof.p_eval, row_lo9, alpha_air);
    let (p_leaf_eval, q_leaf_eval) = eval_l1p_leaf(&proof.w_eval, &proof.p_eval, beta_air, gamma_air);
    let zc_combined_eval = eval_l1p_combined(
        &proof.w_eval,
        &proof.w_next_eval,
        &proof.p_eval,
        &r_zc,
        eq_tau,
        eq_leaf,
        alpha_air,
        alpha_lu,
        beta_air,
        gamma_air,
        lam_air,
    );
    if zc_combined_eval != zc_claim {
        return Err("Outer L1_PLONK Zerocheck terminal check failed".into());
    }

    // 3. `log_rows`-Round Deg-2 Shift Sumcheck
    let beta_sh = tr.squeeze_ef();
    let mut sh_claim = eval_poly_ef(&proof.w_next_eval, beta_sh);
    let mut r_sh = vec![EF::ZERO; p.log_rows];
    for round in 0..p.log_rows {
        let send = &proof.sh_polys[round];
        tr.observe_efs(send);
        let c1 = sh_claim.sub(send[0].add(send[0])).sub(send[1]);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[send[0], c1, send[1]], ri);
    }
    tr.observe_efs(&[proof.sigma_shift, proof.sigma_shift_pre]);
    let t_shift_val = eval_shift_t(&r_zc, &r_sh);
    if proof.sigma_shift.mul(t_shift_val) != sh_claim {
        return Err("Outer L1_PLONK Shift sumcheck terminal check failed".into());
    }

    // 4. Initial 2-Tree Batched WHIR Claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_pre = tr.squeeze_ef();
    let w_part = eval_poly_ef(&proof.w_eval, gamma_col).add(eta.mul(proof.sigma_shift));
    let p_part = eval_poly_ef(&proof.p_eval, gamma_col).add(eta.mul(proof.sigma_shift_pre));
    let mut whir_claim = w_part.add(beta_pre.mul(p_part));

    // 5. WHIR Round 0 (`K_w = 5, K_pre = 3`)
    let mut alphas_0 = [EF::ZERO; PLONK_K_W];
    for s in 0..PLONK_K_W {
        let send = &proof.r0_sc[s];
        tr.observe_efs(send);
        if s == 0 && cfg.fold_pow[0] > 0 && !tr.verify_pow(cfg.fold_pow[0], proof.r0_pow) {
            return Err("Outer WHIR Round 0 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_0[s] = a;
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    tr.observe_bytes(&proof.rt1);
    let z_ood_0 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_0);
    if cfg.query_pow[0] > 0 && !tr.verify_pow(cfg.query_pow[0], proof.q0_pow) {
        return Err("Outer WHIR Round 0 query PoW failed".into());
    }
    let mut q0_u = tr.squeeze_queries(p.q0, ((1u32 << p.tree0_h()) - 1) as u32);
    q0_u.sort_unstable();
    q0_u.dedup();
    let gamma_0 = tr.squeeze_ef();

    if proof.t0_w_leaves.len() != q0_u.len() || proof.t0_p_leaves.len() != q0_u.len() {
        return Err("Outer WHIR Round 0 leaf count mismatch".into());
    }
    let t0_w_pairs: Vec<(usize, [u8; 32])> = q0_u
        .iter()
        .zip(proof.t0_w_leaves.iter())
        .map(|(&idx, leaf)| {
            let mut buf = [0u8; PLONK_LEAF_W_ELEMS * 8];
            for (i, v) in leaf.iter().enumerate() {
                buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
            }
            (idx, hash_leaf(&buf))
        })
        .collect();
    if !verify_pruned(p.tree0_h(), &proof.rt_w, &t0_w_pairs, &proof.t0_w_sibs) {
        return Err("Outer WHIR Tree_w pruned Merkle proof failed".into());
    }
    let t0_p_pairs: Vec<(usize, [u8; 32])> = q0_u
        .iter()
        .zip(proof.t0_p_leaves.iter())
        .map(|(&idx, leaf)| {
            let mut buf = [0u8; PLONK_LEAF_PRE_ELEMS * 8];
            for (i, v) in leaf.iter().enumerate() {
                buf[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
            }
            (idx, hash_leaf(&buf))
        })
        .collect();
    if !verify_pruned(p.tree0_h(), rt_pre, &t0_p_pairs, &proof.t0_p_sibs) {
        return Err("Outer WHIR Tree_pre pruned Merkle proof failed".into());
    }

    let scale_pre = beta_pre
        .mul(EF::ONE.sub(alphas_0[3]))
        .mul(EF::ONE.sub(alphas_0[4]));
    whir_claim = whir_claim.add(gamma_0.mul(proof.y_ood_0));
    let mut gpow = gamma_0.square();
    for (j, &idx) in q0_u.iter().enumerate() {
        let fw_fold = fold_leaf_base(&proof.t0_w_leaves[j], idx, p.log_n_w(), &alphas_0);
        let fp_fold = fold_leaf_base(&proof.t0_p_leaves[j], idx, p.log_n_pre(), &alphas_0[0..p.k_pre]);
        let comb = fw_fold.add(scale_pre.mul(fp_fold));
        whir_claim = whir_claim.add(gpow.mul(comb));
        gpow = gpow.mul(gamma_0);
    }

    // 6. WHIR Round 1 (`K1 = 4`)
    let mut alphas_1 = [EF::ZERO; PLONK_K1];
    for s in 0..PLONK_K1 {
        let send = &proof.r1_sc[s];
        tr.observe_efs(send);
        if s == 0 && cfg.fold_pow[1] > 0 && !tr.verify_pow(cfg.fold_pow[1], proof.r1_pow) {
            return Err("Outer WHIR Round 1 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_1[s] = a;
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    tr.observe_bytes(&proof.rt2);
    let z_ood_1 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_1);
    if cfg.query_pow[1] > 0 && !tr.verify_pow(cfg.query_pow[1], proof.q1_pow) {
        return Err("Outer WHIR Round 1 query PoW failed".into());
    }
    let mut q1_u = tr.squeeze_queries(p.q1, ((1u32 << p.tree1_h()) - 1) as u32);
    q1_u.sort_unstable();
    q1_u.dedup();
    let gamma_1 = tr.squeeze_ef();

    if proof.t1_leaves.len() != q1_u.len() {
        return Err("Outer WHIR Tree1 leaf count mismatch".into());
    }
    let t1_pairs: Vec<(usize, [u8; 32])> = q1_u
        .iter()
        .zip(proof.t1_leaves.iter())
        .map(|(&idx, leaf)| {
            let mut buf = [0u8; PLONK_LEAF1_ELEMS * 24];
            for (i, e) in leaf.iter().enumerate() {
                buf[24 * i..24 * i + 24].copy_from_slice(&e.to_le_bytes());
            }
            (idx, hash_leaf(&buf))
        })
        .collect();
    if !verify_pruned(p.tree1_h(), &proof.rt1, &t1_pairs, &proof.t1_sibs) {
        return Err("Outer WHIR Tree1 pruned Merkle proof failed".into());
    }

    whir_claim = whir_claim.add(gamma_1.mul(proof.y_ood_1));
    let mut gpow1 = gamma_1.square();
    for (j, &idx) in q1_u.iter().enumerate() {
        let fv = fold_leaf_ef(&proof.t1_leaves[j], idx, p.log_n1(), &alphas_1);
        whir_claim = whir_claim.add(gpow1.mul(fv));
        gpow1 = gpow1.mul(gamma_1);
    }

    // 7. WHIR Round 2 (`K2 = 4`) + `a_final` (`2^{m_final}` EFs) + Final SC (`m_final` rounds)
    let mut alphas_2 = [EF::ZERO; PLONK_K2];
    for s in 0..PLONK_K2 {
        let send = &proof.r2_sc[s];
        tr.observe_efs(send);
        if s == 0 && cfg.fold_pow[2] > 0 && !tr.verify_pow(cfg.fold_pow[2], proof.r2_pow) {
            return Err("Outer WHIR Round 2 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_2[s] = a;
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    tr.observe_efs(&proof.a_final);

    let mut alphas_fin = vec![EF::ZERO; p.m_final()];
    for s in 0..p.m_final() {
        let send = &proof.fin_sc[s];
        tr.observe_efs(send);
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_fin[s] = a;
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    if cfg.query_pow[2] > 0 && !tr.verify_pow(cfg.query_pow[2], proof.q2_pow) {
        return Err("Outer WHIR Round 2 query PoW failed".into());
    }
    let mut q2_u = tr.squeeze_queries(p.q2, ((1u32 << p.tree2_h()) - 1) as u32);
    q2_u.sort_unstable();
    q2_u.dedup();

    if proof.t2_leaves.len() != q2_u.len() {
        return Err("Outer WHIR Tree2 leaf count mismatch".into());
    }
    let t2_pairs: Vec<(usize, [u8; 32])> = q2_u
        .iter()
        .zip(proof.t2_leaves.iter())
        .map(|(&idx, leaf)| {
            let mut buf = [0u8; PLONK_LEAF2_ELEMS * 24];
            for (i, e) in leaf.iter().enumerate() {
                buf[24 * i..24 * i + 24].copy_from_slice(&e.to_le_bytes());
            }
            (idx, hash_leaf(&buf))
        })
        .collect();
    if !verify_pruned(p.tree2_h(), &proof.rt2, &t2_pairs, &proof.t2_sibs) {
        return Err("Outer WHIR Tree2 pruned Merkle proof failed".into());
    }

    let w_t2 = F::two_adic_generator(p.tree2_h());
    for (j, &idx) in q2_u.iter().enumerate() {
        let fv = fold_leaf_ef(&proof.t2_leaves[j], idx, p.log_n2(), &alphas_2);
        let u_j = w_t2.pow(idx as u64);
        if fv != eval_poly_at_base(&proof.a_final, u_j) {
            return Err(format!("Outer WHIR Tree2 fold != a_final(u_j) at query {}", j));
        }
    }

    // 8. Terminal WHIR Check: `w_final * a_final(alphas_fin) == whir_claim`
    let mut z_full = Vec::with_capacity(p.m_w());
    z_full.extend_from_slice(&alphas_0);
    z_full.extend_from_slice(&alphas_1);
    z_full.extend_from_slice(&alphas_2);
    z_full.extend_from_slice(&alphas_fin);

    let w0_eval = eval_w0_plonk(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    let mut w_final = w0_eval;

    let z_suf_0 = &z_full[p.k_w..];
    w_final = w_final.add(gamma_0.mul(eval_eq(&pow_vec_ef(z_ood_0, p.m1()), z_suf_0)));
    let w_t0 = F::two_adic_generator(p.tree0_h());
    let mut gp0 = gamma_0.square();
    for &idx in &q0_u {
        let u_j = w_t0.pow(idx as u64);
        w_final = w_final.add(gp0.mul(eval_eq(&pow_vec_base(u_j, p.m1()), z_suf_0)));
        gp0 = gp0.mul(gamma_0);
    }

    let z_suf_1 = &z_full[p.k_w + p.k1..];
    w_final = w_final.add(gamma_1.mul(eval_eq(&pow_vec_ef(z_ood_1, p.m2()), z_suf_1)));
    let w_t1 = F::two_adic_generator(p.tree1_h());
    let mut gp1 = gamma_1.square();
    for &idx in &q1_u {
        let u_j = w_t1.pow(idx as u64);
        w_final = w_final.add(gp1.mul(eval_eq(&pow_vec_base(u_j, p.m2()), z_suf_1)));
        gp1 = gp1.mul(gamma_1);
    }

    let f_final = eval_mono_mle(&proof.a_final, &alphas_fin);
    if w_final.mul(f_final) != whir_claim {
        return Err("Outer WHIR terminal check w_final * f_final != whir_claim failed".into());
    }

    Ok(OuterPlonkVerifyTrace {
        st_gkr_init,
        st_after_gkr,
        gamma_lu: gkr_v.gamma_lu,
        beta_lu: gkr_v.beta_lu,
        gamma_air,
        beta_air,
        lam_air,
        r_leaf,
        gkr_final_claim: gkr_v.final_claim,
        alpha_air,
        alpha_lu,
        tau_zc,
        r_zc,
        row_lo9,
        air_eval,
        p_leaf_eval,
        q_leaf_eval,
        zc_combined_eval,
        beta_sh,
        r_sh,
        gamma_col,
        eta,
        beta_pre,
        q0_u,
        q1_u,
        q2_u,
        w0_eval,
        w_final,
        f_final,
        whir_claim_final: whir_claim,
    })
}

// ========================================================================= Tests

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_rv32im::{load_guest_instance, prove_inner_rv32, InnerWhirConfig, ProofDefect};
    use crate::l1_plonk_l0a::build_l0a_plonk_trace;
    use crate::rv32im_air::InnerProfile;

    #[test]
    fn test_outer_whir_plonk_l0a_fib_roundtrip_and_12_defects() {
        let inner_cfg = InnerWhirConfig::dev_pow8(InnerProfile::L0A_M16);
        let (_elf, _exec, stmt, tr) = load_guest_instance("fib", Some(InnerProfile::L0A_M16));
        let inner_proof = prove_inner_rv32(&tr, &stmt, 0xCAFE, &inner_cfg, ProofDefect::None);
        let (l1_trace, _bd) = build_l0a_plonk_trace(&inner_proof, &stmt, &inner_cfg).unwrap();
        let pub_stmt_bytes = pub_stmt_16_to_bytes(&l1_trace.pub_words);

        let outer_cfg = OuterPlonkConfig::DEV_POW8;
        let (proof, stats) = prove_outer_plonk(&l1_trace, outer_cfg).expect("prove_outer_plonk");
        let bd = &stats.breakdown;
        println!(
            "[OuterPlonk fib dev8] total={} B ({:.2} KB) | gkr4={} zc={} sh={} whir={} | w=({}+{}) pre=({}+{}) t1=({}+{}) t2=({}+{}) | sibs={:?} | rt_pre={} | prove={:.2}s (pre={:.2}s w={:.2}s gkr={:.2}s zc={:.2}s sh={:.2}s whir={:.2}s)",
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
            stats.ms_total / 1000.0,
            stats.ms_tree_pre / 1000.0,
            stats.ms_tree_w / 1000.0,
            stats.ms_gkr4 / 1000.0,
            stats.ms_zc / 1000.0,
            stats.ms_sh / 1000.0,
            stats.ms_whir / 1000.0,
        );

        // 1. Binary codec exact roundtrip
        let raw = proof.to_bytes(&outer_cfg);
        assert_eq!(raw.len(), bd.total_bytes);
        let decoded = OuterPlonkProof::from_bytes(&raw, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
            .expect("from_bytes");
        assert_eq!(decoded, proof);

        // 2. Independent verification PASS
        let tv = Instant::now();
        let _vtr = verify_outer_plonk(&proof, &stats.rt_pre, &pub_stmt_bytes, &outer_cfg)
            .expect("verify_outer_plonk");
        println!("[OuterPlonk fib dev8] verify={:.2}ms PASS!", tv.elapsed().as_secs_f64() * 1000.0);

        // 3. 12 distinct adversarial defect rejections!
        let cases: Vec<(&str, Box<dyn Fn(&mut OuterPlonkProof, &mut [u8; 32], &mut [u8; 128])>)> = vec![
            ("bad_rt_pre", Box::new(|_, rp, _| rp[0] ^= 1)),
            ("bad_rt_w", Box::new(|p, _, _| p.rt_w[0] ^= 1)),
            ("bad_pub_stmt", Box::new(|_, _, ps| ps[0] ^= 1)),
            ("bad_gkr4", Box::new(|p, _, _| p.gkr4_bytes[0] ^= 1)),
            ("bad_zc_poly", Box::new(|p, _, _| p.zc_polys[0][0] = p.zc_polys[0][0].add(EF::ONE))),
            ("bad_w_eval", Box::new(|p, _, _| p.w_eval[0] = p.w_eval[0].add(EF::ONE))),
            ("bad_p_eval", Box::new(|p, _, _| p.p_eval[0] = p.p_eval[0].add(EF::ONE))),
            ("bad_sigma_shift_pre", Box::new(|p, _, _| p.sigma_shift_pre = p.sigma_shift_pre.add(EF::ONE))),
            ("bad_t0_w_leaf", Box::new(|p, _, _| p.t0_w_leaves[0][0] = p.t0_w_leaves[0][0].add(F::ONE))),
            ("bad_t0_p_leaf", Box::new(|p, _, _| p.t0_p_leaves[0][0] = p.t0_p_leaves[0][0].add(F::ONE))),
            ("bad_t1_leaf", Box::new(|p, _, _| p.t1_leaves[0][0] = p.t1_leaves[0][0].add(EF::ONE))),
            ("bad_t2_leaf", Box::new(|p, _, _| p.t2_leaves[0][0] = p.t2_leaves[0][0].add(EF::ONE))),
            ("bad_r0_pow", Box::new(|p, _, _| p.r0_pow = p.r0_pow.wrapping_add(1))),
            ("bad_y_ood_0", Box::new(|p, _, _| p.y_ood_0 = p.y_ood_0.add(EF::ONE))),
        ];
        for (name, mutator) in cases {
            let mut p2 = proof.clone();
            let mut rp2 = stats.rt_pre;
            let mut ps2 = pub_stmt_bytes;
            mutator(&mut p2, &mut rp2, &mut ps2);
            assert!(
                verify_outer_plonk(&p2, &rp2, &ps2, &outer_cfg).is_err(),
                "adversarial defect '{}' MUST be rejected!",
                name
            );
        }
        println!("[OuterPlonk] 14/14 adversarial defect rejections PASS!");
    }
}
