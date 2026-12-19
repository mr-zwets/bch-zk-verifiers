#![allow(dead_code)]
//! On-Chain `L2` Outer Non-ZK `M0 = 21` (`32,768 × 64`, `N_NEXT = 32`, `DEG_ZC = 9`)
//! `SHA256-WHIR` + `4-ary GKR-LogUp` Prover, Independent Verifier, and Parity Exporter.
//!
//! Locked Parameters (`whir_bits.py` `multifold_conservative = True` → **`129.89 b`** outer):
//! - `LOG_ROWS = 15`, `N_COLS = 64`, `N_NEXT = 32`, `DEG_ZC = 9`, `BOOT_BLOCKS = 128` (`N_ROM = 1,408`)
//! - `M0 = 21`, `LB0 = 9` (`LOG_N0 = 30`), `K = [5, 4, 4]`, `ds = [2, 1]`, `Q = [24, 18, 14]`, `m_fin = 8` (`256` EFs = `6,144 B`)
//! - `H = [25, 24, 23]`, pruned SHA-256 Merkle trees (`0 B` leaf salts)
//! - Prod PoW: `fp = [27, 26, 28]`, `qp = [28, 28, 28]` (1 fold PoW per round at `s == 0`, 1 query PoW per round)
//! - Peak RSS `<= 3.0 GiB` via coset-batched FFT + early `drop(tree0)` / `drop(tree1)`.

use std::time::Instant;

use crate::dm_gl16::Digest5;
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::{build_eq_table, eval_eq};
use crate::inner_rv32im::{eval_mono_mle, eval_poly_at_base, eval_poly_ef, pow_vec_base, pow_vec_ef};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::outer_gkr4::{
    bridge_gkr4_to_reccpu_chals, outer_gkr4_geom, peek_outer_gkr4_chals, prove_outer_gkr4,
    verify_outer_gkr4, OUTER_PUB_STMT_BYTES,
};
use crate::reccpu_air::{
    build_reccpu_gkr_leaves, eval_reccpu_combined, eval_reccpu_leaf, eval_reccpu_air,
};
use crate::reccpu_isa::{RecCpuProfile, RecCpuTrace, DEG_ZC, LOG_COLS, LOG_NEXT, N_COLS, N_NEXT};
use crate::rv32im_air::{build_shift_t_table, eval_shift_t, shift_row};
use crate::sha256::{hex_encode, Transcript};

pub const OUTER_LOG_ROWS: usize = 15;
pub const OUTER_N_ROWS: usize = 1usize << OUTER_LOG_ROWS; // 32,768
pub const OUTER_BOOT_BLOCKS: usize = 128;

pub const M0: usize = OUTER_LOG_ROWS + LOG_COLS; // 21
pub const LB0: usize = 9;
pub const LOG_N0: usize = M0 + LB0; // 30

pub const K0: usize = 5;
pub const K1: usize = 4;
pub const K2: usize = 4;
pub const DS0: usize = 2;
pub const DS1: usize = 1;

pub const M1: usize = M0 - K0; // 16
pub const M2: usize = M1 - K1; // 12
pub const M_FINAL: usize = M2 - K2; // 8
pub const FINAL_LEN: usize = 1usize << M_FINAL; // 256 EFs = 6,144 B

pub const LOG_N1: usize = LOG_N0 - DS0; // 28
pub const LOG_N2: usize = LOG_N1 - DS1; // 27
pub const TREE0_H: usize = LOG_N0 - K0; // 25
pub const TREE1_H: usize = LOG_N1 - K1; // 24
pub const TREE2_H: usize = LOG_N2 - K2; // 23

pub const LEAF0_ELEMS: usize = 1usize << K0; // 32 base F (256 B)
pub const LEAF1_ELEMS: usize = 1usize << K1; // 16 EF     (384 B)
pub const LEAF2_ELEMS: usize = 1usize << K2; // 16 EF     (384 B)

pub const Q0: usize = 24;
pub const Q1: usize = 18;
pub const Q2: usize = 14;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct OuterWhirConfig {
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl OuterWhirConfig {
    /// Production 128-bit outer WHIR config (`129.89 b` conservative Johnson!).
    pub const PROD_128: Self = Self {
        fold_pow: [27, 26, 28],
        query_pow: [28, 28, 28],
    };

    /// Fast dev/test config (`--pow dev8`).
    pub const DEV_POW8: Self = Self {
        fold_pow: [8, 8, 8],
        query_pow: [8, 8, 8],
    };

    pub fn uniform_pow(bits: u32) -> Self {
        Self {
            fold_pow: [bits, bits, bits],
            query_pow: [bits, bits, bits],
        }
    }

    /// Exact 32-byte domain header absorbed before `rt0` (binds all WHIR geometry + PoW bits).
    pub fn domain_header(&self) -> [u8; 32] {
        let mut h = [0u8; 32];
        h[0..10].copy_from_slice(b"reccpu-l2\x01");
        h[10] = M0 as u8;
        h[11] = LB0 as u8;
        h[12] = K0 as u8;
        h[13] = K1 as u8;
        h[14] = K2 as u8;
        h[15] = DS0 as u8;
        h[16] = DS1 as u8;
        h[17] = Q0 as u8;
        h[18] = Q1 as u8;
        h[19] = Q2 as u8;
        h[20] = M_FINAL as u8;
        h[21] = N_COLS as u8;
        h[22] = N_NEXT as u8;
        h[23] = DEG_ZC as u8;
        h[24] = self.fold_pow[0] as u8;
        h[25] = self.fold_pow[1] as u8;
        h[26] = self.fold_pow[2] as u8;
        h[27] = self.query_pow[0] as u8;
        h[28] = self.query_pow[1] as u8;
        h[29] = self.query_pow[2] as u8;
        h[30] = OUTER_LOG_ROWS as u8;
        h[31] = OUTER_BOOT_BLOCKS as u8;
        h
    }
}

// ========================================================================= Math & Fold Helpers

/// Exact degree-9 Newton interpolation on `t = 0..=9` -> monomial coeffs `[c0..=c9]`.
pub fn interpolate_deg9(ys: &[EF; DEG_ZC + 1]) -> [EF; DEG_ZC + 1] {
    const N: usize = DEG_ZC + 1;
    let mut dd = *ys;
    for j in 1..N {
        let inv_j = F(j as u64).inv();
        for i in (j..N).rev() {
            dd[i] = dd[i].sub(dd[i - 1]).scale(inv_j);
        }
    }
    let mut coeffs = [EF::ZERO; N];
    let mut basis = [F::ZERO; N];
    basis[0] = F::ONE;
    for k in 0..N {
        for d in 0..=k {
            coeffs[d] = coeffs[d].add(dd[k].scale(basis[d]));
        }
        if k + 1 < N {
            let neg_k = F::ZERO.sub(F(k as u64));
            for d in (1..=(k + 1)).rev() {
                basis[d] = basis[d - 1].add(basis[d].mul(neg_k));
            }
            basis[0] = basis[0].mul(neg_k);
        }
    }
    coeffs
}

/// Non-ZK `M0 = log_rows + 6`, `N_NEXT = 32` analytic WHIR initial weight `w0(z)`.
pub fn eval_w0_reccpu(
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let log_rows = r_zc.len();
    debug_assert_eq!(z.len(), log_rows + LOG_COLS);
    let z_row = &z[0..log_rows];
    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..LOG_COLS {
        let zb = z[log_rows + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }
    let mut col_w_beta = EF::ONE.sub(z[log_rows + LOG_COLS - 1]); // (1 - z[log_rows + 5]) gates cols 0..32!
    let mut bp = beta_sh;
    for b in 0..LOG_NEXT {
        let zb = z[log_rows + b];
        col_w_beta = col_w_beta.mul(EF::ONE.sub(zb).add(bp.mul(zb)));
        bp = bp.square();
    }
    eval_eq(r_zc, z_row)
        .mul(col_w_gamma)
        .add(eta.mul(eval_eq(r_sh, z_row).mul(col_w_beta)))
}

fn fold_leaf_base_k5(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas0: &[EF; K0]) -> EF {
    let w_n0_inv = F::two_adic_generator(LOG_N0).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);
    let w5_inv = F::two_adic_generator(K0).inv();
    let half_a0 = alphas0[0].scale(F(INV_2).mul(y_base_inv));
    let mut cur = [EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w5_inv.pow(bitrev(m, K0 - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();
    for s in 1..K0 {
        let pairs = 1usize << (K0 - 1 - s);
        let w_inv = F::two_adic_generator(K0 - s).inv();
        let half_as = alphas0[s].scale(F(INV_2).mul(y_base_inv));
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K0 - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

fn fold_leaf_ef(leaf: &[EF], leaf_idx: usize, alphas: &[EF], log_n: usize) -> EF {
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

// ========================================================================= Low-RSS Coset-Streaming Merkle Builders

/// Build Tree 0 (`H0 = 25`, `2^25` leaves) with bounded scratch memory (`~16 MiB`/thread):
/// processes cosets in batches of `n_threads` so we NEVER hold two `1 GiB` leaf arrays at once!
fn build_tree0_streaming(f0_mono: &[F]) -> MerkleTree {
    let n_cosets = 1usize << LB0; // 512
    let coset_len = 1usize << M0; // 2^21
    let q_per_coset = 1usize << (M0 - K0); // 65,536
    let tw = precompute_twiddles(M0);
    let w_n0 = F::two_adic_generator(LOG_N0);
    let bitrevs: [usize; LEAF0_ELEMS] = std::array::from_fn(|pos| bitrev(pos, K0));

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(16);

    let mut leaf_hashes = vec![[0u8; 32]; 1usize << TREE0_H];

    // Process `n_threads` cosets per batch so peak scratch is `n_threads * (16 MiB buf + 2 MiB hashes)`.
    let mut batch_start = 0usize;
    while batch_start < n_cosets {
        let batch_end = (batch_start + n_threads).min(n_cosets);
        let batch_res: Vec<(usize, Vec<[u8; 32]>)> = std::thread::scope(|s| {
            let mut hs = Vec::with_capacity(batch_end - batch_start);
            for k in batch_start..batch_end {
                let tw_ref = &tw;
                let br_ref = &bitrevs;
                hs.push(s.spawn(move || {
                    let mut buf = vec![F::ZERO; coset_len];
                    let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8];
                    let shift = w_n0.pow(k as u64);
                    eval_coset_base(f0_mono, M0, shift, tw_ref, &mut buf);
                    let mut hashes_k = vec![[0u8; 32]; q_per_coset];
                    for q in 0..q_per_coset {
                        for pos in 0..LEAF0_ELEMS {
                            let v = buf[q + (br_ref[pos] << (M0 - K0))];
                            leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        hashes_k[q] = hash_leaf(&leaf_bytes);
                    }
                    (k, hashes_k)
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (k, hashes_k) in batch_res {
            for q in 0..q_per_coset {
                leaf_hashes[(q << LB0) | k] = hashes_k[q];
            }
        }
        batch_start = batch_end;
    }

    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree0_leaf(f0_mono: &[F], leaf_idx: usize, tw: &[F]) -> [F; LEAF0_ELEMS] {
    let k = leaf_idx & ((1 << LB0) - 1);
    let q = leaf_idx >> LB0;
    let w_n0 = F::two_adic_generator(LOG_N0);
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0];
    eval_coset_base(f0_mono, M0, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0);
        vals[pos] = buf[q + (j << (M0 - K0))];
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

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(16);

    let mut leaf_hashes = vec![[0u8; 32]; 1usize << tree_h];
    // Batch up to 256 cosets per outer step so scratch stays tiny (<= 32 MiB)
    let cosets_per_batch = (n_threads * 16).min(n_cosets);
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

// ========================================================================= Proof Struct & Binary Codec

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterProof {
    pub rt0: [u8; 32],
    /// Exact `7,344 B` SHA-256 `4-ary GKR-LogUp` proof (`logLeaves = 15`).
    pub gkr4_bytes: Vec<u8>,
    /// 15 rounds of `[c0, c2..=c9]` (`DEG_ZC = 9`, `3,240 B`).
    pub zc_polys: [[EF; DEG_ZC]; OUTER_LOG_ROWS],
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    /// 15 rounds of `[c0, c2]` (`720 B`).
    pub sh_polys: [[EF; 2]; OUTER_LOG_ROWS],
    pub sigma_shift: EF,

    // WHIR Round 0 (K0 = 5, 1 fold PoW at s == 0)
    pub r0_sc: [[EF; 2]; K0],
    pub r0_pow: u64,
    pub rt1: [u8; 32],
    pub y_ood_0: EF,
    pub q0_pow: u64,

    // WHIR Round 1 (K1 = 4, 1 fold PoW at s == 0)
    pub r1_sc: [[EF; 2]; K1],
    pub r1_pow: u64,
    pub rt2: [u8; 32],
    pub y_ood_1: EF,
    pub q1_pow: u64,

    // WHIR Round 2 (K2 = 4, 1 fold PoW at s == 0) + Final Poly (256 EFs) + Final SC (8 rounds)
    pub r2_sc: [[EF; 2]; K2],
    pub r2_pow: u64,
    pub a_final: [EF; FINAL_LEN],
    pub fin_sc: [[EF; 2]; M_FINAL],
    pub q2_pow: u64,

    // Pruned Merkle Openings (sorted unique indices, 0 B leaf salts)
    pub t0_leaves: Vec<[F; LEAF0_ELEMS]>,
    pub t0_sibs: Vec<[u8; 32]>,
    pub t1_leaves: Vec<[EF; LEAF1_ELEMS]>,
    pub t1_sibs: Vec<[u8; 32]>,
    pub t2_leaves: Vec<[EF; LEAF2_ELEMS]>,
    pub t2_sibs: Vec<[u8; 32]>,
}

#[derive(Clone, Debug)]
pub struct OuterProofStats {
    pub total_bytes: usize,
    pub gkr4_bytes: usize,
    pub zc_sh_sc_bytes: usize,
    pub evals_bytes: usize,
    pub whir_sc_pow_bytes: usize,
    pub final_poly_bytes: usize,
    pub t0_bytes: usize,
    pub t1_bytes: usize,
    pub t2_bytes: usize,
    pub q0_unique: usize,
    pub q1_unique: usize,
    pub q2_unique: usize,
    pub sib0_count: usize,
    pub sib1_count: usize,
    pub sib2_count: usize,
    pub ms_tree0: f64,
    pub ms_gkr4: f64,
    pub ms_zc: f64,
    pub ms_sh: f64,
    pub ms_whir_r0: f64,
    pub ms_whir_r1: f64,
    pub ms_whir_r2_fin: f64,
    pub ms_total: f64,
}

/// All intermediate values needed for cross-language JS parity tests (`reccpu_air_spec.mjs` + `gkr4_cashvm.mjs`)!
#[derive(Clone, Debug)]
pub struct OuterVerifyParity {
    pub st_gkr_init: [u8; 32],
    pub st_after_gkr: [u8; 32],
    pub gamma_lu: EF,
    pub beta_lu: EF,
    pub gamma_air: EF,
    pub beta_air: EF,
    pub lam_gkr: EF,
    pub lam_air: EF,
    pub gkr_final_claim: EF,
    pub r_leaf: [EF; OUTER_LOG_ROWS],
    pub alpha_air: EF,
    pub alpha_lu: EF,
    pub tau_zc: [EF; OUTER_LOG_ROWS],
    pub r_zc: [EF; OUTER_LOG_ROWS],
    pub r_sh: [EF; OUTER_LOG_ROWS],
    pub air_v: EF,
    pub leaf_eq_comb: EF,
    pub zc_terminal: EF,
    pub rom_hash: Digest5,
}

impl OuterProof {
    pub fn to_bytes(&self, cfg: OuterWhirConfig) -> Vec<u8> {
        let mut out = Vec::with_capacity(96 * 1024);
        out.extend_from_slice(&self.rt0);
        out.extend_from_slice(&self.gkr4_bytes);
        for rd in &self.zc_polys {
            for e in rd {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        for e in &self.col_eval {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for e in &self.next_eval {
            out.extend_from_slice(&e.to_le_bytes());
        }
        for rd in &self.sh_polys {
            out.extend_from_slice(&rd[0].to_le_bytes());
            out.extend_from_slice(&rd[1].to_le_bytes());
        }
        out.extend_from_slice(&self.sigma_shift.to_le_bytes());

        for s in 0..K0 {
            out.extend_from_slice(&self.r0_sc[s][0].to_le_bytes());
            out.extend_from_slice(&self.r0_sc[s][1].to_le_bytes());
            if s == 0 && cfg.fold_pow[0] > 0 {
                out.extend_from_slice(&self.r0_pow.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.rt1);
        out.extend_from_slice(&self.y_ood_0.to_le_bytes());
        if cfg.query_pow[0] > 0 {
            out.extend_from_slice(&self.q0_pow.to_le_bytes());
        }

        for s in 0..K1 {
            out.extend_from_slice(&self.r1_sc[s][0].to_le_bytes());
            out.extend_from_slice(&self.r1_sc[s][1].to_le_bytes());
            if s == 0 && cfg.fold_pow[1] > 0 {
                out.extend_from_slice(&self.r1_pow.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.rt2);
        out.extend_from_slice(&self.y_ood_1.to_le_bytes());
        if cfg.query_pow[1] > 0 {
            out.extend_from_slice(&self.q1_pow.to_le_bytes());
        }

        for s in 0..K2 {
            out.extend_from_slice(&self.r2_sc[s][0].to_le_bytes());
            out.extend_from_slice(&self.r2_sc[s][1].to_le_bytes());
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

        for leaf in &self.t0_leaves {
            for v in leaf {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t0_sibs.len() as u16).to_le_bytes());
        for s in &self.t0_sibs {
            out.extend_from_slice(s);
        }

        for leaf in &self.t1_leaves {
            for e in leaf {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t1_sibs.len() as u16).to_le_bytes());
        for s in &self.t1_sibs {
            out.extend_from_slice(s);
        }

        for leaf in &self.t2_leaves {
            for e in leaf {
                out.extend_from_slice(&e.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.t2_sibs.len() as u16).to_le_bytes());
        for s in &self.t2_sibs {
            out.extend_from_slice(s);
        }
        out
    }

    pub fn from_bytes(
        data: &[u8],
        pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
        cfg: OuterWhirConfig,
    ) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            if *pos + n > data.len() {
                return Err(format!("OuterProof truncated at {} (need {})", *pos, n));
            }
            let s = &data[*pos..*pos + n];
            *pos += n;
            Ok(s)
        };
        let take_ef = |pos: &mut usize| -> Result<EF, String> {
            EF::from_le_bytes_checked(take(pos, 24)?)
                .ok_or_else(|| "non-canonical EF in OuterProof".to_string())
        };
        let take_f = |pos: &mut usize| -> Result<F, String> {
            F::from_le_bytes_checked(take(pos, 8)?)
                .ok_or_else(|| "non-canonical F in OuterProof".to_string())
        };
        let take_u64 = |pos: &mut usize| -> Result<u64, String> {
            Ok(u64::from_le_bytes(take(pos, 8)?.try_into().unwrap()))
        };
        let take_u16 = |pos: &mut usize| -> Result<u16, String> {
            Ok(u16::from_le_bytes(take(pos, 2)?.try_into().unwrap()))
        };
        let take_32 = |pos: &mut usize| -> Result<[u8; 32], String> {
            Ok(take(pos, 32)?.try_into().unwrap())
        };

        let mut tr = Transcript::new(&cfg.domain_header());
        let rt0 = take_32(&mut pos)?;
        tr.observe_bytes(&rt0);
        let st_gkr_init = tr.st;

        let gkr_len = outer_gkr4_geom(OUTER_LOG_ROWS).proof_bytes;
        let gkr4_bytes = take(&mut pos, gkr_len)?.to_vec();
        let gkr_res = verify_outer_gkr4(OUTER_LOG_ROWS, &gkr4_bytes, pub_stmt_bytes, &st_gkr_init)?;
        tr.st = gkr_res.st_final;

        let _alpha_air = tr.squeeze_ef();
        let _alpha_lu = tr.squeeze_ef();
        for _ in 0..OUTER_LOG_ROWS {
            let _ = tr.squeeze_ef();
        }
        let mut zc_polys = [[EF::ZERO; DEG_ZC]; OUTER_LOG_ROWS];
        for rd in &mut zc_polys {
            let start = pos;
            for e in rd.iter_mut() {
                *e = take_ef(&mut pos)?;
            }
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let out_start = pos;
        let mut col_eval = [EF::ZERO; N_COLS];
        for e in &mut col_eval {
            *e = take_ef(&mut pos)?;
        }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for e in &mut next_eval {
            *e = take_ef(&mut pos)?;
        }
        tr.observe_bytes(&data[out_start..pos]);

        let _beta_sh = tr.squeeze_ef();
        let mut sh_polys = [[EF::ZERO; 2]; OUTER_LOG_ROWS];
        for rd in &mut sh_polys {
            let start = pos;
            rd[0] = take_ef(&mut pos)?;
            rd[1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let ss_start = pos;
        let sigma_shift = take_ef(&mut pos)?;
        tr.observe_bytes(&data[ss_start..pos]);

        let _gamma_col = tr.squeeze_ef();
        let _eta = tr.squeeze_ef();

        let mut r0_sc = [[EF::ZERO; 2]; K0];
        let mut r0_pow = 0u64;
        for s in 0..K0 {
            let start = pos;
            r0_sc[s][0] = take_ef(&mut pos)?;
            r0_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[0] > 0 {
                r0_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r0_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let rt1 = take_32(&mut pos)?;
        tr.observe_bytes(&rt1);
        let _z_ood_0 = tr.squeeze_ef();
        let y_ood_0 = take_ef(&mut pos)?;
        tr.observe_ef(y_ood_0);
        let q0_pow = if cfg.query_pow[0] > 0 {
            let n = take_u64(&mut pos)?;
            tr.advance_pow_unchecked(n);
            n
        } else {
            0
        };
        let mut q0_u = tr.squeeze_queries(Q0, ((1u32 << TREE0_H) - 1) as u32);
        q0_u.sort_unstable();
        q0_u.dedup();
        let _gamma_0 = tr.squeeze_ef();

        let mut r1_sc = [[EF::ZERO; 2]; K1];
        let mut r1_pow = 0u64;
        for s in 0..K1 {
            let start = pos;
            r1_sc[s][0] = take_ef(&mut pos)?;
            r1_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[1] > 0 {
                r1_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r1_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let rt2 = take_32(&mut pos)?;
        tr.observe_bytes(&rt2);
        let _z_ood_1 = tr.squeeze_ef();
        let y_ood_1 = take_ef(&mut pos)?;
        tr.observe_ef(y_ood_1);
        let q1_pow = if cfg.query_pow[1] > 0 {
            let n = take_u64(&mut pos)?;
            tr.advance_pow_unchecked(n);
            n
        } else {
            0
        };
        let mut q1_u = tr.squeeze_queries(Q1, ((1u32 << TREE1_H) - 1) as u32);
        q1_u.sort_unstable();
        q1_u.dedup();
        let _gamma_1 = tr.squeeze_ef();

        let mut r2_sc = [[EF::ZERO; 2]; K2];
        let mut r2_pow = 0u64;
        for s in 0..K2 {
            let start = pos;
            r2_sc[s][0] = take_ef(&mut pos)?;
            r2_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if s == 0 && cfg.fold_pow[2] > 0 {
                r2_pow = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r2_pow);
            }
            let _ = tr.squeeze_ef();
        }
        let af_start = pos;
        let mut a_final = [EF::ZERO; FINAL_LEN];
        for e in &mut a_final {
            *e = take_ef(&mut pos)?;
        }
        tr.observe_bytes(&data[af_start..pos]);
        let mut fin_sc = [[EF::ZERO; 2]; M_FINAL];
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
        let mut q2_u = tr.squeeze_queries(Q2, ((1u32 << TREE2_H) - 1) as u32);
        q2_u.sort_unstable();
        q2_u.dedup();

        let mut t0_leaves = Vec::with_capacity(q0_u.len());
        for _ in 0..q0_u.len() {
            let mut leaf = [F::ZERO; LEAF0_ELEMS];
            for v in &mut leaf {
                *v = take_f(&mut pos)?;
            }
            t0_leaves.push(leaf);
        }
        let sib0_n = take_u16(&mut pos)? as usize;
        let mut t0_sibs = Vec::with_capacity(sib0_n);
        for _ in 0..sib0_n {
            t0_sibs.push(take_32(&mut pos)?);
        }

        let mut t1_leaves = Vec::with_capacity(q1_u.len());
        for _ in 0..q1_u.len() {
            let mut leaf = [EF::ZERO; LEAF1_ELEMS];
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
            let mut leaf = [EF::ZERO; LEAF2_ELEMS];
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
            return Err(format!("OuterProof trailing bytes: {}", data.len() - pos));
        }

        Ok(Self {
            rt0,
            gkr4_bytes,
            zc_polys,
            col_eval,
            next_eval,
            sh_polys,
            sigma_shift,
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
            t0_leaves,
            t0_sibs,
            t1_leaves,
            t1_sibs,
            t2_leaves,
            t2_sibs,
        })
    }
}

// ========================================================================= Parallel Deg-2 Fold Helper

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

// ========================================================================= Outer M0 = 21 SHA256-WHIR + GKR4 Prover

pub fn prove_outer_whir(
    trace: &RecCpuTrace,
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    cfg: OuterWhirConfig,
) -> Result<(OuterProof, OuterProofStats), String> {
    if trace.profile != RecCpuProfile::L2_32K {
        return Err(format!(
            "outer_whir requires L2_32K profile, got {}",
            trace.profile.name
        ));
    }
    let t_total = Instant::now();

    // 0. Commit f0_evals (2^21 base F) -> Tree 0 (H0 = 25, streaming)
    let t0 = Instant::now();
    let f0_evals = trace.to_f0_evals();
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0);
    let tree0 = build_tree0_streaming(&f0_mono);
    let rt0 = tree0.root();
    let ms_tree0 = t0.elapsed().as_secs_f64() * 1000.0;

    // 1. Transcript init + Outer SHA-256 4-ary GKR-LogUp (`7,344 B`)
    let t_gkr = Instant::now();
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&rt0);
    let st_gkr_init = tr.st;

    let (gamma_lu, beta_lu) = peek_outer_gkr4_chals(&st_gkr_init, pub_stmt_bytes);
    let (gamma_air, beta_air) = bridge_gkr4_to_reccpu_chals(gamma_lu, beta_lu);
    let (p_raw, q_raw) = build_reccpu_gkr_leaves(trace, gamma_air, beta_air);
    let p_gkr: Vec<EF> = p_raw.iter().map(|v| v.neg()).collect();

    let gkr_res = prove_outer_gkr4(OUTER_LOG_ROWS, &p_gkr, &q_raw, pub_stmt_bytes, &st_gkr_init)?;
    let gkr4_bytes = gkr_res.proof_bytes;
    let r_leaf: [EF; OUTER_LOG_ROWS] = gkr_res.r_leaf.try_into().unwrap();
    let lam_air = gkr_res.lam_final.neg();
    tr.st = gkr_res.st_final;
    let ms_gkr4 = t_gkr.elapsed().as_secs_f64() * 1000.0;

    // 2. 15-Round Deg-9 Zerocheck (AIR + GKR4 Leaf)
    let t_zc = Instant::now();
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = [EF::ZERO; OUTER_LOG_ROWS];
    for t in &mut tau_zc {
        *t = tr.squeeze_ef();
    }

    let mut cur_tbl: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..OUTER_N_ROWS).map(|r| EF::from_base(trace.rows[r][c])).collect())
        .collect();
    let mut nxt_tbl: Vec<Vec<EF>> = (0..N_NEXT)
        .map(|c| {
            (0..OUTER_N_ROWS)
                .map(|r| EF::from_base(trace.rows[shift_row(r, OUTER_N_ROWS)][c]))
                .collect()
        })
        .collect();
    let mut eq_tau_tbl = build_eq_table(&tau_zc);
    let mut eq_leaf_tbl = build_eq_table(&r_leaf);

    let mut r_zc = [EF::ZERO; OUTER_LOG_ROWS];
    let mut zc_polys = [[EF::ZERO; DEG_ZC]; OUTER_LOG_ROWS];
    let mut zc_claim = alpha_lu.mul(gkr_res.final_claim.neg());

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(16);

    for round in 0..OUTER_LOG_ROWS {
        let half = 1usize << (OUTER_LOG_ROWS - 1 - round);
        let rem_bits = OUTER_LOG_ROWS - 1 - round;
        let eval_range = |b_start: usize, b_end: usize| -> [EF; DEG_ZC + 1] {
            let mut ys = [EF::ZERO; DEG_ZC + 1];
            let mut x_pt = [EF::ZERO; OUTER_LOG_ROWS];
            for k in 0..round {
                x_pt[k] = r_zc[k];
            }
            let mut cur_col = [EF::ZERO; N_COLS];
            let mut d_col = [EF::ZERO; N_COLS];
            let mut cur_nxt = [EF::ZERO; N_NEXT];
            let mut d_nxt = [EF::ZERO; N_NEXT];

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
                for c in 0..N_COLS {
                    let v0 = cur_tbl[c][i0];
                    cur_col[c] = v0;
                    d_col[c] = cur_tbl[c][i1].sub(v0);
                }
                for c in 0..N_NEXT {
                    let v0 = nxt_tbl[c][i0];
                    cur_nxt[c] = v0;
                    d_nxt[c] = nxt_tbl[c][i1].sub(v0);
                }

                for t in 0..=DEG_ZC {
                    x_pt[round] = EF::from_base(F(t as u64));
                    let air_v = eval_reccpu_air(
                        &x_pt,
                        &cur_col,
                        &cur_nxt,
                        &trace.rom_hash,
                        alpha_air,
                        OUTER_BOOT_BLOCKS,
                    );
                    let leaf = eval_reccpu_leaf(
                        &x_pt,
                        &cur_col,
                        gamma_air,
                        beta_air,
                        lam_air,
                        OUTER_BOOT_BLOCKS,
                    );
                    let term = cur_et
                        .mul(air_v)
                        .add(alpha_lu.mul(cur_el.mul(leaf.leaf_comb)));
                    ys[t] = ys[t].add(term);

                    if t < DEG_ZC {
                        cur_et = cur_et.add(d_et);
                        cur_el = cur_el.add(d_el);
                        for c in 0..N_COLS {
                            cur_col[c] = cur_col[c].add(d_col[c]);
                        }
                        for c in 0..N_NEXT {
                            cur_nxt[c] = cur_nxt[c].add(d_nxt[c]);
                        }
                    }
                }
            }
            ys
        };

        let ys = if half >= 64 {
            let chunk = (half + n_threads - 1) / n_threads;
            let partials: Vec<[EF; DEG_ZC + 1]> = std::thread::scope(|s| {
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
            let mut sum = [EF::ZERO; DEG_ZC + 1];
            for p_ys in partials {
                for t in 0..=DEG_ZC {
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

        for c in 0..N_COLS {
            let mut nc = vec![EF::ZERO; half];
            for b in 0..half {
                let v0 = cur_tbl[c][2 * b];
                nc[b] = v0.add(ri.mul(cur_tbl[c][2 * b + 1].sub(v0)));
            }
            cur_tbl[c] = nc;
        }
        for c in 0..N_NEXT {
            let mut nn = vec![EF::ZERO; half];
            for b in 0..half {
                let v0 = nxt_tbl[c][2 * b];
                nn[b] = v0.add(ri.mul(nxt_tbl[c][2 * b + 1].sub(v0)));
            }
            nxt_tbl[c] = nn;
        }
    }

    let col_eval: [EF; N_COLS] = std::array::from_fn(|c| cur_tbl[c][0]);
    let next_eval: [EF; N_NEXT] = std::array::from_fn(|c| nxt_tbl[c][0]);
    {
        let mut both = Vec::with_capacity(N_COLS + N_NEXT);
        both.extend_from_slice(&col_eval);
        both.extend_from_slice(&next_eval);
        tr.observe_efs(&both);
    }
    let ms_zc = t_zc.elapsed().as_secs_f64() * 1000.0;

    // 3. 15-Round Deg-2 Shift Sumcheck
    let t_sh = Instant::now();
    let beta_sh = tr.squeeze_ef();
    let mut sh_f = vec![EF::ZERO; OUTER_N_ROWS];
    {
        let mut bpows = [EF::ONE; N_NEXT];
        for j in 1..N_NEXT {
            bpows[j] = bpows[j - 1].mul(beta_sh);
        }
        for r in 0..OUTER_N_ROWS {
            let mut acc = EF::ZERO;
            for j in 0..N_NEXT {
                acc = acc.add(bpows[j].scale(trace.rows[r][j]));
            }
            sh_f[r] = acc;
        }
    }
    let mut sh_t = build_shift_t_table(&r_zc);
    let mut sh_polys = [[EF::ZERO; 2]; OUTER_LOG_ROWS];
    let mut r_sh = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let (send, _, ri) = fold_deg2_step(&mut sh_f, &mut sh_t, &mut tr, 0);
        sh_polys[round] = send;
        r_sh[round] = ri;
    }
    let sigma_shift = sh_f[0];
    tr.observe_ef(sigma_shift);
    let ms_sh = t_sh.elapsed().as_secs_f64() * 1000.0;

    // 4. WHIR Initial Weight Table (`2^21` EFs = 48 MiB)
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let eq_r_zc = build_eq_table(&r_zc);
    let eq_r_sh = build_eq_table(&r_sh);
    let mut w_cur = vec![EF::ZERO; 1usize << M0];
    let mut gp = EF::ONE;
    let mut bp = EF::ONE;
    for c in 0..N_COLS {
        let base = c << OUTER_LOG_ROWS;
        for r in 0..OUTER_N_ROWS {
            let mut v = gp.mul(eq_r_zc[r]);
            if c < N_NEXT {
                v = v.add(eta.mul(bp.mul(eq_r_sh[r])));
            }
            w_cur[base | r] = v;
        }
        gp = gp.mul(gamma_col);
        if c < N_NEXT {
            bp = bp.mul(beta_sh);
        }
    }
    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();
    drop(f0_evals);

    // 5. WHIR Round 0 (`K0 = 5`, fold PoW at `s == 0`)
    let t_r0 = Instant::now();
    let mut r0_sc = [[EF::ZERO; 2]; K0];
    let mut r0_pow = 0u64;
    let mut alphas0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let pow_b = if s == 0 { cfg.fold_pow[0] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pow_b);
        r0_sc[s] = send;
        if s == 0 {
            r0_pow = nonce;
        }
        alphas0[s] = a;
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1);

    // Open Tree 0 FIRST and DROP tree0 BEFORE building Tree 1!
    // Wait: transcript needs `rt1` BEFORE squeezing `q0_u`, so we compute `rt1` via `tree1`?
    // Wait: let's check memory! `tree0` = 2 GiB, `tree1` = 1 GiB -> 3.0 GiB total if both alive during `build_tree_ef_streaming`,
    // which is ALREADY `<= 3.0 GiB`, AND we drop `tree0` right after opening `q0_u` BEFORE building `tree2` (512 MiB)!
    let tree1 = build_tree_ef_streaming(&f1_mono, M1, LOG_N1, K1);
    let rt1 = tree1.root();
    tr.observe_bytes(&rt1);
    let z_ood_0 = tr.squeeze_ef();
    let ood0_pt = pow_vec_ef(z_ood_0, M1);
    let y_ood_0 = eval_mono_mle(&f1_mono, &ood0_pt);
    tr.observe_ef(y_ood_0);
    let q0_pow = tr.grind_pow(cfg.query_pow[0]);
    let mut q0_u = tr.squeeze_queries(Q0, ((1u32 << TREE0_H) - 1) as u32);
    q0_u.sort_unstable();
    q0_u.dedup();
    let gamma_0 = tr.squeeze_ef();

    let tw0 = precompute_twiddles(M0);
    let mut t0_leaves = Vec::with_capacity(q0_u.len());
    for &idx in &q0_u {
        t0_leaves.push(open_tree0_leaf(&f0_mono, idx, &tw0));
    }
    let t0_sibs = tree0.open_pruned(&q0_u);
    drop(tree0);
    drop(f0_mono);

    // Update w_cur with OOD0 + Q0
    let w_th0 = F::two_adic_generator(TREE0_H);
    let eq_ood0 = build_eq_table(&ood0_pt);
    let mut gpow = gamma_0;
    for idx_m in 0..(1usize << M1) {
        w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_ood0[idx_m]));
    }
    gpow = gpow.mul(gamma_0);
    for &leaf_idx in &q0_u {
        let u_j = w_th0.pow(leaf_idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u_j, M1));
        for idx_m in 0..(1usize << M1) {
            w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_u[idx_m]));
        }
        gpow = gpow.mul(gamma_0);
    }
    let ms_whir_r0 = t_r0.elapsed().as_secs_f64() * 1000.0;

    // 6. WHIR Round 1 (`K1 = 4`, fold PoW at `s == 0`)
    let t_r1 = Instant::now();
    let mut r1_sc = [[EF::ZERO; 2]; K1];
    let mut r1_pow = 0u64;
    for s in 0..K1 {
        let pow_b = if s == 0 { cfg.fold_pow[1] } else { 0 };
        let (send, nonce, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pow_b);
        r1_sc[s] = send;
        if s == 0 {
            r1_pow = nonce;
        }
    }

    let mut f2_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f2_mono, M2);
    let tree2 = build_tree_ef_streaming(&f2_mono, M2, LOG_N2, K2);
    let rt2 = tree2.root();
    tr.observe_bytes(&rt2);
    let z_ood_1 = tr.squeeze_ef();
    let ood1_pt = pow_vec_ef(z_ood_1, M2);
    let y_ood_1 = eval_mono_mle(&f2_mono, &ood1_pt);
    tr.observe_ef(y_ood_1);
    let q1_pow = tr.grind_pow(cfg.query_pow[1]);
    let mut q1_u = tr.squeeze_queries(Q1, ((1u32 << TREE1_H) - 1) as u32);
    q1_u.sort_unstable();
    q1_u.dedup();
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(M1);
    let mut t1_leaves = Vec::with_capacity(q1_u.len());
    for &idx in &q1_u {
        let lv = open_tree_ef_leaf(&f1_mono, M1, LOG_N1, K1, idx, &tw1);
        t1_leaves.push(lv.try_into().unwrap());
    }
    let t1_sibs = tree1.open_pruned(&q1_u);
    drop(tree1);
    drop(f1_mono);

    let w_th1 = F::two_adic_generator(TREE1_H);
    let eq_ood1 = build_eq_table(&ood1_pt);
    let mut gpow = gamma_1;
    for idx_m in 0..(1usize << M2) {
        w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_ood1[idx_m]));
    }
    gpow = gpow.mul(gamma_1);
    for &leaf_idx in &q1_u {
        let u_j = w_th1.pow(leaf_idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u_j, M2));
        for idx_m in 0..(1usize << M2) {
            w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_u[idx_m]));
        }
        gpow = gpow.mul(gamma_1);
    }
    let ms_whir_r1 = t_r1.elapsed().as_secs_f64() * 1000.0;

    // 7. WHIR Round 2 (`K2 = 4`) + `a_final` (`256` EFs) + Final SC (`8` rounds)
    let t_r2 = Instant::now();
    let mut r2_sc = [[EF::ZERO; 2]; K2];
    let mut r2_pow = 0u64;
    for s in 0..K2 {
        let pow_b = if s == 0 { cfg.fold_pow[2] } else { 0 };
        let (send, nonce, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pow_b);
        r2_sc[s] = send;
        if s == 0 {
            r2_pow = nonce;
        }
    }

    let mut af_vec = f_cur.clone();
    evals_to_monomials_ef(&mut af_vec, M_FINAL);
    let a_final: [EF; FINAL_LEN] = af_vec.try_into().unwrap();
    tr.observe_efs(&a_final);

    let mut fin_sc = [[EF::ZERO; 2]; M_FINAL];
    for s in 0..M_FINAL {
        let (send, _, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, 0);
        fin_sc[s] = send;
    }
    let q2_pow = tr.grind_pow(cfg.query_pow[2]);
    let mut q2_u = tr.squeeze_queries(Q2, ((1u32 << TREE2_H) - 1) as u32);
    q2_u.sort_unstable();
    q2_u.dedup();

    let tw2 = precompute_twiddles(M2);
    let mut t2_leaves = Vec::with_capacity(q2_u.len());
    for &idx in &q2_u {
        let lv = open_tree_ef_leaf(&f2_mono, M2, LOG_N2, K2, idx, &tw2);
        t2_leaves.push(lv.try_into().unwrap());
    }
    let t2_sibs = tree2.open_pruned(&q2_u);
    drop(tree2);
    drop(f2_mono);
    let ms_whir_r2_fin = t_r2.elapsed().as_secs_f64() * 1000.0;

    let proof = OuterProof {
        rt0,
        gkr4_bytes,
        zc_polys,
        col_eval,
        next_eval,
        sh_polys,
        sigma_shift,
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
        t0_leaves,
        t0_sibs,
        t1_leaves,
        t1_sibs,
        t2_leaves,
        t2_sibs,
    };

    let raw = proof.to_bytes(cfg);
    let t0_bytes = proof.t0_leaves.len() * LEAF0_ELEMS * 8 + 2 + proof.t0_sibs.len() * 32;
    let t1_bytes = proof.t1_leaves.len() * LEAF1_ELEMS * 24 + 2 + proof.t1_sibs.len() * 32;
    let t2_bytes = proof.t2_leaves.len() * LEAF2_ELEMS * 24 + 2 + proof.t2_sibs.len() * 32;
    let stats = OuterProofStats {
        total_bytes: raw.len(),
        gkr4_bytes: proof.gkr4_bytes.len(),
        zc_sh_sc_bytes: OUTER_LOG_ROWS * DEG_ZC * 24 + OUTER_LOG_ROWS * 2 * 24 + 24,
        evals_bytes: (N_COLS + N_NEXT) * 24,
        whir_sc_pow_bytes: (K0 + K1 + K2 + M_FINAL) * 48
            + 3 * 32
            + 2 * 24
            + cfg.fold_pow.iter().filter(|&&b| b > 0).count() * 8
            + cfg.query_pow.iter().filter(|&&b| b > 0).count() * 8,
        final_poly_bytes: FINAL_LEN * 24,
        t0_bytes,
        t1_bytes,
        t2_bytes,
        q0_unique: proof.t0_leaves.len(),
        q1_unique: proof.t1_leaves.len(),
        q2_unique: proof.t2_leaves.len(),
        sib0_count: proof.t0_sibs.len(),
        sib1_count: proof.t1_sibs.len(),
        sib2_count: proof.t2_sibs.len(),
        ms_tree0,
        ms_gkr4,
        ms_zc,
        ms_sh,
        ms_whir_r0,
        ms_whir_r1,
        ms_whir_r2_fin,
        ms_total: t_total.elapsed().as_secs_f64() * 1000.0,
    };

    Ok((proof, stats))
}

// ========================================================================= Independent Rust Verifier

pub fn verify_outer_whir(
    proof: &OuterProof,
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    rom_hash: &Digest5,
    cfg: OuterWhirConfig,
) -> Result<OuterVerifyParity, String> {
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&proof.rt0);
    let st_gkr_init = tr.st;

    // 1. Verify SHA-256 4-ary GKR-LogUp (`7,344 B`)
    let gkr_res = verify_outer_gkr4(OUTER_LOG_ROWS, &proof.gkr4_bytes, pub_stmt_bytes, &st_gkr_init)?;
    let st_after_gkr = gkr_res.st_final;
    tr.st = st_after_gkr;
    let (gamma_air, beta_air) = bridge_gkr4_to_reccpu_chals(gkr_res.gamma_lu, gkr_res.beta_lu);
    let lam_air = gkr_res.lam_final.neg();
    let r_leaf: [EF; OUTER_LOG_ROWS] = gkr_res.r_leaf.try_into().unwrap();

    // 2. Verify 15-Round Deg-9 Zerocheck
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = [EF::ZERO; OUTER_LOG_ROWS];
    for t in &mut tau_zc {
        *t = tr.squeeze_ef();
    }
    let mut zc_claim = alpha_lu.mul(gkr_res.final_claim.neg());
    let mut r_zc = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let send = proof.zc_polys[round];
        tr.observe_efs(&send);
        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for &c in &send[1..] {
            c1 = c1.sub(c);
        }
        let full = [
            send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7], send[8],
        ];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full, ri);
    }
    {
        let mut both = Vec::with_capacity(N_COLS + N_NEXT);
        both.extend_from_slice(&proof.col_eval);
        both.extend_from_slice(&proof.next_eval);
        tr.observe_efs(&both);
    }

    let (air_v, leaf_eq_comb) = eval_reccpu_combined(
        &r_zc,
        &r_leaf,
        &proof.col_eval,
        &proof.next_eval,
        rom_hash,
        alpha_air,
        gamma_air,
        beta_air,
        lam_air,
        OUTER_BOOT_BLOCKS,
    );
    let zc_expected = eval_eq(&tau_zc, &r_zc)
        .mul(air_v)
        .add(alpha_lu.mul(leaf_eq_comb));
    if zc_claim != zc_expected {
        return Err("Outer Zerocheck terminal mismatch".into());
    }

    // 3. Verify 15-Round Deg-2 Shift Sumcheck
    let beta_sh = tr.squeeze_ef();
    let mut sh_claim = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_claim = sh_claim.add(bp.mul(proof.next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut r_sh = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let [c0, c2] = proof.sh_polys[round];
        tr.observe_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
    }
    tr.observe_ef(proof.sigma_shift);
    let sh_expected = eval_shift_t(&r_zc, &r_sh).mul(proof.sigma_shift);
    if sh_claim != sh_expected {
        return Err("Outer Shift sumcheck terminal mismatch".into());
    }

    // 4. Verify 3-Round SHA256-WHIR
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut whir_claim = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        whir_claim = whir_claim.add(gp.mul(proof.col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    whir_claim = whir_claim.add(eta.mul(proof.sigma_shift));

    // Round 0
    let mut alphas0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let [c0, c2] = proof.r0_sc[s];
        tr.observe_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[0] > 0 && !tr.verify_pow(cfg.fold_pow[0], proof.r0_pow) {
            return Err("Outer WHIR R0 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas0[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    tr.observe_bytes(&proof.rt1);
    let z_ood_0 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_0);
    if cfg.query_pow[0] > 0 && !tr.verify_pow(cfg.query_pow[0], proof.q0_pow) {
        return Err("Outer WHIR R0 query PoW failed".into());
    }
    let mut q0_u = tr.squeeze_queries(Q0, ((1u32 << TREE0_H) - 1) as u32);
    q0_u.sort_unstable();
    q0_u.dedup();
    let gamma_0 = tr.squeeze_ef();
    if proof.t0_leaves.len() != q0_u.len() {
        return Err("Outer Tree 0 leaf count mismatch".into());
    }
    let mut t0_pairs = Vec::with_capacity(q0_u.len());
    let mut t0_folded = Vec::with_capacity(q0_u.len());
    for (j, &idx) in q0_u.iter().enumerate() {
        let mut lb = [0u8; LEAF0_ELEMS * 8];
        for p in 0..LEAF0_ELEMS {
            lb[8 * p..8 * p + 8].copy_from_slice(&proof.t0_leaves[j][p].to_le_bytes());
        }
        t0_pairs.push((idx, hash_leaf(&lb)));
        t0_folded.push(fold_leaf_base_k5(&proof.t0_leaves[j], idx, &alphas0));
    }
    if !verify_pruned(TREE0_H, &proof.rt0, &t0_pairs, &proof.t0_sibs) {
        return Err("Outer Tree 0 pruned Merkle verification failed".into());
    }
    let mut gpow = gamma_0;
    whir_claim = whir_claim.add(gpow.mul(proof.y_ood_0));
    gpow = gpow.mul(gamma_0);
    for &fv in &t0_folded {
        whir_claim = whir_claim.add(gpow.mul(fv));
        gpow = gpow.mul(gamma_0);
    }

    // Round 1
    let mut alphas1 = [EF::ZERO; K1];
    for s in 0..K1 {
        let [c0, c2] = proof.r1_sc[s];
        tr.observe_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[1] > 0 && !tr.verify_pow(cfg.fold_pow[1], proof.r1_pow) {
            return Err("Outer WHIR R1 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas1[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    tr.observe_bytes(&proof.rt2);
    let z_ood_1 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_1);
    if cfg.query_pow[1] > 0 && !tr.verify_pow(cfg.query_pow[1], proof.q1_pow) {
        return Err("Outer WHIR R1 query PoW failed".into());
    }
    let mut q1_u = tr.squeeze_queries(Q1, ((1u32 << TREE1_H) - 1) as u32);
    q1_u.sort_unstable();
    q1_u.dedup();
    let gamma_1 = tr.squeeze_ef();
    if proof.t1_leaves.len() != q1_u.len() {
        return Err("Outer Tree 1 leaf count mismatch".into());
    }
    let mut t1_pairs = Vec::with_capacity(q1_u.len());
    let mut t1_folded = Vec::with_capacity(q1_u.len());
    for (j, &idx) in q1_u.iter().enumerate() {
        let mut lb = [0u8; LEAF1_ELEMS * 24];
        for p in 0..LEAF1_ELEMS {
            lb[24 * p..24 * p + 24].copy_from_slice(&proof.t1_leaves[j][p].to_le_bytes());
        }
        t1_pairs.push((idx, hash_leaf(&lb)));
        t1_folded.push(fold_leaf_ef(&proof.t1_leaves[j], idx, &alphas1, LOG_N1));
    }
    if !verify_pruned(TREE1_H, &proof.rt1, &t1_pairs, &proof.t1_sibs) {
        return Err("Outer Tree 1 pruned Merkle verification failed".into());
    }
    let mut gpow = gamma_1;
    whir_claim = whir_claim.add(gpow.mul(proof.y_ood_1));
    gpow = gpow.mul(gamma_1);
    for &fv in &t1_folded {
        whir_claim = whir_claim.add(gpow.mul(fv));
        gpow = gpow.mul(gamma_1);
    }

    // Round 2 + Final SC
    let mut alphas2 = [EF::ZERO; K2];
    for s in 0..K2 {
        let [c0, c2] = proof.r2_sc[s];
        tr.observe_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[2] > 0 && !tr.verify_pow(cfg.fold_pow[2], proof.r2_pow) {
            return Err("Outer WHIR R2 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas2[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    tr.observe_efs(&proof.a_final);
    let mut alphas_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let [c0, c2] = proof.fin_sc[s];
        tr.observe_efs(&[c0, c2]);
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_fin[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    if cfg.query_pow[2] > 0 && !tr.verify_pow(cfg.query_pow[2], proof.q2_pow) {
        return Err("Outer WHIR R2 query PoW failed".into());
    }
    let mut q2_u = tr.squeeze_queries(Q2, ((1u32 << TREE2_H) - 1) as u32);
    q2_u.sort_unstable();
    q2_u.dedup();
    if proof.t2_leaves.len() != q2_u.len() {
        return Err("Outer Tree 2 leaf count mismatch".into());
    }
    let w_th2 = F::two_adic_generator(TREE2_H);
    let mut t2_pairs = Vec::with_capacity(q2_u.len());
    for (j, &idx) in q2_u.iter().enumerate() {
        let mut lb = [0u8; LEAF2_ELEMS * 24];
        for p in 0..LEAF2_ELEMS {
            lb[24 * p..24 * p + 24].copy_from_slice(&proof.t2_leaves[j][p].to_le_bytes());
        }
        t2_pairs.push((idx, hash_leaf(&lb)));
        let fv = fold_leaf_ef(&proof.t2_leaves[j], idx, &alphas2, LOG_N2);
        let u_j = w_th2.pow(idx as u64);
        let a_eval = eval_poly_at_base(&proof.a_final, u_j);
        if fv != a_eval {
            return Err(format!("Outer Tree 2 fold != a_final(u_j) at query {}", j));
        }
    }
    if !verify_pruned(TREE2_H, &proof.rt2, &t2_pairs, &proof.t2_sibs) {
        return Err("Outer Tree 2 pruned Merkle verification failed".into());
    }

    // 5. Terminal WHIR Equation
    let mut z_full = [EF::ZERO; M0];
    z_full[0..K0].copy_from_slice(&alphas0);
    z_full[K0..K0 + K1].copy_from_slice(&alphas1);
    z_full[K0 + K1..K0 + K1 + K2].copy_from_slice(&alphas2);
    z_full[K0 + K1 + K2..M0].copy_from_slice(&alphas_fin);

    let mut w_total = eval_w0_reccpu(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);

    // Round 0 extra weights (on z_full[K0..])
    let w_th0 = F::two_adic_generator(TREE0_H);
    let mut gpow = gamma_0;
    w_total = w_total.add(gpow.mul(eval_eq(&pow_vec_ef(z_ood_0, M1), &z_full[K0..])));
    gpow = gpow.mul(gamma_0);
    for &idx in &q0_u {
        let u_j = w_th0.pow(idx as u64);
        w_total = w_total.add(gpow.mul(eval_eq(&pow_vec_base(u_j, M1), &z_full[K0..])));
        gpow = gpow.mul(gamma_0);
    }

    // Round 1 extra weights (on z_full[K0+K1..])
    let w_th1 = F::two_adic_generator(TREE1_H);
    let mut gpow = gamma_1;
    w_total = w_total.add(gpow.mul(eval_eq(&pow_vec_ef(z_ood_1, M2), &z_full[K0 + K1..])));
    gpow = gpow.mul(gamma_1);
    for &idx in &q1_u {
        let u_j = w_th1.pow(idx as u64);
        w_total = w_total.add(gpow.mul(eval_eq(&pow_vec_base(u_j, M2), &z_full[K0 + K1..])));
        gpow = gpow.mul(gamma_1);
    }

    let f_fin = eval_mono_mle(&proof.a_final, &alphas_fin);
    if whir_claim != w_total.mul(f_fin) {
        return Err("Outer WHIR terminal equation whir_claim != w_total * f_fin failed".into());
    }

    Ok(OuterVerifyParity {
        st_gkr_init,
        st_after_gkr,
        gamma_lu: gkr_res.gamma_lu,
        beta_lu: gkr_res.beta_lu,
        gamma_air,
        beta_air,
        lam_gkr: gkr_res.lam_final,
        lam_air,
        gkr_final_claim: gkr_res.final_claim,
        r_leaf,
        alpha_air,
        alpha_lu,
        tau_zc,
        r_zc,
        r_sh,
        air_v,
        leaf_eq_comb,
        zc_terminal: zc_expected,
        rom_hash: *rom_hash,
    })
}

/// Format JSON for cross-language JS parity testing against `reccpu_air_spec.mjs` & `gkr4_cashvm.mjs`.
pub fn format_parity_json(
    proof: &OuterProof,
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    p: &OuterVerifyParity,
) -> String {
    let fmt_ef = |e: EF| format!("[\"{}\",\"{}\",\"{}\"]", e.0[0].0, e.0[1].0, e.0[2].0);
    let fmt_efs = |es: &[EF]| -> String {
        let items: Vec<String> = es.iter().map(|&e| fmt_ef(e)).collect();
        format!("[{}]", items.join(","))
    };
    let fmt_d5 = |d: &Digest5| -> String {
        format!(
            "[\"{}\",\"{}\",\"{}\",\"{}\",\"{}\"]",
            d[0].0, d[1].0, d[2].0, d[3].0, d[4].0
        )
    };
    format!(
        "{{\n  \"logLeaves\": {},\n  \"stGkrInitHex\": \"{}\",\n  \"stAfterGkrHex\": \"{}\",\n  \"pubStmtHex\": \"{}\",\n  \"gkr4ProofHex\": \"{}\",\n  \"romHash\": {},\n  \"gammaLu\": {},\n  \"betaLu\": {},\n  \"gammaAir\": {},\n  \"betaAir\": {},\n  \"lamGkr\": {},\n  \"lamAir\": {},\n  \"gkrFinalClaim\": {},\n  \"alphaAir\": {},\n  \"alphaLu\": {},\n  \"tauZc\": {},\n  \"rLeaf\": {},\n  \"rZc\": {},\n  \"colEval\": {},\n  \"nextEval\": {},\n  \"airV\": {},\n  \"leafEqComb\": {},\n  \"zcTerminal\": {}\n}}\n",
        OUTER_LOG_ROWS,
        hex_encode(&p.st_gkr_init),
        hex_encode(&p.st_after_gkr),
        hex_encode(pub_stmt_bytes),
        hex_encode(&proof.gkr4_bytes),
        fmt_d5(&p.rom_hash),
        fmt_ef(p.gamma_lu),
        fmt_ef(p.beta_lu),
        fmt_ef(p.gamma_air),
        fmt_ef(p.beta_air),
        fmt_ef(p.lam_gkr),
        fmt_ef(p.lam_air),
        fmt_ef(p.gkr_final_claim),
        fmt_ef(p.alpha_air),
        fmt_ef(p.alpha_lu),
        fmt_efs(&p.tau_zc),
        fmt_efs(&p.r_leaf),
        fmt_efs(&p.r_zc),
        fmt_efs(&proof.col_eval),
        fmt_efs(&proof.next_eval),
        fmt_ef(p.air_v),
        fmt_ef(p.leaf_eq_comb),
        fmt_ef(p.zc_terminal),
    )
}

/// Format structured JSON representation of an `OuterProof` + stats + public statement + ROM hash.
pub fn format_outer_proof_json(
    proof: &OuterProof,
    stats: &OuterProofStats,
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    rom_hash: &Digest5,
    cfg: OuterWhirConfig,
) -> String {
    let fmt_ef = |e: EF| format!("[\"{}\",\"{}\",\"{}\"]", e.0[0].0, e.0[1].0, e.0[2].0);
    let fmt_d5 = |d: &Digest5| {
        format!(
            "[\"{}\",\"{}\",\"{}\",\"{}\",\"{}\"]",
            d[0].0, d[1].0, d[2].0, d[3].0, d[4].0
        )
    };
    format!(
        "{{\n  \"version\": \"bch-reccpu-l2-m21-v1\",\n  \"geometry\": {{\"logRows\": {}, \"bootBlocks\": {}, \"m0\": {}, \"lb0\": {}, \"k\": [{}, {}, {}], \"ds\": [{}, {}], \"q\": [{}, {}, {}], \"mFinal\": {}, \"foldPow\": [{}, {}, {}], \"queryPow\": [{}, {}, {}]}},\n  \"romHash\": {},\n  \"pubStmtHex\": \"{}\",\n  \"rt0Hex\": \"{}\",\n  \"rt1Hex\": \"{}\",\n  \"rt2Hex\": \"{}\",\n  \"gkr4ProofHex\": \"{}\",\n  \"yOod0\": {},\n  \"yOod1\": {},\n  \"powNonces\": {{\"r0\": {}, \"q0\": {}, \"r1\": {}, \"q1\": {}, \"r2\": {}, \"q2\": {}}},\n  \"stats\": {{\n    \"totalBytes\": {},\n    \"gkr4Bytes\": {},\n    \"zcShScBytes\": {},\n    \"evalsBytes\": {},\n    \"whirScPowBytes\": {},\n    \"finalPolyBytes\": {},\n    \"t0Bytes\": {},\n    \"t1Bytes\": {},\n    \"t2Bytes\": {},\n    \"qUnique\": [{}, {}, {}],\n    \"sibCounts\": [{}, {}, {}],\n    \"msTotal\": {:.2}\n  }}\n}}\n",
        OUTER_LOG_ROWS,
        OUTER_BOOT_BLOCKS,
        M0,
        LB0,
        K0,
        K1,
        K2,
        DS0,
        DS1,
        Q0,
        Q1,
        Q2,
        M_FINAL,
        cfg.fold_pow[0],
        cfg.fold_pow[1],
        cfg.fold_pow[2],
        cfg.query_pow[0],
        cfg.query_pow[1],
        cfg.query_pow[2],
        fmt_d5(rom_hash),
        hex_encode(pub_stmt_bytes),
        hex_encode(&proof.rt0),
        hex_encode(&proof.rt1),
        hex_encode(&proof.rt2),
        hex_encode(&proof.gkr4_bytes),
        fmt_ef(proof.y_ood_0),
        fmt_ef(proof.y_ood_1),
        proof.r0_pow,
        proof.q0_pow,
        proof.r1_pow,
        proof.q1_pow,
        proof.r2_pow,
        proof.q2_pow,
        stats.total_bytes,
        stats.gkr4_bytes,
        stats.zc_sh_sc_bytes,
        stats.evals_bytes,
        stats.whir_sc_pow_bytes,
        stats.final_poly_bytes,
        stats.t0_bytes,
        stats.t1_bytes,
        stats.t2_bytes,
        stats.q0_unique,
        stats.q1_unique,
        stats.q2_unique,
        stats.sib0_count,
        stats.sib1_count,
        stats.sib2_count,
        stats.ms_total,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l1_plonk::pub_stmt_16_to_bytes;
    use crate::reccpu_isa::{execute_reccpu, Instr, Op, WitnessAdvice};

    #[test]
    fn test_outer_m21_l2_32k_whir_roundtrip_and_defects() {
        let mut prog = vec![Instr {
            op: Op::SetScalar,
            reg: 0,
            imm: F(0),
            ..Default::default()
        }];
        let mut pub_words = [F::ZERO; 16];
        for i in 0..16 {
            let v = F(1000 + (i as u64) * 777);
            pub_words[i] = v;
            prog.push(Instr {
                op: Op::SetR0,
                imm: v,
                ..Default::default()
            });
            prog.push(Instr {
                op: Op::PubConsume,
                ..Default::default()
            });
        }
        prog.push(Instr {
            op: Op::SetScalar,
            reg: 1,
            imm: F(1),
            ..Default::default()
        });
        prog.push(Instr {
            op: Op::LoopDec,
            imm: F(0),
            ..Default::default()
        });

        let trace = execute_reccpu(RecCpuProfile::L2_32K, &prog, &WitnessAdvice::default())
            .expect("L2_32K toy exec");
        assert_eq!(trace.pub_consumed.len(), 16);
        let pub_stmt_bytes = pub_stmt_16_to_bytes(&pub_words);

        let cfg = OuterWhirConfig::DEV_POW8;
        let (proof, stats) =
            prove_outer_whir(&trace, &pub_stmt_bytes, cfg).expect("prove_outer_whir");
        eprintln!(
            "[L2-M21 SHA256] total={} B (gkr={} zc/sh={} evals={} sc={} fin={} t0={} t1={} t2={}) | prove={:.1} ms (t0={:.0} gkr={:.0} zc={:.0} sh={:.0} r0={:.0} r1={:.0} r2={:.0})",
            stats.total_bytes,
            stats.gkr4_bytes,
            stats.zc_sh_sc_bytes,
            stats.evals_bytes,
            stats.whir_sc_pow_bytes,
            stats.final_poly_bytes,
            stats.t0_bytes,
            stats.t1_bytes,
            stats.t2_bytes,
            stats.ms_total,
            stats.ms_tree0,
            stats.ms_gkr4,
            stats.ms_zc,
            stats.ms_sh,
            stats.ms_whir_r0,
            stats.ms_whir_r1,
            stats.ms_whir_r2_fin,
        );
        assert!(stats.total_bytes <= 85_000, "Outer L2 proof {} B > 85 KB!", stats.total_bytes);

        let bytes = proof.to_bytes(cfg);
        assert_eq!(bytes.len(), stats.total_bytes);
        let decoded = OuterProof::from_bytes(&bytes, &pub_stmt_bytes, cfg)
            .expect("OuterProof::from_bytes");
        let parity = verify_outer_whir(&decoded, &pub_stmt_bytes, &trace.rom_hash, cfg)
            .expect("verify_outer_whir");
        let _pjson = format_parity_json(&decoded, &pub_stmt_bytes, &parity);
        let _ojson = format_outer_proof_json(&decoded, &stats, &pub_stmt_bytes, &trace.rom_hash, cfg);

        // Adversarial checks:
        let mut bad_pub = pub_stmt_bytes;
        bad_pub[0] ^= 1;
        assert!(verify_outer_whir(&decoded, &bad_pub, &trace.rom_hash, cfg).is_err());

        let mut bad_rom = trace.rom_hash;
        bad_rom[0] = bad_rom[0].add(F::ONE);
        assert!(verify_outer_whir(&decoded, &pub_stmt_bytes, &bad_rom, cfg).is_err());

        let mut p1 = decoded.clone();
        p1.zc_polys[0][0] = p1.zc_polys[0][0].add(EF::ONE);
        assert!(verify_outer_whir(&p1, &pub_stmt_bytes, &trace.rom_hash, cfg).is_err());

        let mut p2 = decoded.clone();
        p2.r0_pow ^= 1;
        assert!(verify_outer_whir(&p2, &pub_stmt_bytes, &trace.rom_hash, cfg).is_err());

        let mut p3 = decoded.clone();
        p3.t0_leaves[0][0] = p3.t0_leaves[0][0].add(F::ONE);
        assert!(verify_outer_whir(&p3, &pub_stmt_bytes, &trace.rom_hash, cfg).is_err());

        let mut p4 = decoded.clone();
        p4.a_final[0] = p4.a_final[0].add(EF::ONE);
        assert!(verify_outer_whir(&p4, &pub_stmt_bytes, &trace.rom_hash, cfg).is_err());
    }
}
