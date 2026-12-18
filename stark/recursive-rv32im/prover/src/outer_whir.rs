#![allow(dead_code)]
//! Stage 3 (`REC3-RV32IM-v1`) Outer Non-ZK `M0 = 19, LB0 = 9, K = [5, 4, 4], Q = [23, 16, 13], m_fin = 6`
//! `SHA256-WHIR` Prover, Independent Native Verifier, and Binary/JSON Artifact Exporter.
//!
//! Parameters (`SPEC.md` §1.5, `128.84`-bit conservative `[BCIKS20]` Johnson soundness, `128.63`-bit combined E2E):
//!   - Outer trace: `8,192 × 64` (`OUTER_LOG_ROWS = 13`, `OUTER_LOG_COLS = 6`, `N_NEXT = 32`, `DEG_ZC = 9`)
//!   - `ZK = False` (`0 B` leaf salts, no `X_0`, no Libra masks, no B2 blinding), `GKR = False`
//!   - `M0 = 19, LB0 = 9` (`LOG_N0 = 28`), `K = [5, 4, 4]`, `M1 = 14, M2 = 10, M_FINAL = 6` (`64` EFs = `1,536 B`)
//!   - `TREE_H = [23, 23, 22]`, `Q = [23, 16, 13]`
//!   - Production 128-bit PoW: `fold_pow = [27, 27, 26]`, `query_pow = [28, 28, 28]`
//!   - Outer SHA-256 Fiat-Shamir transcript absorbs `PubStmtBytes (180 B)` then `SHA256(InnerChalRv32 (5,069 B))` then `rt0`.

use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::{build_eq_table, eval_eq};
use crate::inner_rv32im::{
    eval_poly_at_base, eval_poly_ef, pow_vec_base, pow_vec_ef, InnerChalRv32, InnerWhirConfig,
    PubStmtBytes, INNER_CHAL_BYTES, PUB_STMT_BYTES,
};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::outer_air::{
    build_shift_t_table_13, eval_outer_air_precomp, eval_shift_t_13, shift_row_outer, InpubRv32,
    OuterAirPrecomp, OuterTrace, OUTER_AIR_N_CONSTRAINTS, OUTER_DEG_ZC, OUTER_LOG_COLS,
    OUTER_LOG_NEXT, OUTER_LOG_ROWS, OUTER_N_COLS, OUTER_N_NEXT, OUTER_N_ROWS,
};
use crate::sha256::{hex_encode, sha256, Transcript};

pub const M0: usize = 19; // OUTER_LOG_ROWS (13) + OUTER_LOG_COLS (6)
pub const LB0: usize = 9;
pub const LOG_N0: usize = M0 + LB0; // 28
pub const K0: usize = 5;
pub const K1: usize = 4;
pub const K2: usize = 4;
pub const M1: usize = M0 - K0; // 14
pub const M2: usize = M1 - K1; // 10
pub const M_FINAL: usize = M2 - K2; // 6
pub const FINAL_LEN: usize = 1 << M_FINAL; // 64 EFs = 1,536 B

pub const LOG_N1: usize = LOG_N0 - 1; // 27
pub const LOG_N2: usize = LOG_N1 - 1; // 26
pub const TREE0_H: usize = LOG_N0 - K0; // 23
pub const TREE1_H: usize = LOG_N1 - K1; // 23
pub const TREE2_H: usize = LOG_N2 - K2; // 22

pub const LEAF0_ELEMS: usize = 1 << K0; // 32 base F (256 B)
pub const LEAF1_ELEMS: usize = 1 << K1; // 16 EF     (384 B)
pub const LEAF2_ELEMS: usize = 1 << K2; // 16 EF     (384 B)

pub const Q0: usize = 23;
pub const Q1: usize = 16;
pub const Q2: usize = 13;
pub const SALT_BYTES: usize = 0;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct OuterWhirConfig {
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl OuterWhirConfig {
    /// Production 128-bit outer WHIR config (`128.84` bits conservative `[BCIKS20]` Johnson, `128.63` bits E2E > 128).
    pub const PROD_128: Self = Self {
        fold_pow: [27, 27, 26],
        query_pow: [28, 28, 28],
    };
    /// Fast dev/CI config (`--pow 8`).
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

    /// Exact 32-byte outer domain header absorbed into the SHA-256 Fiat-Shamir transcript.
    pub fn domain_header(&self) -> [u8; 32] {
        let mut h = [0u8; 32];
        h[0..10].copy_from_slice(b"rec3-whir0");
        h[10] = M0 as u8;
        h[11] = LB0 as u8;
        h[12] = K0 as u8;
        h[13] = K1 as u8;
        h[14] = K2 as u8;
        h[15] = Q0 as u8;
        h[16] = Q1 as u8;
        h[17] = Q2 as u8;
        h[18] = M_FINAL as u8;
        h[19] = OUTER_N_COLS as u8;
        h[20] = OUTER_N_NEXT as u8;
        h[21] = OUTER_DEG_ZC as u8;
        h[22] = 0; // Non-ZK, 0 B leaf salts, zero GKR
        h[23] = self.fold_pow[0] as u8;
        h[24] = self.fold_pow[1] as u8;
        h[25] = self.fold_pow[2] as u8;
        h[26] = self.query_pow[0] as u8;
        h[27] = self.query_pow[1] as u8;
        h[28] = self.query_pow[2] as u8;
        h[29] = 0x03;
        h[30] = 0x00;
        h[31] = 0x01;
        h
    }
}

// ===================================================================== Math Helpers

pub fn horner_ef(vals: &[EF], alpha: EF) -> EF {
    let mut acc = EF::ZERO;
    for &v in vals.iter().rev() {
        acc = acc.mul(alpha).add(v);
    }
    acc
}

pub fn eval_final_mle(a_final: &[EF; FINAL_LEN], alpha_fin: &[EF; M_FINAL]) -> EF {
    let mut vals = a_final.to_vec();
    for &r in alpha_fin {
        let half = vals.len() / 2;
        let mut next = Vec::with_capacity(half);
        for i in 0..half {
            next.push(vals[2 * i].add(r.mul(vals[2 * i + 1])));
        }
        vals = next;
    }
    vals[0]
}

/// Outer Non-ZK M0 = 19, N_NEXT = 32 analytic weight `EVAL_W0_REC`.
pub fn eval_w0_rec(
    z: &[EF; M0],
    r_zc: &[EF; OUTER_LOG_ROWS],
    r_sh: &[EF; OUTER_LOG_ROWS],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let z_row = &z[0..OUTER_LOG_ROWS];
    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..OUTER_LOG_COLS {
        let zb = z[OUTER_LOG_ROWS + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }
    let mut col_w_beta = EF::ONE.sub(z[OUTER_LOG_ROWS + OUTER_LOG_COLS - 1]); // (1 - z[18]) gates cols 0..32!
    let mut bp = beta_sh;
    for b in 0..OUTER_LOG_NEXT {
        let zb = z[OUTER_LOG_ROWS + b];
        col_w_beta = col_w_beta.mul(EF::ONE.sub(zb).add(bp.mul(zb)));
        bp = bp.square();
    }
    eval_eq(r_zc, z_row)
        .mul(col_w_gamma)
        .add(eta.mul(eval_eq(r_sh, z_row).mul(col_w_beta)))
}

/// Exact degree-9 Newton interpolation on `t = 0, 1, ..., 9` -> monomial coeffs `[c0..=c9]`.
fn interpolate_deg9(ys: &[EF; OUTER_DEG_ZC + 1]) -> [EF; OUTER_DEG_ZC + 1] {
    const N: usize = OUTER_DEG_ZC + 1; // 10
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

fn eval_poly_deg9_slice(c: &[EF; OUTER_DEG_ZC + 1], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &ci in c.iter().rev() {
        acc = acc.mul(x).add(ci);
    }
    acc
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
        let pairs = 1 << (K0 - 1 - s);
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
    assert_eq!(leaf.len(), 1 << k);
    let w_inv_n = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = w_inv_n.pow(leaf_idx as u64);
    let mut cur = leaf.to_vec();
    for s in 0..k {
        let pairs = 1 << (k - 1 - s);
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

// ===================================================================== Coset FFT + Parallel SHA-256 Merkle Trees

fn build_tree0_nonzk(f0_mono: &[F]) -> MerkleTree {
    let n_cosets = 1usize << LB0;
    let coset_len = 1usize << M0;
    let q_per_coset = 1usize << (M0 - K0);
    let tw = precompute_twiddles(M0);
    let w_n0 = F::two_adic_generator(LOG_N0);

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(n_cosets);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end {
                continue;
            }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8];
                let mut local = Vec::with_capacity(end - start);
                let mut shift = w_n0.pow(start as u64);
                for k in start..end {
                    eval_coset_base(f0_mono, M0, shift, tw_ref, &mut buf);
                    let mut hashes_k = vec![[0u8; 32]; q_per_coset];
                    for q in 0..q_per_coset {
                        for pos in 0..LEAF0_ELEMS {
                            let j = bitrev(pos, K0);
                            let v = buf[q + (j << (M0 - K0))];
                            leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        hashes_k[q] = hash_leaf(&leaf_bytes);
                    }
                    local.push((k, hashes_k));
                    shift = shift.mul(w_n0);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut leaf_hashes = vec![[0u8; 32]; 1 << TREE0_H];
    for batch in results {
        for (k, hashes_k) in batch {
            for q in 0..q_per_coset {
                leaf_hashes[(q << LB0) | k] = hashes_k[q];
            }
        }
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree0_leaf_nonzk(f0_mono: &[F], leaf_idx: usize, tw: &[F]) -> [F; LEAF0_ELEMS] {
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

fn build_tree_ef_nonzk(f_mono: &[EF], m: usize, log_n: usize, k_fold: usize) -> MerkleTree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - k_fold);
    let leaf_elems = 1usize << k_fold;
    let tree_h = log_n - k_fold;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(n_cosets);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end {
                continue;
            }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![EF::ZERO; coset_len];
                let mut leaf_bytes = vec![0u8; leaf_elems * 24];
                let mut local = Vec::with_capacity(end - start);
                let mut shift = w_n.pow(start as u64);
                for c in start..end {
                    eval_coset_ef(f_mono, m, shift, tw_ref, &mut buf);
                    let mut hashes_c = vec![[0u8; 32]; q_per_coset];
                    for q in 0..q_per_coset {
                        for pos in 0..leaf_elems {
                            let j = bitrev(pos, k_fold);
                            let v = buf[q + (j << (m - k_fold))];
                            leaf_bytes[24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                        }
                        hashes_c[q] = hash_leaf(&leaf_bytes);
                    }
                    local.push((c, hashes_c));
                    shift = shift.mul(w_n);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut leaf_hashes = vec![[0u8; 32]; 1 << tree_h];
    for batch in results {
        for (c, hashes_c) in batch {
            for q in 0..q_per_coset {
                leaf_hashes[(q << ell) | c] = hashes_c[q];
            }
        }
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree_ef_leaf_nonzk(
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

// ===================================================================== Proof Struct & Binary Codec

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterProof {
    pub rt0: [u8; 32],
    /// 13 rounds of `[c0, c2, c3, c4, c5, c6, c7, c8, c9]` (`DEG_ZC = 9`, `216 B`/rd = `2,808 B`).
    pub zc_polys: [[EF; OUTER_DEG_ZC]; OUTER_LOG_ROWS],
    pub col_eval: [EF; OUTER_N_COLS],
    pub next_eval: [EF; OUTER_N_NEXT],
    pub sh_polys: [[EF; 2]; OUTER_LOG_ROWS],
    pub sigma_shift: EF,

    // WHIR Round 0 (K0 = 5)
    pub r0_sc: [[EF; 2]; K0],
    pub r0_pow: [u64; K0],
    pub rt1: [u8; 32],
    pub y_ood_0: EF,
    pub q0_pow: u64,

    // WHIR Round 1 (K1 = 4)
    pub r1_sc: [[EF; 2]; K1],
    pub r1_pow: [u64; K1],
    pub rt2: [u8; 32],
    pub y_ood_1: EF,
    pub q1_pow: u64,

    // WHIR Round 2 (K2 = 4) + Final Poly (64 EFs) + Final SC (6 rounds)
    pub r2_sc: [[EF; 2]; K2],
    pub r2_pow: [u64; K2],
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
    pub head_and_sc_bytes: usize,
    pub out_evals_bytes: usize,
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
    pub ms_zc: f64,
    pub ms_sh: f64,
    pub ms_whir_r0: f64,
    pub ms_whir_r1: f64,
    pub ms_whir_r2_fin: f64,
    pub ms_openings: f64,
    pub ms_total: f64,
}

#[derive(Clone, Debug)]
pub struct OuterVerifyDetails {
    pub alpha_air: EF,
    pub r_zc: [EF; OUTER_LOG_ROWS],
    pub r_sh: [EF; OUTER_LOG_ROWS],
    pub air_v: EF,
    pub inpub: InpubRv32,
}

impl OuterProof {
    pub fn to_bytes(&self, cfg: OuterWhirConfig) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 * 1024);
        out.extend_from_slice(&self.rt0);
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
            if cfg.fold_pow[0] > 0 {
                out.extend_from_slice(&self.r0_pow[s].to_le_bytes());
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
            if cfg.fold_pow[1] > 0 {
                out.extend_from_slice(&self.r1_pow[s].to_le_bytes());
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
            if cfg.fold_pow[2] > 0 {
                out.extend_from_slice(&self.r2_pow[s].to_le_bytes());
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
        pub_stmt_bytes: &[u8; PUB_STMT_BYTES],
        inner_chal_bytes: &[u8],
        cfg: OuterWhirConfig,
    ) -> Result<Self, String> {
        if inner_chal_bytes.len() != INNER_CHAL_BYTES {
            return Err(format!("INNER_CHAL len {} != {}", inner_chal_bytes.len(), INNER_CHAL_BYTES));
        }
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
        tr.observe_bytes(pub_stmt_bytes);
        tr.observe_bytes(&sha256(inner_chal_bytes));

        let rt0 = take_32(&mut pos)?;
        tr.observe_bytes(&rt0);
        let _alpha_air = tr.squeeze_ef();
        for _ in 0..OUTER_LOG_ROWS {
            let _ = tr.squeeze_ef();
        }
        let mut zc_polys = [[EF::ZERO; OUTER_DEG_ZC]; OUTER_LOG_ROWS];
        for rd in &mut zc_polys {
            let start = pos;
            for e in rd.iter_mut() {
                *e = take_ef(&mut pos)?;
            }
            tr.observe_bytes(&data[start..pos]);
            let _ = tr.squeeze_ef();
        }
        let out_start = pos;
        let mut col_eval = [EF::ZERO; OUTER_N_COLS];
        for e in &mut col_eval {
            *e = take_ef(&mut pos)?;
        }
        let mut next_eval = [EF::ZERO; OUTER_N_NEXT];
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
        let mut r0_pow = [0u64; K0];
        for s in 0..K0 {
            let start = pos;
            r0_sc[s][0] = take_ef(&mut pos)?;
            r0_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if cfg.fold_pow[0] > 0 {
                r0_pow[s] = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r0_pow[s]);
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
        let mut r1_pow = [0u64; K1];
        for s in 0..K1 {
            let start = pos;
            r1_sc[s][0] = take_ef(&mut pos)?;
            r1_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if cfg.fold_pow[1] > 0 {
                r1_pow[s] = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r1_pow[s]);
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
        let mut r2_pow = [0u64; K2];
        for s in 0..K2 {
            let start = pos;
            r2_sc[s][0] = take_ef(&mut pos)?;
            r2_sc[s][1] = take_ef(&mut pos)?;
            tr.observe_bytes(&data[start..pos]);
            if cfg.fold_pow[2] > 0 {
                r2_pow[s] = take_u64(&mut pos)?;
                tr.advance_pow_unchecked(r2_pow[s]);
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
            rt0, zc_polys, col_eval, next_eval, sh_polys, sigma_shift,
            r0_sc, r0_pow, rt1, y_ood_0, q0_pow,
            r1_sc, r1_pow, rt2, y_ood_1, q1_pow,
            r2_sc, r2_pow, a_final, fin_sc, q2_pow,
            t0_leaves, t0_sibs, t1_leaves, t1_sibs, t2_leaves, t2_sibs,
        })
    }
}

// ===================================================================== Deg-2 Sumcheck Fold Helper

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
            .min(24);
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
            .min(24);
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

// ===================================================================== Outer Non-ZK M0=19 SHA256-WHIR Prover

pub fn prove_outer_whir(
    outer_tr: &OuterTrace,
    pub_stmt: &PubStmtBytes,
    inner_chal: &InnerChalRv32,
    inner_cfg: InnerWhirConfig,
    cfg: OuterWhirConfig,
) -> (OuterProof, OuterProofStats) {
    let t_total = Instant::now();
    assert_eq!(outer_tr.cells.len(), 1 << M0);

    let pub_stmt_bytes = pub_stmt.to_bytes();
    let inner_chal_bytes = inner_chal.to_bytes();
    assert_eq!(inner_chal_bytes.len(), INNER_CHAL_BYTES);

    // 0. Commit outer trace f0 (base F, 2^19) -> Tree 0 (H = 23, 0 B leaf salts)
    let t0 = Instant::now();
    let mut f0_mono = outer_tr.cells.clone();
    evals_to_monomials_base(&mut f0_mono, M0);
    let tree0 = build_tree0_nonzk(&f0_mono);
    let rt0 = tree0.root();
    let ms_tree0 = t0.elapsed().as_secs_f64() * 1000.0;

    // 1. Transcript init: domainHeader -> observe(PubStmtBytes) -> observe(SHA256(InnerChalRv32)) -> observe(rt0)
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_stmt_bytes);
    tr.observe_bytes(&sha256(&inner_chal_bytes));
    tr.observe_bytes(&rt0);

    // 2. Outer Non-ZK Degree-9 Zerocheck (LOG_ROWS = 13, parallelized across CPU threads!)
    let t_zc = Instant::now();
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; OUTER_LOG_ROWS];
    for t in &mut tau {
        *t = tr.squeeze_ef();
    }
    let precomp = OuterAirPrecomp::new(pub_stmt, inner_chal, inner_cfg);

    let mut cur_tbl: Vec<Vec<EF>> = (0..OUTER_N_COLS)
        .map(|c| {
            (0..OUTER_N_ROWS)
                .map(|r| EF::from_base(outer_tr.get(r, c)))
                .collect()
        })
        .collect();
    let mut nxt_tbl: Vec<Vec<EF>> = (0..OUTER_N_NEXT)
        .map(|c| {
            (0..OUTER_N_ROWS)
                .map(|r| EF::from_base(outer_tr.get(shift_row_outer(r), c)))
                .collect()
        })
        .collect();
    let mut eq_tbl = build_eq_table(&tau);

    let mut r_zc = [EF::ZERO; OUTER_LOG_ROWS];
    let mut zc_polys = [[EF::ZERO; OUTER_DEG_ZC]; OUTER_LOG_ROWS];
    let mut zc_claim = EF::ZERO;

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(24);

    for round in 0..OUTER_LOG_ROWS {
        let half = 1usize << (OUTER_LOG_ROWS - 1 - round);
        let use_threads = if half >= 16 { n_threads.min(half) } else { 1 };
        let chunk = (half + use_threads - 1) / use_threads;

        let partials: Vec<[EF; OUTER_DEG_ZC + 1]> = if use_threads > 1 {
            std::thread::scope(|s| {
                let mut hs = Vec::new();
                for tid in 0..use_threads {
                    let start = tid * chunk;
                    let end = (start + chunk).min(half);
                    if start >= end {
                        continue;
                    }
                    let cur_ref = &cur_tbl;
                    let nxt_ref = &nxt_tbl;
                    let eq_ref = &eq_tbl;
                    let pre_ref = &precomp;
                    let r_zc_snap = r_zc;
                    hs.push(s.spawn(move || {
                        let mut acc = [EF::ZERO; OUTER_DEG_ZC + 1];
                        let mut c0 = [EF::ZERO; OUTER_N_COLS];
                        let mut cd = [EF::ZERO; OUTER_N_COLS];
                        let mut n0 = [EF::ZERO; OUTER_N_NEXT];
                        let mut nd = [EF::ZERO; OUTER_N_NEXT];
                        let mut r_row = [EF::ZERO; OUTER_LOG_ROWS];
                        for b in 0..round {
                            r_row[b] = r_zc_snap[b];
                        }
                        for pair in start..end {
                            let i0 = 2 * pair;
                            let i1 = i0 + 1;
                            for b in (round + 1)..OUTER_LOG_ROWS {
                                r_row[b] = if ((pair >> (b - round - 1)) & 1) == 1 {
                                    EF::ONE
                                } else {
                                    EF::ZERO
                                };
                            }
                            let e0 = eq_ref[i0];
                            let ed = eq_ref[i1].sub(e0);
                            for c in 0..OUTER_N_COLS {
                                let v0 = cur_ref[c][i0];
                                c0[c] = v0;
                                cd[c] = cur_ref[c][i1].sub(v0);
                            }
                            for c in 0..OUTER_N_NEXT {
                                let v0 = nxt_ref[c][i0];
                                n0[c] = v0;
                                nd[c] = nxt_ref[c][i1].sub(v0);
                            }
                            let mut eq_t = e0;
                            let mut cur_t = c0;
                            let mut nxt_t = n0;
                            for t in 0..=OUTER_DEG_ZC {
                                r_row[round] = EF::from_base(F(t as u64));
                                let air_v = eval_outer_air_precomp(&cur_t, &nxt_t, &r_row, pre_ref, alpha_air);
                                acc[t] = acc[t].add(eq_t.mul(air_v));
                                if t < OUTER_DEG_ZC {
                                    eq_t = eq_t.add(ed);
                                    for c in 0..OUTER_N_COLS {
                                        cur_t[c] = cur_t[c].add(cd[c]);
                                    }
                                    for c in 0..OUTER_N_NEXT {
                                        nxt_t[c] = nxt_t[c].add(nd[c]);
                                    }
                                }
                            }
                        }
                        acc
                    }));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            })
        } else {
            let mut acc = [EF::ZERO; OUTER_DEG_ZC + 1];
            let mut r_row = [EF::ZERO; OUTER_LOG_ROWS];
            for b in 0..round {
                r_row[b] = r_zc[b];
            }
            for pair in 0..half {
                let i0 = 2 * pair;
                let i1 = i0 + 1;
                for b in (round + 1)..OUTER_LOG_ROWS {
                    r_row[b] = if ((pair >> (b - round - 1)) & 1) == 1 {
                        EF::ONE
                    } else {
                        EF::ZERO
                    };
                }
                let e0 = eq_tbl[i0];
                let ed = eq_tbl[i1].sub(e0);
                let mut cur_t = [EF::ZERO; OUTER_N_COLS];
                let mut cd = [EF::ZERO; OUTER_N_COLS];
                let mut nxt_t = [EF::ZERO; OUTER_N_NEXT];
                let mut nd = [EF::ZERO; OUTER_N_NEXT];
                for c in 0..OUTER_N_COLS {
                    cur_t[c] = cur_tbl[c][i0];
                    cd[c] = cur_tbl[c][i1].sub(cur_t[c]);
                }
                for c in 0..OUTER_N_NEXT {
                    nxt_t[c] = nxt_tbl[c][i0];
                    nd[c] = nxt_tbl[c][i1].sub(nxt_t[c]);
                }
                let mut eq_t = e0;
                for t in 0..=OUTER_DEG_ZC {
                    r_row[round] = EF::from_base(F(t as u64));
                    let air_v = eval_outer_air_precomp(&cur_t, &nxt_t, &r_row, &precomp, alpha_air);
                    acc[t] = acc[t].add(eq_t.mul(air_v));
                    if t < OUTER_DEG_ZC {
                        eq_t = eq_t.add(ed);
                        for c in 0..OUTER_N_COLS {
                            cur_t[c] = cur_t[c].add(cd[c]);
                        }
                        for c in 0..OUTER_N_NEXT {
                            nxt_t[c] = nxt_t[c].add(nd[c]);
                        }
                    }
                }
            }
            vec![acc]
        };

        let mut ys = [EF::ZERO; OUTER_DEG_ZC + 1];
        for p in partials {
            for t in 0..=OUTER_DEG_ZC {
                ys[t] = ys[t].add(p[t]);
            }
        }
        let coeffs = interpolate_deg9(&ys);
        let mut msg = [EF::ZERO; OUTER_DEG_ZC];
        msg[0] = coeffs[0];
        for d in 2..=OUTER_DEG_ZC {
            msg[d - 1] = coeffs[d];
        }
        zc_polys[round] = msg;
        tr.observe_efs(&msg);
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;

        let mut sum_hi = EF::ZERO;
        for d in 2..=OUTER_DEG_ZC {
            sum_hi = sum_hi.add(coeffs[d]);
        }
        let c1 = zc_claim.sub(coeffs[0].add(coeffs[0])).sub(sum_hi);
        let mut full_c = coeffs;
        full_c[1] = c1;
        zc_claim = eval_poly_deg9_slice(&full_c, ri);

        for c in 0..OUTER_N_COLS {
            let mut nvec = vec![EF::ZERO; half];
            for i in 0..half {
                let v0 = cur_tbl[c][2 * i];
                let v1 = cur_tbl[c][2 * i + 1];
                nvec[i] = v0.add(ri.mul(v1.sub(v0)));
            }
            cur_tbl[c] = nvec;
        }
        for c in 0..OUTER_N_NEXT {
            let mut nvec = vec![EF::ZERO; half];
            for i in 0..half {
                let v0 = nxt_tbl[c][2 * i];
                let v1 = nxt_tbl[c][2 * i + 1];
                nvec[i] = v0.add(ri.mul(v1.sub(v0)));
            }
            nxt_tbl[c] = nvec;
        }
        let mut neq = vec![EF::ZERO; half];
        for i in 0..half {
            let v0 = eq_tbl[2 * i];
            let v1 = eq_tbl[2 * i + 1];
            neq[i] = v0.add(ri.mul(v1.sub(v0)));
        }
        eq_tbl = neq;
    }

    let mut col_eval = [EF::ZERO; OUTER_N_COLS];
    for c in 0..OUTER_N_COLS {
        col_eval[c] = cur_tbl[c][0];
    }
    let mut next_eval = [EF::ZERO; OUTER_N_NEXT];
    for c in 0..OUTER_N_NEXT {
        next_eval[c] = nxt_tbl[c][0];
    }
    let mut out_evals_buf = Vec::with_capacity((OUTER_N_COLS + OUTER_N_NEXT) * 24);
    for e in &col_eval {
        out_evals_buf.extend_from_slice(&e.to_le_bytes());
    }
    for e in &next_eval {
        out_evals_buf.extend_from_slice(&e.to_le_bytes());
    }
    tr.observe_bytes(&out_evals_buf);
    let ms_zc = t_zc.elapsed().as_secs_f64() * 1000.0;

    // 3. Outer Non-ZK Degree-2 Shift Sumcheck (LOG_ROWS = 13)
    let t_sh = Instant::now();
    let beta_sh = tr.squeeze_ef();
    let mut bp = [EF::ONE; OUTER_N_NEXT];
    for c in 1..OUTER_N_NEXT {
        bp[c] = bp[c - 1].mul(beta_sh);
    }
    let mut f_sh = vec![EF::ZERO; OUTER_N_ROWS];
    for r in 0..OUTER_N_ROWS {
        let mut acc = EF::ZERO;
        for c in 0..OUTER_N_NEXT {
            acc = acc.add(bp[c].scale(outer_tr.get(r, c)));
        }
        f_sh[r] = acc;
    }
    let mut t_sh_tbl = build_shift_t_table_13(&r_zc);
    let mut sh_polys = [[EF::ZERO; 2]; OUTER_LOG_ROWS];
    let mut r_sh = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let (sc, _, ri) = fold_deg2_step(&mut f_sh, &mut t_sh_tbl, &mut tr, 0);
        sh_polys[round] = sc;
        r_sh[round] = ri;
    }
    let sigma_shift = f_sh[0];
    tr.observe_ef(sigma_shift);
    let ms_sh = t_sh.elapsed().as_secs_f64() * 1000.0;

    // 4. Combine into initial WHIR polynomial (f_evals, w_evals) of size 2^19
    let t_r0 = Instant::now();
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let eq_zc = build_eq_table(&r_zc);
    let eq_sh = build_eq_table(&r_sh);
    let mut f_evals: Vec<EF> = outer_tr.cells.iter().map(|&x| EF::from_base(x)).collect();
    let mut w_evals = vec![EF::ZERO; 1 << M0];
    let mut gp = EF::ONE;
    for c in 0..OUTER_N_COLS {
        let base = c * OUTER_N_ROWS;
        let b_term = if c < OUTER_N_NEXT {
            eta.mul(bp[c])
        } else {
            EF::ZERO
        };
        for r in 0..OUTER_N_ROWS {
            let mut w = eq_zc[r].mul(gp);
            if c < OUTER_N_NEXT {
                w = w.add(eq_sh[r].mul(b_term));
            }
            w_evals[base + r] = w;
        }
        gp = gp.mul(gamma_col);
    }

    // 5. WHIR Round 0 (K0 = 5, TREE0_H = 23, Q0 = 23)
    let mut r0_sc = [[EF::ZERO; 2]; K0];
    let mut r0_pow = [0u64; K0];
    let mut alphas_0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let (sc, nonce, a) = fold_deg2_step(&mut f_evals, &mut w_evals, &mut tr, cfg.fold_pow[0]);
        r0_sc[s] = sc;
        r0_pow[s] = nonce;
        alphas_0[s] = a;
    }

    let mut f1_mono = f_evals.clone();
    evals_to_monomials_ef(&mut f1_mono, M1);
    let tree1 = build_tree_ef_nonzk(&f1_mono, M1, LOG_N1, K1);
    let rt1 = tree1.root();
    tr.observe_bytes(&rt1);

    let z_ood_0 = tr.squeeze_ef();
    let y_ood_0 = eval_poly_ef(&f1_mono, z_ood_0);
    tr.observe_ef(y_ood_0);

    let q0_pow = tr.grind_pow(cfg.query_pow[0]);
    let mut q0_unique = tr.squeeze_queries(Q0, ((1u32 << TREE0_H) - 1) as u32);
    q0_unique.sort_unstable();
    q0_unique.dedup();
    let gamma_0 = tr.squeeze_ef();

    let w_t23 = F::two_adic_generator(TREE0_H);
    let eq_ood0 = build_eq_table(&pow_vec_ef(z_ood_0, M1));
    for i in 0..(1 << M1) {
        w_evals[i] = w_evals[i].add(gamma_0.mul(eq_ood0[i]));
    }
    let mut g0_p = gamma_0.square();
    for &idx in &q0_unique {
        let u = w_t23.pow(idx as u64);
        let eq_q = build_eq_table(&pow_vec_base(u, M1));
        for i in 0..(1 << M1) {
            w_evals[i] = w_evals[i].add(g0_p.mul(eq_q[i]));
        }
        g0_p = g0_p.mul(gamma_0);
    }
    let ms_whir_r0 = t_r0.elapsed().as_secs_f64() * 1000.0;

    // 6. WHIR Round 1 (K1 = 4, TREE1_H = 23, Q1 = 16)
    let t_r1 = Instant::now();
    let mut r1_sc = [[EF::ZERO; 2]; K1];
    let mut r1_pow = [0u64; K1];
    let mut alphas_1 = [EF::ZERO; K1];
    for s in 0..K1 {
        let (sc, nonce, a) = fold_deg2_step(&mut f_evals, &mut w_evals, &mut tr, cfg.fold_pow[1]);
        r1_sc[s] = sc;
        r1_pow[s] = nonce;
        alphas_1[s] = a;
    }

    let mut f2_mono = f_evals.clone();
    evals_to_monomials_ef(&mut f2_mono, M2);
    let tree2 = build_tree_ef_nonzk(&f2_mono, M2, LOG_N2, K2);
    let rt2 = tree2.root();
    tr.observe_bytes(&rt2);

    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = eval_poly_ef(&f2_mono, z_ood_1);
    tr.observe_ef(y_ood_1);

    let q1_pow = tr.grind_pow(cfg.query_pow[1]);
    let mut q1_unique = tr.squeeze_queries(Q1, ((1u32 << TREE1_H) - 1) as u32);
    q1_unique.sort_unstable();
    q1_unique.dedup();
    let gamma_1 = tr.squeeze_ef();

    let eq_ood1 = build_eq_table(&pow_vec_ef(z_ood_1, M2));
    for i in 0..(1 << M2) {
        w_evals[i] = w_evals[i].add(gamma_1.mul(eq_ood1[i]));
    }
    let mut g1_p = gamma_1.square();
    for &idx in &q1_unique {
        let u = w_t23.pow(idx as u64);
        let eq_q = build_eq_table(&pow_vec_base(u, M2));
        for i in 0..(1 << M2) {
            w_evals[i] = w_evals[i].add(g1_p.mul(eq_q[i]));
        }
        g1_p = g1_p.mul(gamma_1);
    }
    let ms_whir_r1 = t_r1.elapsed().as_secs_f64() * 1000.0;

    // 7. WHIR Round 2 (K2 = 4, TREE2_H = 22, Q2 = 13) + a_final (64 EFs) + Final SC (6 rounds)
    let t_r2 = Instant::now();
    let mut r2_sc = [[EF::ZERO; 2]; K2];
    let mut r2_pow = [0u64; K2];
    for s in 0..K2 {
        let (sc, nonce, _) = fold_deg2_step(&mut f_evals, &mut w_evals, &mut tr, cfg.fold_pow[2]);
        r2_sc[s] = sc;
        r2_pow[s] = nonce;
    }

    let mut f_fin_mono = f_evals.clone();
    evals_to_monomials_ef(&mut f_fin_mono, M_FINAL);
    let a_final: [EF; FINAL_LEN] = f_fin_mono.try_into().unwrap();
    tr.observe_efs(&a_final);

    let mut fin_sc = [[EF::ZERO; 2]; M_FINAL];
    for s in 0..M_FINAL {
        let (sc, _, _) = fold_deg2_step(&mut f_evals, &mut w_evals, &mut tr, 0);
        fin_sc[s] = sc;
    }

    let q2_pow = tr.grind_pow(cfg.query_pow[2]);
    let mut q2_unique = tr.squeeze_queries(Q2, ((1u32 << TREE2_H) - 1) as u32);
    q2_unique.sort_unstable();
    q2_unique.dedup();
    let ms_whir_r2_fin = t_r2.elapsed().as_secs_f64() * 1000.0;

    // 8. Open Tree 0, Tree 1, Tree 2 leaves & pruned siblings
    let t_op = Instant::now();
    let tw0 = precompute_twiddles(M0);
    let t0_leaves: Vec<[F; LEAF0_ELEMS]> = q0_unique
        .iter()
        .map(|&idx| open_tree0_leaf_nonzk(&f0_mono, idx, &tw0))
        .collect();
    let t0_sibs = tree0.open_pruned(&q0_unique);

    let tw1 = precompute_twiddles(M1);
    let t1_leaves: Vec<[EF; LEAF1_ELEMS]> = q1_unique
        .iter()
        .map(|&idx| {
            open_tree_ef_leaf_nonzk(&f1_mono, M1, LOG_N1, K1, idx, &tw1)
                .try_into()
                .unwrap()
        })
        .collect();
    let t1_sibs = tree1.open_pruned(&q1_unique);

    let tw2 = precompute_twiddles(M2);
    let t2_leaves: Vec<[EF; LEAF2_ELEMS]> = q2_unique
        .iter()
        .map(|&idx| {
            open_tree_ef_leaf_nonzk(&f2_mono, M2, LOG_N2, K2, idx, &tw2)
                .try_into()
                .unwrap()
        })
        .collect();
    let t2_sibs = tree2.open_pruned(&q2_unique);
    let ms_openings = t_op.elapsed().as_secs_f64() * 1000.0;

    let proof = OuterProof {
        rt0, zc_polys, col_eval, next_eval, sh_polys, sigma_shift,
        r0_sc, r0_pow, rt1, y_ood_0, q0_pow,
        r1_sc, r1_pow, rt2, y_ood_1, q1_pow,
        r2_sc, r2_pow, a_final, fin_sc, q2_pow,
        t0_leaves, t0_sibs, t1_leaves, t1_sibs, t2_leaves, t2_sibs,
    };

    let raw_len = proof.to_bytes(cfg).len();
    let t0_bytes = q0_unique.len() * LEAF0_ELEMS * 8 + 2 + proof.t0_sibs.len() * 32;
    let t1_bytes = q1_unique.len() * LEAF1_ELEMS * 24 + 2 + proof.t1_sibs.len() * 32;
    let t2_bytes = q2_unique.len() * LEAF2_ELEMS * 24 + 2 + proof.t2_sibs.len() * 32;
    let out_evals_bytes = (OUTER_N_COLS + OUTER_N_NEXT) * 24;
    let final_poly_bytes = FINAL_LEN * 24;
    let head_and_sc_bytes = raw_len - t0_bytes - t1_bytes - t2_bytes - out_evals_bytes - final_poly_bytes;

    let stats = OuterProofStats {
        total_bytes: raw_len,
        head_and_sc_bytes,
        out_evals_bytes,
        final_poly_bytes,
        t0_bytes,
        t1_bytes,
        t2_bytes,
        q0_unique: q0_unique.len(),
        q1_unique: q1_unique.len(),
        q2_unique: q2_unique.len(),
        sib0_count: proof.t0_sibs.len(),
        sib1_count: proof.t1_sibs.len(),
        sib2_count: proof.t2_sibs.len(),
        ms_tree0,
        ms_zc,
        ms_sh,
        ms_whir_r0,
        ms_whir_r1,
        ms_whir_r2_fin,
        ms_openings,
        ms_total: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    (proof, stats)
}

// ===================================================================== Independent Native Outer Verifier

pub fn verify_outer_whir(
    proof: &OuterProof,
    pub_stmt_bytes: &[u8; PUB_STMT_BYTES],
    inner_chal_bytes: &[u8],
    inner_cfg: InnerWhirConfig,
    cfg: OuterWhirConfig,
) -> Result<OuterVerifyDetails, String> {
    // 0. Strict canonical validation on PubStmtBytes (180 B) & InnerChalRv32 (5,069 B)
    let pub_stmt = PubStmtBytes::from_bytes(pub_stmt_bytes)?;
    let inner_chal = InnerChalRv32::from_bytes(inner_chal_bytes)?;

    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(pub_stmt_bytes);
    tr.observe_bytes(&sha256(inner_chal_bytes));
    tr.observe_bytes(&proof.rt0);

    // 1. Outer Deg-9 Zerocheck (LOG_ROWS = 13, Non-ZK, initial claim = 0)
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; OUTER_LOG_ROWS];
    for t in &mut tau {
        *t = tr.squeeze_ef();
    }
    let mut zc_claim = EF::ZERO;
    let mut r_zc = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let msg = &proof.zc_polys[round];
        tr.observe_efs(msg);
        let c0 = msg[0];
        let mut sum_hi = EF::ZERO;
        for d in 2..=OUTER_DEG_ZC {
            sum_hi = sum_hi.add(msg[d - 1]);
        }
        let c1 = zc_claim.sub(c0.add(c0)).sub(sum_hi);
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        let mut full_c = [EF::ZERO; OUTER_DEG_ZC + 1];
        full_c[0] = c0;
        full_c[1] = c1;
        for d in 2..=OUTER_DEG_ZC {
            full_c[d] = msg[d - 1];
        }
        zc_claim = eval_poly_deg9_slice(&full_c, ri);
    }

    let mut out_evals_buf = Vec::with_capacity((OUTER_N_COLS + OUTER_N_NEXT) * 24);
    for e in &proof.col_eval {
        out_evals_buf.extend_from_slice(&e.to_le_bytes());
    }
    for e in &proof.next_eval {
        out_evals_buf.extend_from_slice(&e.to_le_bytes());
    }
    tr.observe_bytes(&out_evals_buf);

    let precomp = OuterAirPrecomp::new(&pub_stmt, &inner_chal, inner_cfg);
    let air_v = eval_outer_air_precomp(&proof.col_eval, &proof.next_eval, &r_zc, &precomp, alpha_air);
    let exp_zc = eval_eq(&tau, &r_zc).mul(air_v);
    if zc_claim != exp_zc {
        return Err("Outer Deg-9 Zerocheck terminal equation failed".to_string());
    }

    // 2. Outer Deg-2 Shift Sumcheck (LOG_ROWS = 13, Non-ZK)
    let beta_sh = tr.squeeze_ef();
    let mut sh_claim = horner_ef(&proof.next_eval, beta_sh);
    let mut r_sh = [EF::ZERO; OUTER_LOG_ROWS];
    for round in 0..OUTER_LOG_ROWS {
        let [c0, c2] = proof.sh_polys[round];
        tr.observe_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = c0.add(ri.mul(c1.add(ri.mul(c2))));
    }
    tr.observe_ef(proof.sigma_shift);
    let t_val = eval_shift_t_13(&r_zc, &r_sh);
    if sh_claim != t_val.mul(proof.sigma_shift) {
        return Err("Outer Shift SC terminal equation failed".to_string());
    }

    // 3. Combine into initial WHIR claim (Non-ZK: 2 terms)
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let sigma_col = horner_ef(&proof.col_eval, gamma_col);
    let mut whir_claim = sigma_col.add(eta.mul(proof.sigma_shift));

    // 4. WHIR Round 0 (K0 = 5, TREE0_H = 23, Q0 = 23)
    let mut alphas_0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let [c0, c2] = proof.r0_sc[s];
        tr.observe_efs(&[c0, c2]);
        if !tr.verify_pow(cfg.fold_pow[0], proof.r0_pow[s]) {
            return Err(format!("Outer R0 fold PoW failed at step {}", s));
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_0[s] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    tr.observe_bytes(&proof.rt1);
    let z_ood_0 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_0);
    if !tr.verify_pow(cfg.query_pow[0], proof.q0_pow) {
        return Err("Outer R0 query PoW failed".to_string());
    }
    let mut q0_unique = tr.squeeze_queries(Q0, ((1u32 << TREE0_H) - 1) as u32);
    q0_unique.sort_unstable();
    q0_unique.dedup();
    let gamma_0 = tr.squeeze_ef();

    if proof.t0_leaves.len() != q0_unique.len() {
        return Err("Tree 0 leaf count mismatch".to_string());
    }
    let mut t0_pairs = Vec::with_capacity(q0_unique.len());
    let mut sum_s0 = EF::ZERO;
    let mut g0_p = gamma_0.square();
    for (j, &idx) in q0_unique.iter().enumerate() {
        let leaf = &proof.t0_leaves[j];
        let mut lb = [0u8; LEAF0_ELEMS * 8];
        for k in 0..LEAF0_ELEMS {
            lb[8 * k..8 * k + 8].copy_from_slice(&leaf[k].to_le_bytes());
        }
        t0_pairs.push((idx, hash_leaf(&lb)));
        let fv = fold_leaf_base_k5(leaf, idx, &alphas_0);
        sum_s0 = sum_s0.add(g0_p.mul(fv));
        g0_p = g0_p.mul(gamma_0);
    }
    if !verify_pruned(TREE0_H, &proof.rt0, &t0_pairs, &proof.t0_sibs) {
        return Err("Outer Tree 0 pruned Merkle multiproof failed".to_string());
    }
    whir_claim = whir_claim.add(gamma_0.mul(proof.y_ood_0)).add(sum_s0);

    // 5. WHIR Round 1 (K1 = 4, TREE1_H = 23, Q1 = 16)
    let mut alphas_1 = [EF::ZERO; K1];
    for s in 0..K1 {
        let [c0, c2] = proof.r1_sc[s];
        tr.observe_efs(&[c0, c2]);
        if !tr.verify_pow(cfg.fold_pow[1], proof.r1_pow[s]) {
            return Err(format!("Outer R1 fold PoW failed at step {}", s));
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_1[s] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    tr.observe_bytes(&proof.rt2);
    let z_ood_1 = tr.squeeze_ef();
    tr.observe_ef(proof.y_ood_1);
    if !tr.verify_pow(cfg.query_pow[1], proof.q1_pow) {
        return Err("Outer R1 query PoW failed".to_string());
    }
    let mut q1_unique = tr.squeeze_queries(Q1, ((1u32 << TREE1_H) - 1) as u32);
    q1_unique.sort_unstable();
    q1_unique.dedup();
    let gamma_1 = tr.squeeze_ef();

    if proof.t1_leaves.len() != q1_unique.len() {
        return Err("Tree 1 leaf count mismatch".to_string());
    }
    let mut t1_pairs = Vec::with_capacity(q1_unique.len());
    let mut sum_s1 = EF::ZERO;
    let mut g1_p = gamma_1.square();
    for (j, &idx) in q1_unique.iter().enumerate() {
        let leaf = &proof.t1_leaves[j];
        let mut lb = [0u8; LEAF1_ELEMS * 24];
        for k in 0..LEAF1_ELEMS {
            lb[24 * k..24 * k + 24].copy_from_slice(&leaf[k].to_le_bytes());
        }
        t1_pairs.push((idx, hash_leaf(&lb)));
        let fv = fold_leaf_ef(leaf, idx, &alphas_1, LOG_N1);
        sum_s1 = sum_s1.add(g1_p.mul(fv));
        g1_p = g1_p.mul(gamma_1);
    }
    if !verify_pruned(TREE1_H, &proof.rt1, &t1_pairs, &proof.t1_sibs) {
        return Err("Outer Tree 1 pruned Merkle multiproof failed".to_string());
    }
    whir_claim = whir_claim.add(gamma_1.mul(proof.y_ood_1)).add(sum_s1);

    // 6. WHIR Round 2 (K2 = 4, TREE2_H = 22, Q2 = 13) + a_final + Final SC (6 rounds)
    let mut alphas_2 = [EF::ZERO; K2];
    for s in 0..K2 {
        let [c0, c2] = proof.r2_sc[s];
        tr.observe_efs(&[c0, c2]);
        if !tr.verify_pow(cfg.fold_pow[2], proof.r2_pow[s]) {
            return Err(format!("Outer R2 fold PoW failed at step {}", s));
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_2[s] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    tr.observe_efs(&proof.a_final);

    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let [c0, c2] = proof.fin_sc[s];
        tr.observe_efs(&[c0, c2]);
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha_fin[s] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    if !tr.verify_pow(cfg.query_pow[2], proof.q2_pow) {
        return Err("Outer R2 query PoW failed".to_string());
    }
    let mut q2_unique = tr.squeeze_queries(Q2, ((1u32 << TREE2_H) - 1) as u32);
    q2_unique.sort_unstable();
    q2_unique.dedup();

    if proof.t2_leaves.len() != q2_unique.len() {
        return Err("Tree 2 leaf count mismatch".to_string());
    }
    let w_t22 = F::two_adic_generator(TREE2_H);
    let mut t2_pairs = Vec::with_capacity(q2_unique.len());
    for (j, &idx) in q2_unique.iter().enumerate() {
        let leaf = &proof.t2_leaves[j];
        let mut lb = [0u8; LEAF2_ELEMS * 24];
        for k in 0..LEAF2_ELEMS {
            lb[24 * k..24 * k + 24].copy_from_slice(&leaf[k].to_le_bytes());
        }
        t2_pairs.push((idx, hash_leaf(&lb)));
        let fv = fold_leaf_ef(leaf, idx, &alphas_2, LOG_N2);
        let u = w_t22.pow(idx as u64);
        let exp = eval_poly_at_base(&proof.a_final, u);
        if fv != exp {
            return Err(format!("Outer Tree 2 fold != a_final(u_j) at query {} (idx {})", j, idx));
        }
    }
    if !verify_pruned(TREE2_H, &proof.rt2, &t2_pairs, &proof.t2_sibs) {
        return Err("Outer Tree 2 pruned Merkle multiproof failed".to_string());
    }

    // 7. Terminal WHIR equation: whir_claim == w_final * eval_final_mle(a_final, alpha_fin)
    let mut z_full = [EF::ZERO; M0];
    z_full[0..K0].copy_from_slice(&alphas_0);
    z_full[K0..K0 + K1].copy_from_slice(&alphas_1);
    z_full[K0 + K1..K0 + K1 + K2].copy_from_slice(&alphas_2);
    z_full[K0 + K1 + K2..M0].copy_from_slice(&alpha_fin);
    let z1 = &z_full[K0..M0];
    let z2 = &z_full[K0 + K1..M0];
    let w_t23 = F::two_adic_generator(TREE0_H);

    let mut w_final = eval_w0_rec(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    w_final = w_final.add(gamma_0.mul(eval_eq(&pow_vec_ef(z_ood_0, M1), z1)));
    let mut g0_w = gamma_0.square();
    for &idx in &q0_unique {
        let u = w_t23.pow(idx as u64);
        w_final = w_final.add(g0_w.mul(eval_eq(&pow_vec_base(u, M1), z1)));
        g0_w = g0_w.mul(gamma_0);
    }
    w_final = w_final.add(gamma_1.mul(eval_eq(&pow_vec_ef(z_ood_1, M2), z2)));
    let mut g1_w = gamma_1.square();
    for &idx in &q1_unique {
        let u = w_t23.pow(idx as u64);
        w_final = w_final.add(g1_w.mul(eval_eq(&pow_vec_base(u, M2), z2)));
        g1_w = g1_w.mul(gamma_1);
    }

    let f_final = eval_final_mle(&proof.a_final, &alpha_fin);
    if whir_claim != w_final.mul(f_final) {
        return Err("Outer WHIR terminal equation failed".to_string());
    }

    Ok(OuterVerifyDetails {
        alpha_air,
        r_zc,
        r_sh,
        air_v,
        inpub: precomp.inpub,
    })
}

// ===================================================================== Binary + JSON Artifact Exporter

fn fmt_f_hex(v: F) -> String {
    format!("\"0x{:016x}\"", v.0)
}

fn fmt_ef_json(v: EF) -> String {
    format!("[{}, {}, {}]", fmt_f_hex(v.0[0]), fmt_f_hex(v.0[1]), fmt_f_hex(v.0[2]))
}

fn fmt_ef_slice_json(vs: &[EF]) -> String {
    let parts: Vec<String> = vs.iter().map(|&v| fmt_ef_json(v)).collect();
    format!("[{}]", parts.join(", "))
}

pub fn ctx_lanes_from_hash(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let mut v = 0u64;
        for i in (0..7).rev() {
            v = (v << 8) | (h[7 * k + i] as u64);
        }
        out[k] = F(v);
    }
    out
}

pub fn export_outer_proof_files(
    out_dir: &Path,
    program_name: &str,
    proof: &OuterProof,
    pub_stmt: &PubStmtBytes,
    inner_chal_bytes: &[u8],
    inner_cfg: InnerWhirConfig,
    cfg: OuterWhirConfig,
    stats: &OuterProofStats,
    details: &OuterVerifyDetails,
    inner_prove_ms: f64,
    inner_verify_ms: f64,
    outer_trace_ms: f64,
    outer_verify_ms: f64,
) -> Result<(), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("create_dir_all failed: {}", e))?;
    let raw_proof = proof.to_bytes(cfg);
    let pub_stmt_bytes = pub_stmt.to_bytes();
    let ctx32 = &pub_stmt_bytes[148..180];

    fs::write(out_dir.join("outer_proof.bin"), &raw_proof)
        .map_err(|e| format!("write outer_proof.bin: {}", e))?;
    fs::write(out_dir.join("pub_stmt.bin"), &pub_stmt_bytes)
        .map_err(|e| format!("write pub_stmt.bin: {}", e))?;
    fs::write(out_dir.join("ctx32.bin"), ctx32)
        .map_err(|e| format!("write ctx32.bin: {}", e))?;
    fs::write(out_dir.join("inner_chal.bin"), inner_chal_bytes)
        .map_err(|e| format!("write inner_chal.bin: {}", e))?;

    let inp = &details.inpub;
    let json = format!(
        concat!(
            "{{\n",
            "  \"schema\": \"rec3-rv32im-outer-whir-v1\",\n",
            "  \"program\": \"{}\",\n",
            "  \"params\": {{\n",
            "    \"m0\": {}, \"lb0\": {}, \"k\": [{}, {}, {}], \"q\": [{}, {}, {}], \"m_fin\": {}, \"tree_h\": [{}, {}, {}],\n",
            "    \"n_rows\": {}, \"n_cols\": {}, \"n_next\": {}, \"deg_zc\": {}, \"n_constraints\": {}, \"salt_bytes\": {}, \"zk\": false, \"gkr\": false,\n",
            "    \"outer_fold_pow\": [{}, {}, {}], \"outer_query_pow\": [{}, {}, {}],\n",
            "    \"inner_fold_pow\": [{}, {}], \"inner_query_pow\": [{}, {}]\n",
            "  }},\n",
            "  \"sizes\": {{\n",
            "    \"outer_proof_bytes\": {},\n",
            "    \"pub_stmt_bytes\": {},\n",
            "    \"inner_chal_bytes\": {},\n",
            "    \"head_and_sc_bytes\": {},\n",
            "    \"out_evals_bytes\": {},\n",
            "    \"final_poly_bytes\": {},\n",
            "    \"tree0_bytes\": {}, \"tree1_bytes\": {}, \"tree2_bytes\": {},\n",
            "    \"q0_unique\": {}, \"q1_unique\": {}, \"q2_unique\": {},\n",
            "    \"sib0_count\": {}, \"sib1_count\": {}, \"sib2_count\": {}\n",
            "  }},\n",
            "  \"timings_ms\": {{\n",
            "    \"inner_prove\": {:.2},\n",
            "    \"inner_verify\": {:.2},\n",
            "    \"outer_trace\": {:.2},\n",
            "    \"outer_tree0\": {:.2},\n",
            "    \"outer_zc\": {:.2},\n",
            "    \"outer_sh\": {:.2},\n",
            "    \"outer_whir_r0\": {:.2},\n",
            "    \"outer_whir_r1\": {:.2},\n",
            "    \"outer_whir_r2_fin\": {:.2},\n",
            "    \"outer_openings\": {:.2},\n",
            "    \"outer_prove_total\": {:.2},\n",
            "    \"outer_verify\": {:.2},\n",
            "    \"e2e_prove_total\": {:.2}\n",
            "  }},\n",
            "  \"parity\": {{\n",
            "    \"alpha_air\": {},\n",
            "    \"air_v\": {},\n",
            "    \"r_zc\": {},\n",
            "    \"r_sh\": {},\n",
            "    \"col_eval\": {},\n",
            "    \"next_eval\": {},\n",
            "    \"inpub\": {{\n",
            "      \"air_v_pub\": {},\n",
            "      \"leaf_v_pub\": {},\n",
            "      \"eq_lu_pub\": {},\n",
            "      \"eq_gkr_pub\": {},\n",
            "      \"t_shift_pub\": {},\n",
            "      \"sig_col_pub\": {},\n",
            "      \"sig_next_pub\": {},\n",
            "      \"w0_pub\": {},\n",
            "      \"w_ood_pub\": {},\n",
            "      \"sum_w0_pub\": {},\n",
            "      \"w_final_pub\": {},\n",
            "      \"f_fin_pub\": {},\n",
            "      \"w_final_f_fin_pub\": {}\n",
            "    }}\n",
            "  }},\n",
            "  \"pub_stmt_hex\": \"{}\",\n",
            "  \"ctx32_hex\": \"{}\",\n",
            "  \"inner_chal_hex\": \"{}\",\n",
            "  \"inner_chal_sha256_hex\": \"{}\",\n",
            "  \"outer_proof_hex\": \"{}\"\n",
            "}}\n"
        ),
        program_name,
        M0, LB0, K0, K1, K2, Q0, Q1, Q2, M_FINAL, TREE0_H, TREE1_H, TREE2_H,
        OUTER_N_ROWS, OUTER_N_COLS, OUTER_N_NEXT, OUTER_DEG_ZC, OUTER_AIR_N_CONSTRAINTS, SALT_BYTES,
        cfg.fold_pow[0], cfg.fold_pow[1], cfg.fold_pow[2],
        cfg.query_pow[0], cfg.query_pow[1], cfg.query_pow[2],
        inner_cfg.fold_pow[0], inner_cfg.fold_pow[1],
        inner_cfg.query_pow[0], inner_cfg.query_pow[1],
        stats.total_bytes, PUB_STMT_BYTES, INNER_CHAL_BYTES,
        stats.head_and_sc_bytes, stats.out_evals_bytes, stats.final_poly_bytes,
        stats.t0_bytes, stats.t1_bytes, stats.t2_bytes,
        stats.q0_unique, stats.q1_unique, stats.q2_unique,
        stats.sib0_count, stats.sib1_count, stats.sib2_count,
        inner_prove_ms, inner_verify_ms, outer_trace_ms,
        stats.ms_tree0, stats.ms_zc, stats.ms_sh, stats.ms_whir_r0, stats.ms_whir_r1, stats.ms_whir_r2_fin,
        stats.ms_openings, stats.ms_total, outer_verify_ms,
        inner_prove_ms + inner_verify_ms + outer_trace_ms + stats.ms_total,
        fmt_ef_json(details.alpha_air),
        fmt_ef_json(details.air_v),
        fmt_ef_slice_json(&details.r_zc),
        fmt_ef_slice_json(&details.r_sh),
        fmt_ef_slice_json(&proof.col_eval),
        fmt_ef_slice_json(&proof.next_eval),
        fmt_ef_json(inp.air_v_pub),
        fmt_ef_json(inp.leaf_v_pub),
        fmt_ef_json(inp.eq_lu_pub),
        fmt_ef_slice_json(&inp.eq_gkr_pub),
        fmt_ef_json(inp.t_shift_pub),
        fmt_ef_json(inp.sig_col_pub),
        fmt_ef_json(inp.sig_next_pub),
        fmt_ef_json(inp.w0_pub),
        fmt_ef_json(inp.w_ood_pub),
        fmt_ef_json(inp.sum_w0_pub),
        fmt_ef_json(inp.w_final_pub),
        fmt_ef_json(inp.f_fin_pub),
        fmt_ef_json(inp.w_final_f_fin_pub),
        hex_encode(&pub_stmt_bytes),
        hex_encode(ctx32),
        hex_encode(inner_chal_bytes),
        hex_encode(&sha256(inner_chal_bytes)),
        hex_encode(&raw_proof),
    );
    fs::write(out_dir.join("outer_proof.json"), json)
        .map_err(|e| format!("write outer_proof.json: {}", e))?;
    Ok(())
}

// ===================================================================== Comprehensive E2E & 32-Mutation Adversarial Suite

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_rv32im::{load_guest_instance, prove_inner_rv32im, verify_inner_rv32im, ProofDefect};
    use crate::outer_air::{build_outer_trace, check_outer_trace_all_rows, tr_perm_start, verify_outer_air_degree_le_9};

    #[test]
    fn test_outer_whir_e2e_fib_and_rollup_and_35_adversarial_mutations() {
        let in_cfg = InnerWhirConfig::DEV_POW8;
        let out_cfg = OuterWhirConfig::DEV_POW8;

        for prog in ["fib", "rollup"] {
            let (_elf, _exec, stmt, trace) = load_guest_instance(prog);

            let t_in = Instant::now();
            let in_proof = prove_inner_rv32im(&trace, &stmt, 146965675547963, in_cfg, ProofDefect::None);
            let inner_ms = t_in.elapsed().as_secs_f64() * 1000.0;
            let vt = verify_inner_rv32im(&in_proof, &stmt, in_cfg).expect("inner verify failed");

            let t_tr = Instant::now();
            let outer_tr = build_outer_trace(&in_proof, &vt, &stmt, in_cfg);
            let trace_ms = t_tr.elapsed().as_secs_f64() * 1000.0;

            let pre = OuterAirPrecomp::new(&vt.pub_stmt, &vt.inner_chal, in_cfg);
            if prog == "fib" {
                verify_outer_air_degree_le_9(&pre).expect("degree > 9!");
            }
            check_outer_trace_all_rows(&outer_tr, &pre).expect("honest outer trace failed!");

            let (out_proof, stats) = prove_outer_whir(&outer_tr, &vt.pub_stmt, &vt.inner_chal, in_cfg, out_cfg);

            // Binary round-trip check
            let raw = out_proof.to_bytes(out_cfg);
            let decoded = OuterProof::from_bytes(&raw, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, out_cfg)
                .expect("OuterProof::from_bytes failed");
            assert_eq!(out_proof, decoded);

            // Independent native outer verification
            let t_v = Instant::now();
            let details = verify_outer_whir(&decoded, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg)
                .unwrap_or_else(|e| panic!("[{}] honest outer verify failed: {}", prog, e));
            let verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;

            assert_eq!(details.inpub.air_v_pub, vt.air_eval);
            assert_eq!(details.inpub.leaf_v_pub, vt.leaf_eval);
            assert_eq!(details.inpub.w_final_pub, vt.w_final_val);
            assert_eq!(details.inpub.f_fin_pub, vt.f_fin_val);

            eprintln!(
                "[REC3-OUTER-POW8 {}] proof={} B (head={} evals={} fin={} t0={} t1={} t2={}) | in={:.0}ms tr={:.0}ms out={:.0}ms (t0={:.0} zc={:.0} sh={:.0} r0={:.0} r1={:.0} r2={:.0} op={:.0}) | ver={:.2}ms",
                prog,
                stats.total_bytes, stats.head_and_sc_bytes, stats.out_evals_bytes, stats.final_poly_bytes,
                stats.t0_bytes, stats.t1_bytes, stats.t2_bytes,
                inner_ms, trace_ms, stats.ms_total,
                stats.ms_tree0, stats.ms_zc, stats.ms_sh, stats.ms_whir_r0, stats.ms_whir_r1, stats.ms_whir_r2_fin,
                stats.ms_openings, verify_ms,
            );

            // Run 35+ adversarial mutations on rollup_transfer.elf!
            if prog == "rollup" {
                let mut caught = 0usize;

                // --- Group 1: 18 Outer AIR Trace-Region Mutations (all MUST fail check_outer_trace_all_rows!) ---
                let trace_muts: Vec<(&str, usize, usize)> = vec![
                    ("1. T0 leaf cell", 1, 0),
                    ("2. T0 Merkle sibling", 31, 5),
                    ("3. T0 Merkle trit", 30, 31),
                    ("4. T0 fold_acc", 5, 16),
                    ("5. T0 y0", 0, 24),
                    ("6. T0 acc_s0", 19 * 256 + 95, 21),
                    ("7. T1 a_final u1", 128, 32),
                    ("8. T1 leaf cell", 128 + 2, 0),
                    ("9. T1 Merkle sibling", 128 + 47, 5),
                    ("10. ELF ROM word", 20 * 256 + 1, 2),
                    ("11. ELF init word", 24 * 256 + 56, 9),
                    ("12. ELF PROG_HASH_GL16 S-box", 26 * 256 + 20, 48),
                    ("13. GKR Layer 0 inv_den0", tr_perm_start(5) + 4, 16),
                    ("14. GKR Layer 1 SC poly", tr_perm_start(8), 0),
                    ("15. GKR Layer 2 child", tr_perm_start(19), 0),
                    ("16. ZC SC round 0", tr_perm_start(103), 0),
                    ("17. SH SC round 0", tr_perm_start(150), 0),
                    ("18. WHIR R0 fold PoW limb", 30 * 256 + 134, 32),
                    ("19. WHIR q0Idx limb", 30 * 256 + 188, 32),
                    ("20. WHIR R1 fold PoW limb", 31 * 256 + 6, 48),
                    ("21. WHIR q1Idx limb", 31 * 256 + 117, 32),
                    ("22. WHIR terminal claim", tr_perm_start(188) + 4, 16),
                ];
                for (label, row, col) in trace_muts {
                    let mut bad_tr = outer_tr.clone();
                    bad_tr.set(row, col, bad_tr.get(row, col).add(F::ONE));
                    assert!(
                        check_outer_trace_all_rows(&bad_tr, &pre).is_err(),
                        "Trace mutation '{}' was NOT caught by Outer AIR!",
                        label
                    );
                    caught += 1;
                }

                // Prove a tampered outer trace end-to-end -> MUST fail outer WHIR Zerocheck!
                {
                    let mut bad_tr = outer_tr.clone();
                    bad_tr.set(tr_perm_start(5) + 4, 16, bad_tr.get(tr_perm_start(5) + 4, 16).add(F::ONE)); // bad inv_den0
                    let (bad_p, _) = prove_outer_whir(&bad_tr, &vt.pub_stmt, &vt.inner_chal, in_cfg, out_cfg);
                    assert!(
                        verify_outer_whir(&bad_p, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err(),
                        "Tampered outer trace (bad GKR inv_den0) passed outer WHIR!"
                    );
                    caught += 1;
                }

                // --- Group 2: 5 PubStmtBytes Mutations ---
                // 24. PROG_HASH_GL16
                {
                    let mut bs = vt.pub_stmt.clone();
                    bs.prog_hash_gl16[0] = bs.prog_hash_gl16[0].add(F::ONE);
                    assert!(verify_outer_whir(&out_proof, &bs.to_bytes(), &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 25. pc_init
                {
                    let mut bs = vt.pub_stmt.clone();
                    bs.pc_init = bs.pc_init.wrapping_add(4);
                    assert!(verify_outer_whir(&out_proof, &bs.to_bytes(), &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 26. exit_code
                {
                    let mut bs = vt.pub_stmt.clone();
                    bs.exit_code = 1;
                    assert!(verify_outer_whir(&out_proof, &bs.to_bytes(), &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 27. pub_out
                {
                    let mut bs = vt.pub_stmt.clone();
                    bs.pub_out[0].1 = bs.pub_out[0].1.wrapping_add(1);
                    assert!(verify_outer_whir(&out_proof, &bs.to_bytes(), &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 28. ctx
                {
                    let mut bs = vt.pub_stmt.clone();
                    bs.ctx[0] = bs.ctx[0].add(F::ONE);
                    assert!(verify_outer_whir(&out_proof, &bs.to_bytes(), &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }

                // --- Group 3: 6 InnerChalRv32 Mutations (both outer AIR AND outer WHIR!) ---
                // 29. col_eval
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.col_eval[0] = bc.col_eval[0].add(EF::ONE);
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 30. pub_elf
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.pub_elf[1] = bc.pub_elf[1].add(EF::ONE);
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 31. gkr_r
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.gkr_r[10] = bc.gkr_r[10].add(EF::ONE);
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 32. a_final_in
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.a_final_in[0] = bc.a_final_in[0].add(EF::ONE);
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 33. q0_idx
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.q0_idx[0] ^= 1;
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 34. q1_idx
                {
                    let mut bc = vt.inner_chal.clone();
                    bc.q1_idx[0] ^= 1;
                    assert!(check_outer_trace_all_rows(&outer_tr, &OuterAirPrecomp::new(&vt.pub_stmt, &bc, in_cfg)).is_err());
                    assert!(verify_outer_whir(&out_proof, &vt.pub_stmt_bytes, &bc.to_bytes(), in_cfg, out_cfg).is_err());
                    caught += 1;
                }

                // --- Group 4: 7 OuterProof Mutations (ZC, SH, WHIR, PoW, Tree0/1/2) ---
                // 35. ZC poly
                {
                    let mut bp = out_proof.clone();
                    bp.zc_polys[0][0] = bp.zc_polys[0][0].add(EF::ONE);
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 36. SH poly
                {
                    let mut bp = out_proof.clone();
                    bp.sh_polys[0][0] = bp.sh_polys[0][0].add(EF::ONE);
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 37. WHIR R0 fold PoW
                {
                    let mut bp = out_proof.clone();
                    bp.r0_pow[0] = bp.r0_pow[0].wrapping_add(1);
                    while verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_ok() {
                        bp.r0_pow[0] = bp.r0_pow[0].wrapping_add(1);
                    }
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 38. WHIR a_final
                {
                    let mut bp = out_proof.clone();
                    bp.a_final[0] = bp.a_final[0].add(EF::ONE);
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 39. Outer Tree 0 leaf
                {
                    let mut bp = out_proof.clone();
                    bp.t0_leaves[0][0] = bp.t0_leaves[0][0].add(F::ONE);
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 40. Outer Tree 1 leaf
                {
                    let mut bp = out_proof.clone();
                    bp.t1_leaves[0][0] = bp.t1_leaves[0][0].add(EF::ONE);
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }
                // 41. Outer Tree 2 sibling
                {
                    let mut bp = out_proof.clone();
                    bp.t2_sibs[0][0] ^= 1;
                    assert!(verify_outer_whir(&bp, &vt.pub_stmt_bytes, &vt.inner_chal_bytes, in_cfg, out_cfg).is_err());
                    caught += 1;
                }

                assert_eq!(caught, 41);
                eprintln!("[REC3-ADVERSARIAL] {}/{} adversarial mutations REJECTED (100%)!", caught, caught);
            }
        }
    }
}
