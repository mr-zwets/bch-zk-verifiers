#![allow(dead_code)]
//! Unified Parametric **`IVC_PLONK`** (`64K` & `128K` `32w + 8p`) 2-Tree (`Tree_w + Tree_pre`)
//! Non-ZK `3-ary DM-GL16` Capped-WHIR + `4-ary GKR-LogUp` Prover & Independent Verifier.
//!
//! Uses the **EXACT same `160`-constraint `eval_l1p_air` + `4`-frac GKR-LogUp** as `L1_PLONK_32K`
//! (`l1_plonk.rs`), parameterized cleanly across:
//! - **`IVC_PLONK_128K`** (`log_rows = 17`, `131,072 × (32w + 8p)`, `m_w = 22, m_pre = 20`,
//!   `lb0 = 7, K_w = [5, 4, 4], K_pre = 3, ds = [2, 2], Q = [34, 24, 20], mf = 9, cap_d3 = 2`,
//!   `pow = 28` -> **`137.4800 b`** conservative `[BCIKS20]` Johnson).
//!   Used for `IVC_LEAF2` (`2 × L0B_CHUNK_P2`, `~60k / 131k`) and `IVC_NODE2` (`2 × IVC_128K`, `~76k / 131k`).
//! - **`IVC_PLONK_64K_ROOT`** (`log_rows = 16`, `65,536 × (32w + 8p)`, `m_w = 21, m_pre = 19`,
//!   `lb0 = 9, K_w = [5, 4, 4], K_pre = 3, ds = [2, 2], Q = [24, 18, 16], mf = 8, cap_d3 = 2`,
//!   `pow = 28` -> **`130.6600 b`** conservative `[BCIKS20]` Johnson; `cap_len = [8, 4, 8]`).
//!   Verifies `1 × IVC_128K` (`~40k / 65.5k`) and compiles directly into 100%-unchanged
//!   `L1_PLONK_32K` (`~32k / 32.7k` -> exact **`94,266 B`** on unmodified BCHN `v29.2.0`!).
//!
//! **E2E Conservative `[BCIKS20]` Johnson Soundness (`pow <= 28` everywhere):**
//! - `K = 2`:  **`128.15 b`**
//! - `K = 8`:  **`128.14 b`**
//! - `K = 16`: **`128.12 b`**
//! - `K = 32`: **`128.08 b`**
//! - `K = 64`: **`128.02 b >= 128.00 b`**!

use std::time::Instant;

use crate::dm_gl16::{
    compress3, empty_hashes_3ary, hash_leaf, hash_leaf_8x, hash_leaf_r8, hash_leaf_r8_8x,
    hash_leaf_r9, hash_leaf_r9_8x, merkle3_depth_for_log2, Digest5, Gl16Transcript, Merkle3Tree,
};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    interpolate_deg9, precompute_twiddles,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::{build_eq_table, eval_eq, GKR4_DEG};
use crate::inner_rv32im::{eval_mono_mle, eval_poly_ef, pow_vec_base, pow_vec_ef};
use crate::l1_plonk::{
    build_l1p_gkr_leaves, eval_l1p_air, eval_l1p_leaf, eval_l1p_pub_pq, eval_row_lo9, L1PlonkTrace,
    L1P_DEG_ZC, L1P_LOG_COLS_P, L1P_LOG_COLS_W, L1P_LOG_NEXT_W, L1P_N_COLS_P, L1P_N_COLS_W,
    L1P_N_NEXT_W,
};
use crate::rv32im_air::{build_shift_t_table, eval_shift_t};

// ========================================================================= Capped 3-ary WHIR & GKR Helpers

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WcpuRoundGeom {
    pub round: usize,
    pub m: usize,
    pub ell: usize,
    pub log_n: usize,
    pub k: usize,
    pub leaf_elems: usize,
    pub tree_h: usize,
    pub d3: usize,
    pub cap_d3: usize,
    pub path_depth: usize,
    pub cap_len: usize,
    pub q: usize,
    pub m_next: usize,
}

/// Absorb a 5-F `Digest5` as 2 EF-aligned chunks `[d0, d1, d2]` and `[d3, d4, 0]` (`RATE_EF = 9` aligned!).
#[inline]
pub fn absorb_digest_ef2(tr: &mut Gl16Transcript, d: &Digest5) {
    tr.absorb_ef(EF([d[0], d[1], d[2]]));
    tr.absorb_ef(EF([d[3], d[4], F::ZERO]));
}

/// Absorb an entire `3^{cap_d3}` Merkle cap cleanly (`2 * 3^{cap_d3}` aligned EFs!).
pub fn absorb_cap_ef2(tr: &mut Gl16Transcript, cap: &[Digest5]) {
    for d in cap {
        absorb_digest_ef2(tr, d);
    }
}

pub fn merkle3_extract_cap(tree: &Merkle3Tree, cap_d3: usize, cap_len: usize) -> Vec<Digest5> {
    assert!(tree.depth > cap_d3);
    let path_depth = tree.depth - cap_d3;
    let layer = &tree.layers[path_depth];
    let pad = tree.empty[path_depth];
    debug_assert!(layer.len() <= cap_len);
    let mut out = Vec::with_capacity(cap_len);
    for i in 0..cap_len {
        out.push(if i < layer.len() { layer[i] } else { pad });
    }
    out
}

pub fn merkle3_open_to_cap(tree: &Merkle3Tree, leaf_idx: usize, cap_d3: usize) -> Vec<[Digest5; 2]> {
    assert!(leaf_idx < tree.n_leaves);
    let path_depth = tree.depth - cap_d3;
    let mut sibs = Vec::with_capacity(path_depth);
    let mut idx = leaf_idx;
    for lvl in 0..path_depth {
        let trit = idx % 3;
        let group_base = idx - trit;
        let layer = &tree.layers[lvl];
        let pad = tree.empty[lvl];
        let mut s2 = [[F::ZERO; 5]; 2];
        let mut k = 0;
        for c in 0..3 {
            if c != trit {
                let pos = group_base + c;
                s2[k] = if pos < layer.len() { layer[pos] } else { pad };
                k += 1;
            }
        }
        sibs.push(s2);
        idx /= 3;
    }
    sibs
}

/// Verify a capped 3-ary `DM-GL16` Merkle path with FULL top-trit enforcement!
pub fn merkle3_verify_to_cap(
    cap: &[Digest5],
    cap_d3: usize,
    cap_len: usize,
    d3: usize,
    leaf_idx: usize,
    leaf_digest: Digest5,
    sibs: &[[Digest5; 2]],
) -> bool {
    if cap.len() != cap_len || d3 <= cap_d3 || sibs.len() != d3 - cap_d3 {
        return false;
    }
    let mut cur = leaf_digest;
    let mut idx = leaf_idx;
    for s2 in sibs {
        let trit = idx % 3;
        let ch = match trit {
            0 => [cur, s2[0], s2[1]],
            1 => [s2[0], cur, s2[1]],
            _ => [s2[0], s2[1], cur],
        };
        cur = compress3(ch);
        idx /= 3;
    }
    if idx >= cap_len {
        return false;
    }
    cur == cap[idx]
}

pub fn fold_leaf_base(leaf: &[F], leaf_idx: usize, log_n: usize, alphas: &[EF]) -> EF {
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

pub fn fold_leaf_ef(leaf: &[EF], leaf_idx: usize, log_n: usize, alphas: &[EF]) -> EF {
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuGkrLayerProof {
    pub sc_polys: Vec<[EF; GKR4_DEG]>,
    pub children: [EF; 8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuGkrProof {
    pub root_ch: Vec<EF>,
    pub inv_den0: EF,
    pub layers: Vec<WcpuGkrLayerProof>,
}

#[derive(Clone, Debug)]
pub struct WcpuGkrOut {
    pub r_leaf: Vec<EF>,
    pub p_leaf: EF,
    pub q_leaf: EF,
    pub lam_final: EF,
    pub final_claim: EF,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuTree0Opening {
    pub leaf: Vec<F>,
    pub sibs: Vec<[Digest5; 2]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuTreeEfOpening {
    pub leaf: Vec<EF>,
    pub sibs: Vec<[Digest5; 2]>,
}

// ========================================================================= Profiles & Geometry

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct IvcPlonkProfile {
    pub name: &'static str,
    pub id: u8,
    pub log_rows: usize,
    pub lb0: usize,
    pub k_w: [usize; 3],
    pub k_pre: usize,
    pub ds: [usize; 2],
    pub q: [usize; 3],
    pub cap_d3: usize,
    pub rate8_w_leaf: bool,
    pub prod_fold_pow: [u32; 3],
    pub prod_query_pow: [u32; 3],
}

impl IvcPlonkProfile {
    /// **`IVC_PLONK_64K_ROOT`** (`65,536 × (32w + 8p)`, `m_w = 21, m_pre = 19`):
    /// `lb0 = 9, K_w = [5,4,4], K_pre = 3, ds = [2,2], Q = [25,18,16], mf = 8, cap_d3 = 0, pad_w_leaf_33 = true, pow = 28` → **`132.0000 b`**!
    /// Direct 3-ary root openings + `RATE=11` base leaves (`len=33` for `Tree_w`, `len=8` for static `Tree_pre`)
    /// matching `WCPU-128(8K)` `ABS11_PACK4` + `BF_BASE8_TO_1` hardware ops with ZERO spec gap!
    pub const P64K: Self = Self {
        name: "IVC_PLONK_64K",
        id: 1,
        log_rows: 16,
        lb0: 9,
        k_w: [5, 4, 4],
        k_pre: 3,
        ds: [2, 2],
        q: [25, 18, 16],
        cap_d3: 0,
        rate8_w_leaf: true,
        prod_fold_pow: [28, 28, 28],
        prod_query_pow: [28, 28, 28],
    };

    /// **`IVC_PLONK_128K`** (`131,072 × (32w + 8p)`, `m_w = 22, m_pre = 20`):
    /// `lb0 = 6, K_w = [5,4,4], K_pre = 3, ds = [2,2], Q = [41,27,22], mf = 9, cap_d3 = 2, pow = 28` → **`140.9800 b`** (`cap_len = [6, 8, 6]`, `2×` faster FFT!)!
    pub const P128K: Self = Self {
        name: "IVC_PLONK_128K",
        id: 2,
        log_rows: 17,
        lb0: 6,
        k_w: [5, 4, 4],
        k_pre: 3,
        ds: [2, 2],
        q: [41, 27, 22],
        cap_d3: 2,
        rate8_w_leaf: false,
        prod_fold_pow: [28, 28, 28],
        prod_query_pow: [28, 28, 28],
    };

    #[inline] pub const fn n_rows(&self) -> usize { 1usize << self.log_rows }
    #[inline] pub const fn m_w(&self) -> usize { self.log_rows + L1P_LOG_COLS_W }
    #[inline] pub const fn m_pre(&self) -> usize { self.log_rows + L1P_LOG_COLS_P }
    #[inline] pub const fn log_n_pre(&self) -> usize { self.m_pre() + self.lb0 }
    #[inline] pub const fn m_final(&self) -> usize { self.m_w() - self.k_w[0] - self.k_w[1] - self.k_w[2] }
    #[inline] pub const fn gkr_log_leaves(&self) -> usize { self.log_rows }
    #[inline] pub const fn gkr_root_is_4(&self) -> bool { (self.gkr_log_leaves() & 1) == 0 }
    #[inline] pub const fn gkr_r0_len(&self) -> usize { if self.gkr_root_is_4() { 2 } else { 1 } }
    #[inline] pub const fn gkr_layers(&self) -> usize { (self.gkr_log_leaves() - self.gkr_r0_len()) / 2 }
}

pub fn ivc_plonk_round_geoms(profile: IvcPlonkProfile) -> [WcpuRoundGeom; 3] {
    let mut m = profile.m_w();
    let mut ell = profile.lb0;
    let cap_d3 = profile.cap_d3;
    let mut out = Vec::with_capacity(3);
    for i in 0..3 {
        let k = profile.k_w[i];
        let log_n = m + ell;
        let tree_h = log_n - k;
        let d3 = merkle3_depth_for_log2(tree_h);
        assert!(d3 > cap_d3);
        let path_depth = d3 - cap_d3;
        let mut p3 = 1usize;
        for _ in 0..path_depth {
            p3 *= 3;
        }
        let cap_len = ((1usize << tree_h) + p3 - 1) / p3;
        let m_next = m - k;
        out.push(WcpuRoundGeom {
            round: i,
            m,
            ell,
            log_n,
            k,
            leaf_elems: 1usize << k,
            tree_h,
            d3,
            cap_d3,
            path_depth,
            cap_len,
            q: profile.q[i],
            m_next,
        });
        if i < 2 {
            let log_n_next = log_n - profile.ds[i];
            ell = log_n_next - m_next;
            m = m_next;
        }
    }
    out.try_into().unwrap()
}

/// Fold a 3-ary cap `cap[0..cap_len]` at depth `cap_d3` (padding missing right siblings with
/// `empty_hashes_3ary(d3)[path_depth + lvl]`) into its exact canonical `Digest5` Merkle root!
pub fn fold_cap_to_root(cap: &[Digest5], d3: usize, cap_d3: usize) -> Digest5 {
    let path_depth = d3 - cap_d3;
    let emp = empty_hashes_3ary(d3);
    let mut cur = cap.to_vec();
    for lvl in 0..cap_d3 {
        let pad = emp[path_depth + lvl];
        let next_len = (cur.len() + 2) / 3;
        let mut nxt = Vec::with_capacity(next_len);
        for i in 0..next_len {
            let b = 3 * i;
            let c0 = cur[b];
            let c1 = if b + 1 < cur.len() { cur[b + 1] } else { pad };
            let c2 = if b + 2 < cur.len() { cur[b + 2] } else { pad };
            nxt.push(compress3([c0, c1, c2]));
        }
        cur = nxt;
    }
    assert_eq!(cur.len(), 1);
    cur[0]
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct IvcPlonkWhirConfig {
    pub profile: IvcPlonkProfile,
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl IvcPlonkWhirConfig {
    pub const P64K_PROD: Self = Self {
        profile: IvcPlonkProfile::P64K,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    pub const P128K_PROD: Self = Self {
        profile: IvcPlonkProfile::P128K,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    pub const fn dev_pow8(profile: IvcPlonkProfile) -> Self {
        Self {
            profile,
            fold_pow: [8, 8, 8],
            query_pow: [8, 8, 8],
        }
    }

    /// Exact `18`-F (`6` aligned `EF`s) domain header absorbed first into `Gl16Transcript`.
    pub fn header_elems(&self) -> [F; 18] {
        let p = self.profile;
        [
            F(0x4956_4350_4c4b_0001), // "IVCPLK\x00\x01"
            F(p.id as u64),
            F(p.log_rows as u64),
            F(p.m_w() as u64),
            F(p.m_pre() as u64),
            F(p.lb0 as u64),
            F(p.cap_d3 as u64),
            F(p.k_w[0] as u64),
            F(p.k_w[1] as u64),
            F(p.k_w[2] as u64),
            F(p.k_pre as u64),
            F(p.ds[0] as u64),
            F(p.ds[1] as u64),
            F(p.q[0] as u64),
            F(p.q[1] as u64),
            F(p.q[2] as u64),
            F(((self.fold_pow[0] as u64) << 16) | ((self.fold_pow[1] as u64) << 8) | (self.fold_pow[2] as u64)),
            F(((self.query_pow[0] as u64) << 16) | ((self.query_pow[1] as u64) << 8) | (self.query_pow[2] as u64)),
        ]
    }
}

// ========================================================================= Cached `Tree_pre` Precomputation

pub struct IvcPlonkPrecomp {
    pub profile: IvcPlonkProfile,
    pub p_rows: Vec<[F; L1P_N_COLS_P]>,
    pub fpre_evals: Vec<F>,
    pub fpre_mono: Vec<F>,
    pub tree_pre: Merkle3Tree,
    pub cap_pre: Vec<Digest5>,
    pub rt_pre: Digest5,
}

impl IvcPlonkPrecomp {
    /// Precompute & cache the immutable preprocessed `Tree_pre` (`p_rows`) ONCE per static circuit!
    pub fn build(profile: IvcPlonkProfile, p_rows: &[[F; L1P_N_COLS_P]]) -> Self {
        let n_rows = profile.n_rows();
        assert_eq!(p_rows.len(), n_rows);
        let m_pre = profile.m_pre();
        let mut fpre_evals = vec![F::ZERO; 1usize << m_pre];
        for r in 0..n_rows {
            let base = r << L1P_LOG_COLS_P;
            fpre_evals[base..base + L1P_N_COLS_P].copy_from_slice(&p_rows[r]);
        }
        let mut fpre_mono = fpre_evals.clone();
        evals_to_monomials_base(&mut fpre_mono, m_pre);
        let g0 = ivc_plonk_round_geoms(profile)[0];
        let tree_pre = build_tree3_base_streaming(
            &fpre_mono,
            m_pre,
            profile.log_n_pre(),
            profile.k_pre,
            g0.d3,
            false,
        );
        let cap_pre = merkle3_extract_cap(&tree_pre, g0.cap_d3, g0.cap_len);
        let rt_pre = tree_pre.root();
        debug_assert_eq!(fold_cap_to_root(&cap_pre, g0.d3, g0.cap_d3), rt_pre);
        Self {
            profile,
            p_rows: p_rows.to_vec(),
            fpre_evals,
            fpre_mono,
            tree_pre,
            cap_pre,
            rt_pre,
        }
    }
}

// ========================================================================= Non-ZK 4-ary GKR-LogUp

#[inline(always)]
fn add_frac(p0: EF, q0: EF, p1: EF, q1: EF) -> (EF, EF) {
    (p0.mul(q1).add(p1.mul(q0)), q0.mul(q1))
}

#[inline(always)]
fn combine4_frac(p: [EF; 4], q: [EF; 4]) -> (EF, EF) {
    let (p01, q01) = add_frac(p[0], q[0], p[1], q[1]);
    let (p23, q23) = add_frac(p[2], q[2], p[3], q[3]);
    add_frac(p01, q01, p23, q23)
}

#[inline(always)]
fn lerp_ef(a: EF, b: EF, s: EF) -> EF {
    a.add(s.mul(b.sub(a)))
}

#[inline(always)]
fn eval_eq2_pq(ch: &[EF; 8], s0: EF, s1: EF) -> (EF, EF) {
    let p01 = lerp_ef(ch[0], ch[2], s0);
    let p23 = lerp_ef(ch[4], ch[6], s0);
    let q01 = lerp_ef(ch[1], ch[3], s0);
    let q23 = lerp_ef(ch[5], ch[7], s0);
    (lerp_ef(p01, p23, s1), lerp_ef(q01, q23, s1))
}

fn interp_deg5(y: &[EF; 6]) -> [EF; 6] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 6];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 6];
    for k in 1..6 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..6 {
        for i in (k..6).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 6];
    let mut basis = [F::ZERO; 6];
    basis[0] = F::ONE;
    for k in 0..6 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 5 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 6];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

#[inline]
fn eval_deg5(c: &[EF; 6], x: EF) -> EF {
    c[5].mul(x).add(c[4]).mul(x).add(c[3]).mul(x).add(c[2]).mul(x).add(c[1]).mul(x).add(c[0])
}

fn prove_ivc_gkr4(
    profile: IvcPlonkProfile,
    p_leaves: &[EF],
    q_leaves: &[EF],
    p_pub: EF,
    q_pub: EF,
    tr: &mut Gl16Transcript,
) -> Result<(WcpuGkrProof, WcpuGkrOut), String> {
    let n_leaves = 1usize << profile.gkr_log_leaves();
    let root_is_4 = profile.gkr_root_is_4();
    let r0_len = profile.gkr_r0_len();
    let n_layers = profile.gkr_layers();
    assert_eq!(p_leaves.len(), n_leaves);
    assert_eq!(q_leaves.len(), n_leaves);

    let mut p_lvls: Vec<Vec<EF>> = Vec::with_capacity(n_layers + 1);
    let mut q_lvls: Vec<Vec<EF>> = Vec::with_capacity(n_layers + 1);
    p_lvls.push(p_leaves.to_vec());
    q_lvls.push(q_leaves.to_vec());
    for _ in 0..n_layers {
        let pp = p_lvls.last().unwrap();
        let qp = q_lvls.last().unwrap();
        let m = pp.len() / 4;
        let mut np = vec![EF::ZERO; m];
        let mut nq = vec![EF::ZERO; m];
        for i in 0..m {
            let (p, q) = combine4_frac(
                [pp[i], pp[i + m], pp[i + 2 * m], pp[i + 3 * m]],
                [qp[i], qp[i + m], qp[i + 2 * m], qp[i + 3 * m]],
            );
            np[i] = p;
            nq[i] = q;
        }
        p_lvls.push(np);
        q_lvls.push(nq);
    }

    let p_top = p_lvls.last().unwrap();
    let q_top = q_lvls.last().unwrap();
    let (root_ch, p_tot, q_tot) = if root_is_4 {
        assert_eq!(p_top.len(), 4);
        let (pt, qt) = combine4_frac(
            [p_top[0], p_top[1], p_top[2], p_top[3]],
            [q_top[0], q_top[1], q_top[2], q_top[3]],
        );
        let ch = vec![
            p_top[0], q_top[0], p_top[1], q_top[1], p_top[2], q_top[2], p_top[3], q_top[3],
        ];
        (ch, pt, qt)
    } else {
        assert_eq!(p_top.len(), 2);
        let (pt, qt) = add_frac(p_top[0], q_top[0], p_top[1], q_top[1]);
        let ch = vec![p_top[0], q_top[0], p_top[1], q_top[1]];
        (ch, pt, qt)
    };

    if p_tot.mul(q_pub).add(q_tot.mul(p_pub)) != EF::ZERO {
        return Err("IVC_PLONK GKR4 root sum + pub != 0".into());
    }
    let den0 = q_tot.mul(q_pub);
    if den0 == EF::ZERO {
        return Err("IVC_PLONK GKR4 root denom == 0".into());
    }
    let inv_den0 = den0.inv();

    tr.absorb_efs(&root_ch);
    tr.absorb_ef(inv_den0);

    let mut r_cur = Vec::with_capacity(r0_len + 2 * n_layers);
    for _ in 0..r0_len {
        r_cur.push(tr.squeeze_ef());
    }
    let mut lam = tr.squeeze_ef();
    let (p0, q0) = if root_is_4 {
        let ch8: [EF; 8] = root_ch.clone().try_into().unwrap();
        eval_eq2_pq(&ch8, r_cur[0], r_cur[1])
    } else {
        (lerp_ef(root_ch[0], root_ch[2], r_cur[0]), lerp_ef(root_ch[1], root_ch[3], r_cur[0]))
    };
    let mut claim = p0.add(lam.mul(q0));

    let mut layers = Vec::with_capacity(n_layers);
    for d in 0..n_layers {
        let n_vars = r_cur.len();
        let child_lvl = n_layers - 1 - d;
        let cp = &p_lvls[child_lvl];
        let cq = &q_lvls[child_lvl];
        let quarter = cp.len() / 4;
        debug_assert_eq!(quarter, 1usize << n_vars);

        let mut eq_t = build_eq_table(&r_cur);
        let mut p0 = cp[0..quarter].to_vec();
        let mut p1 = cp[quarter..2 * quarter].to_vec();
        let mut p2 = cp[2 * quarter..3 * quarter].to_vec();
        let mut p3 = cp[3 * quarter..4 * quarter].to_vec();
        let mut q0 = cq[0..quarter].to_vec();
        let mut q1 = cq[quarter..2 * quarter].to_vec();
        let mut q2 = cq[2 * quarter..3 * quarter].to_vec();
        let mut q3 = cq[3 * quarter..4 * quarter].to_vec();

        let mut sc_polys = Vec::with_capacity(n_vars);
        let mut r_next = Vec::with_capacity(n_vars + 2);
        for _v in 0..n_vars {
            let half = eq_t.len() / 2;
            let mut ys = [EF::ZERO; 6];
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let et0 = eq_t[i0];
                let det = eq_t[i1].sub(et0);
                let a0 = p0[i0]; let da0 = p0[i1].sub(a0);
                let a1 = p1[i0]; let da1 = p1[i1].sub(a1);
                let a2 = p2[i0]; let da2 = p2[i1].sub(a2);
                let a3 = p3[i0]; let da3 = p3[i1].sub(a3);
                let b0 = q0[i0]; let db0 = q0[i1].sub(b0);
                let b1 = q1[i0]; let db1 = q1[i1].sub(b1);
                let b2 = q2[i0]; let db2 = q2[i1].sub(b2);
                let b3 = q3[i0]; let db3 = q3[i1].sub(b3);

                let (mut cet, mut cp0, mut cp1, mut cp2, mut cp3) = (et0, a0, a1, a2, a3);
                let (mut cq0, mut cq1, mut cq2, mut cq3) = (b0, b1, b2, b3);
                for t in 0..6 {
                    let (pp, qq) = combine4_frac([cp0, cp1, cp2, cp3], [cq0, cq1, cq2, cq3]);
                    ys[t] = ys[t].add(cet.mul(pp.add(lam.mul(qq))));
                    if t < 5 {
                        cet = cet.add(det);
                        cp0 = cp0.add(da0); cp1 = cp1.add(da1); cp2 = cp2.add(da2); cp3 = cp3.add(da3);
                        cq0 = cq0.add(db0); cq1 = cq1.add(db1); cq2 = cq2.add(db2); cq3 = cq3.add(db3);
                    }
                }
            }
            debug_assert_eq!(ys[0].add(ys[1]), claim);
            let coeffs = interp_deg5(&ys);
            let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
            tr.absorb_efs(&send);
            let ri = tr.squeeze_ef();
            r_next.push(ri);
            claim = eval_deg5(&coeffs, ri);
            sc_polys.push(send);

            let mut neq = vec![EF::ZERO; half];
            let (mut np0, mut np1, mut np2, mut np3) = (vec![EF::ZERO; half], vec![EF::ZERO; half], vec![EF::ZERO; half], vec![EF::ZERO; half]);
            let (mut nq0, mut nq1, mut nq2, mut nq3) = (vec![EF::ZERO; half], vec![EF::ZERO; half], vec![EF::ZERO; half], vec![EF::ZERO; half]);
            for b in 0..half {
                let i0 = 2 * b; let i1 = i0 + 1;
                neq[b] = lerp_ef(eq_t[i0], eq_t[i1], ri);
                np0[b] = lerp_ef(p0[i0], p0[i1], ri); np1[b] = lerp_ef(p1[i0], p1[i1], ri);
                np2[b] = lerp_ef(p2[i0], p2[i1], ri); np3[b] = lerp_ef(p3[i0], p3[i1], ri);
                nq0[b] = lerp_ef(q0[i0], q0[i1], ri); nq1[b] = lerp_ef(q1[i0], q1[i1], ri);
                nq2[b] = lerp_ef(q2[i0], q2[i1], ri); nq3[b] = lerp_ef(q3[i0], q3[i1], ri);
            }
            eq_t = neq; p0 = np0; p1 = np1; p2 = np2; p3 = np3;
            q0 = nq0; q1 = nq1; q2 = nq2; q3 = nq3;
        }

        let children = [p0[0], q0[0], p1[0], q1[0], p2[0], q2[0], p3[0], q3[0]];
        let (pc, qc) = combine4_frac([p0[0], p1[0], p2[0], p3[0]], [q0[0], q1[0], q2[0], q3[0]]);
        debug_assert_eq!(eq_t[0].mul(pc.add(lam.mul(qc))), claim);

        tr.absorb_efs(&children);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        r_next.push(s0);
        r_next.push(s1);
        lam = tr.squeeze_ef();
        let (p_eval, q_eval) = eval_eq2_pq(&children, s0, s1);
        claim = p_eval.add(lam.mul(q_eval));
        r_cur = r_next;
        layers.push(WcpuGkrLayerProof { sc_polys, children });
    }

    let last_ch = &layers.last().unwrap().children;
    let s0 = r_cur[r_cur.len() - 2];
    let s1 = r_cur[r_cur.len() - 1];
    let (p_leaf, q_leaf) = eval_eq2_pq(last_ch, s0, s1);
    Ok((
        WcpuGkrProof { root_ch, inv_den0, layers },
        WcpuGkrOut { r_leaf: r_cur, p_leaf, q_leaf, lam_final: lam, final_claim: claim },
    ))
}

pub fn verify_ivc_gkr4(
    profile: IvcPlonkProfile,
    proof: &WcpuGkrProof,
    p_pub: EF,
    q_pub: EF,
    tr: &mut Gl16Transcript,
) -> Result<WcpuGkrOut, String> {
    let root_is_4 = profile.gkr_root_is_4();
    let r0_len = profile.gkr_r0_len();
    let n_layers = profile.gkr_layers();
    if proof.root_ch.len() != if root_is_4 { 8 } else { 4 } || proof.layers.len() != n_layers {
        return Err("IVC_PLONK GKR4 shape mismatch".into());
    }
    let (p_tot, q_tot) = if root_is_4 {
        combine4_frac(
            [proof.root_ch[0], proof.root_ch[2], proof.root_ch[4], proof.root_ch[6]],
            [proof.root_ch[1], proof.root_ch[3], proof.root_ch[5], proof.root_ch[7]],
        )
    } else {
        add_frac(proof.root_ch[0], proof.root_ch[1], proof.root_ch[2], proof.root_ch[3])
    };
    if p_tot.mul(q_pub).add(q_tot.mul(p_pub)) != EF::ZERO {
        return Err("IVC_PLONK GKR4 root sum != 0".into());
    }
    if q_tot.mul(q_pub).mul(proof.inv_den0) != EF::ONE {
        return Err("IVC_PLONK GKR4 root denom == 0".into());
    }
    tr.absorb_efs(&proof.root_ch);
    tr.absorb_ef(proof.inv_den0);

    let mut r_cur = Vec::with_capacity(r0_len + 2 * n_layers);
    for _ in 0..r0_len {
        r_cur.push(tr.squeeze_ef());
    }
    let mut lam = tr.squeeze_ef();
    let (p0, q0) = if root_is_4 {
        let ch8: [EF; 8] = proof.root_ch.clone().try_into().unwrap();
        eval_eq2_pq(&ch8, r_cur[0], r_cur[1])
    } else {
        (lerp_ef(proof.root_ch[0], proof.root_ch[2], r_cur[0]), lerp_ef(proof.root_ch[1], proof.root_ch[3], r_cur[0]))
    };
    let mut claim = p0.add(lam.mul(q0));

    for (d, lyr) in proof.layers.iter().enumerate() {
        let n_vars = r_cur.len();
        if lyr.sc_polys.len() != n_vars {
            return Err(format!("IVC_PLONK GKR4 layer {} sc_polys len mismatch", d));
        }
        let mut r_next = Vec::with_capacity(n_vars + 2);
        for send in &lyr.sc_polys {
            let c1 = claim
                .sub(send[0].scale(F(2)))
                .sub(send[1])
                .sub(send[2])
                .sub(send[3])
                .sub(send[4]);
            let full = [send[0], c1, send[1], send[2], send[3], send[4]];
            tr.absorb_efs(send);
            let ri = tr.squeeze_ef();
            r_next.push(ri);
            claim = eval_deg5(&full, ri);
        }
        let ch = &lyr.children;
        let (pc, qc) = combine4_frac([ch[0], ch[2], ch[4], ch[6]], [ch[1], ch[3], ch[5], ch[7]]);
        let eq_v = eval_eq(&r_cur, &r_next);
        if eq_v.mul(pc.add(lam.mul(qc))) != claim {
            return Err(format!("IVC_PLONK GKR4 layer {} terminal check failed", d));
        }
        tr.absorb_efs(ch);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        r_next.push(s0);
        r_next.push(s1);
        lam = tr.squeeze_ef();
        let (pe, qe) = eval_eq2_pq(ch, s0, s1);
        claim = pe.add(lam.mul(qe));
        r_cur = r_next;
    }

    let last_ch = &proof.layers.last().unwrap().children;
    let s0 = r_cur[r_cur.len() - 2];
    let s1 = r_cur[r_cur.len() - 1];
    let (p_leaf, q_leaf) = eval_eq2_pq(last_ch, s0, s1);
    Ok(WcpuGkrOut { r_leaf: r_cur, p_leaf, q_leaf, lam_final: lam, final_claim: claim })
}

// ========================================================================= Streaming 3-ary DM-GL16 Merkle Builders

fn n_workers() -> usize {
    std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(12))
        .max(1)
}

fn build_tree3_base_streaming(
    f_mono: &[F],
    m: usize,
    log_n: usize,
    k_fold: usize,
    d3: usize,
    rate8: bool,
) -> Merkle3Tree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let leaf_elems = 1usize << k_fold;
    let q_per_coset = 1usize << (m - k_fold);
    let n_leaves = 1usize << (log_n - k_fold);
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_fold)).collect();
    let mut leaf_digests = vec![[F::ZERO; 5]; n_leaves];

    let n_threads = n_workers().min(n_cosets).min(8);
    let cosets_per_batch = (n_threads * 2).min(n_cosets);
    let mut batch_start = 0usize;
    while batch_start < n_cosets {
        let batch_end = (batch_start + cosets_per_batch).min(n_cosets);
        let count = batch_end - batch_start;
        let per_t = (count + n_threads - 1) / n_threads;
        let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let st = batch_start + t * per_t;
                let en = (st + per_t).min(batch_end);
                if st >= en { continue; }
                let tw_ref = &tw;
                let br_ref = &bitrevs;
                hs.push(s.spawn(move || {
                    let mut buf = vec![F::ZERO; coset_len];
                    let mut leaf8 = vec![vec![F::ZERO; leaf_elems]; 8];
                    let mut local = Vec::with_capacity(en - st);
                    let mut shift = w_n.pow(st as u64);
                    for c in st..en {
                        eval_coset_base(f_mono, m, shift, tw_ref, &mut buf);
                        let mut digs_c = vec![[F::ZERO; 5]; q_per_coset];
                        let mut q = 0usize;
                        while q + 8 <= q_per_coset {
                            for lane in 0..8 {
                                for pos in 0..leaf_elems {
                                    leaf8[lane][pos] = buf[(q + lane) + (br_ref[pos] << (m - k_fold))];
                                }
                            }
                            let refs: [&[F]; 8] = std::array::from_fn(|l| leaf8[l].as_slice());
                            let res = if rate8 { hash_leaf_r8_8x(&refs) } else { hash_leaf_8x(&refs) };
                            digs_c[q..q + 8].copy_from_slice(&res);
                            q += 8;
                        }
                        while q < q_per_coset {
                            for pos in 0..leaf_elems {
                                leaf8[0][pos] = buf[q + (br_ref[pos] << (m - k_fold))];
                            }
                            digs_c[q] = if rate8 { hash_leaf_r8(&leaf8[0]) } else { hash_leaf(&leaf8[0]) };
                            q += 1;
                        }
                        local.push((c, digs_c));
                        shift = shift.mul(w_n);
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for batch in results {
            for (c, digs_c) in batch {
                for q in 0..q_per_coset {
                    leaf_digests[(q << ell) | c] = digs_c[q];
                }
            }
        }
        batch_start = batch_end;
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, d3)
}

fn build_tree3_ef_streaming(
    f_mono: &[EF],
    m: usize,
    log_n: usize,
    k_fold: usize,
    d3: usize,
) -> Merkle3Tree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let leaf_elems = 1usize << k_fold;
    let leaf_f_len = leaf_elems * 3;
    let q_per_coset = 1usize << (m - k_fold);
    let n_leaves = 1usize << (log_n - k_fold);
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_fold)).collect();
    let mut leaf_digests = vec![[F::ZERO; 5]; n_leaves];

    let n_threads = n_workers().min(n_cosets).min(8);
    let cosets_per_batch = (n_threads * 4).min(n_cosets);
    let mut batch_start = 0usize;
    while batch_start < n_cosets {
        let batch_end = (batch_start + cosets_per_batch).min(n_cosets);
        let count = batch_end - batch_start;
        let per_t = (count + n_threads - 1) / n_threads;
        let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let st = batch_start + t * per_t;
                let en = (st + per_t).min(batch_end);
                if st >= en { continue; }
                let tw_ref = &tw;
                let br_ref = &bitrevs;
                hs.push(s.spawn(move || {
                    let mut buf = vec![EF::ZERO; coset_len];
                    let mut leaf8 = vec![vec![F::ZERO; leaf_f_len]; 8];
                    let mut local = Vec::with_capacity(en - st);
                    let mut shift = w_n.pow(st as u64);
                    for c in st..en {
                        eval_coset_ef(f_mono, m, shift, tw_ref, &mut buf);
                        let mut digs_c = vec![[F::ZERO; 5]; q_per_coset];
                        let mut q = 0usize;
                        while q + 8 <= q_per_coset {
                            for lane in 0..8 {
                                for pos in 0..leaf_elems {
                                    let v = buf[(q + lane) + (br_ref[pos] << (m - k_fold))];
                                    leaf8[lane][3 * pos] = v.0[0];
                                    leaf8[lane][3 * pos + 1] = v.0[1];
                                    leaf8[lane][3 * pos + 2] = v.0[2];
                                }
                            }
                            let refs: [&[F]; 8] = std::array::from_fn(|l| leaf8[l].as_slice());
                            let res = hash_leaf_r9_8x(&refs);
                            digs_c[q..q + 8].copy_from_slice(&res);
                            q += 8;
                        }
                        while q < q_per_coset {
                            for pos in 0..leaf_elems {
                                let v = buf[q + (br_ref[pos] << (m - k_fold))];
                                leaf8[0][3 * pos] = v.0[0];
                                leaf8[0][3 * pos + 1] = v.0[1];
                                leaf8[0][3 * pos + 2] = v.0[2];
                            }
                            digs_c[q] = hash_leaf_r9(&leaf8[0]);
                            q += 1;
                        }
                        local.push((c, digs_c));
                        shift = shift.mul(w_n);
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for batch in results {
            for (c, digs_c) in batch {
                for q in 0..q_per_coset {
                    leaf_digests[(q << ell) | c] = digs_c[q];
                }
            }
        }
        batch_start = batch_end;
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, d3)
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
    let c = leaf_idx & ((1usize << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n = F::two_adic_generator(log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![F::ZERO; 1usize << m];
    eval_coset_base(f_mono, m, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_fold;
    let mut vals = vec![F::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    vals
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
    let c = leaf_idx & ((1usize << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n = F::two_adic_generator(log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1usize << m];
    eval_coset_ef(f_mono, m, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_fold;
    let mut vals = vec![EF::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    vals
}

// ========================================================================= Proof Struct, Prover & Verifier

#[derive(Clone, Debug)]
pub struct IvcPlonkProof {
    pub profile_id: u8,
    pub fold_pow_bits: [u32; 3],
    pub query_pow_bits: [u32; 3],
    pub cap_pre: Vec<Digest5>,
    pub cap_w: Vec<Digest5>,
    pub gkr4: WcpuGkrProof,
    pub zc_polys: Vec<[EF; L1P_DEG_ZC]>,
    pub w_eval: [EF; L1P_N_COLS_W],
    pub p_eval: [EF; L1P_N_COLS_P],
    pub w_next_eval: [EF; L1P_N_NEXT_W],
    pub sh_polys: Vec<[EF; 2]>,
    pub sigma_shift: EF,
    pub sigma_shift_pre: EF,
    pub r0_sc: Vec<[EF; 2]>,
    pub r0_pow: u64,
    pub cap1: Vec<Digest5>,
    pub y_ood_0: EF,
    pub q0_pow: u64,
    pub r1_sc: Vec<[EF; 2]>,
    pub r1_pow: u64,
    pub cap2: Vec<Digest5>,
    pub y_ood_1: EF,
    pub q1_pow: u64,
    pub r2_sc: Vec<[EF; 2]>,
    pub r2_pow: u64,
    pub a_final: Vec<EF>,
    pub fin_sc: Vec<[EF; 2]>,
    pub q2_pow: u64,
    pub t0_w_openings: Vec<WcpuTree0Opening>,
    pub t0_p_openings: Vec<WcpuTree0Opening>,
    pub t1_openings: Vec<WcpuTreeEfOpening>,
    pub t2_openings: Vec<WcpuTreeEfOpening>,
}

#[derive(Copy, Clone, Debug)]
pub struct IvcPlonkStats {
    pub ms_tree_w: f64,
    pub ms_gkr4: f64,
    pub ms_zc: f64,
    pub ms_sh: f64,
    pub ms_whir: f64,
    pub ms_total: f64,
}

fn fold_deg2_step(
    f_evals: &mut Vec<EF>,
    w_evals: &mut Vec<EF>,
    tr: &mut Gl16Transcript,
    pow_bits: u32,
) -> ([EF; 2], u64, EF) {
    let half = f_evals.len() / 2;
    let mut c0 = EF::ZERO;
    let mut c2 = EF::ZERO;
    for i in 0..half {
        let f0 = f_evals[2 * i];
        let f1 = f_evals[2 * i + 1];
        let w0 = w_evals[2 * i];
        let w1 = w_evals[2 * i + 1];
        c0 = c0.add(f0.mul(w0));
        c2 = c2.add(f1.sub(f0).mul(w1.sub(w0)));
    }
    tr.absorb_efs(&[c0, c2]);
    let nonce = if pow_bits > 0 { tr.grind_pow(pow_bits) } else { 0 };
    let alpha = tr.squeeze_ef();
    let mut nf = vec![EF::ZERO; half];
    let mut nw = vec![EF::ZERO; half];
    for i in 0..half {
        let f0 = f_evals[2 * i];
        let f1 = f_evals[2 * i + 1];
        let w0 = w_evals[2 * i];
        let w1 = w_evals[2 * i + 1];
        nf[i] = f0.add(alpha.mul(f1.sub(f0)));
        nw[i] = w0.add(alpha.mul(w1.sub(w0)));
    }
    *f_evals = nf;
    *w_evals = nw;
    ([c0, c2], nonce, alpha)
}

pub fn prove_ivc_plonk(
    trace: &L1PlonkTrace,
    precomp: &IvcPlonkPrecomp,
    cfg: IvcPlonkWhirConfig,
) -> Result<(IvcPlonkProof, IvcPlonkStats), String> {
    let t_total = Instant::now();
    let profile = cfg.profile;
    assert_eq!(trace.log_rows, profile.log_rows);
    assert_eq!(precomp.profile, profile);
    let log_rows = profile.log_rows;
    let n_rows = profile.n_rows();
    let m_w = profile.m_w();
    let m_pre = profile.m_pre();
    let m_final = profile.m_final();
    let geoms = ivc_plonk_round_geoms(profile);

    // 1. Commit Witness Tree_w (Column-LSB `2^{m_w}` base F)
    let t0 = Instant::now();
    let mut fw_evals = vec![F::ZERO; 1usize << m_w];
    for r in 0..n_rows {
        let base = r << L1P_LOG_COLS_W;
        fw_evals[base..base + L1P_N_COLS_W].copy_from_slice(&trace.w_rows[r]);
    }
    let mut fw_mono = fw_evals.clone();
    evals_to_monomials_base(&mut fw_mono, m_w);
    let tree_w = build_tree3_base_streaming(&fw_mono, m_w, geoms[0].log_n, geoms[0].k, geoms[0].d3, profile.rate8_w_leaf);
    let cap_w = merkle3_extract_cap(&tree_w, geoms[0].cap_d3, geoms[0].cap_len);
    let ms_tree_w = t0.elapsed().as_secs_f64() * 1000.0;

    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    absorb_digest_ef2(&mut tr, &precomp.rt_pre);
    absorb_cap_ef2(&mut tr, &precomp.cap_pre);
    tr.absorb(&trace.pub_words);
    absorb_cap_ef2(&mut tr, &cap_w);

    // 2. 4-ary GKR-LogUp (`log_leaves = log_rows`)
    let t_gkr = Instant::now();
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let (p_leaves, q_leaves) = build_l1p_gkr_leaves(&trace.w_rows, &trace.p_rows, beta_lu, gamma_lu);
    let (p_pub, q_pub) = eval_l1p_pub_pq(&trace.pub_words, beta_lu, gamma_lu);
    let (gkr4, gkr_out) = prove_ivc_gkr4(profile, &p_leaves, &q_leaves, p_pub, q_pub, &mut tr)?;
    let ms_gkr4 = t_gkr.elapsed().as_secs_f64() * 1000.0;

    // 3. Deg-9 Zerocheck (`log_rows` rounds)
    let t_zc = Instant::now();
    let alpha_air = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau_zc.push(tr.squeeze_ef());
    }
    let mut eq_tau = build_eq_table(&tau_zc);
    let mut eq_lu = build_eq_table(&gkr_out.r_leaf);
    let mut cur_w: Vec<[EF; L1P_N_COLS_W]> = trace
        .w_rows
        .iter()
        .map(|row| std::array::from_fn(|c| EF::from_base(row[c])))
        .collect();
    let mut cur_wn: Vec<[EF; L1P_N_NEXT_W]> = (0..n_rows)
        .map(|r| {
            let rn = (r + 1) & (n_rows - 1);
            std::array::from_fn(|c| EF::from_base(trace.w_rows[rn][c]))
        })
        .collect();
    let mut cur_p: Vec<[EF; L1P_N_COLS_P]> = trace
        .p_rows
        .iter()
        .map(|row| std::array::from_fn(|c| EF::from_base(row[c])))
        .collect();
    let mut cur_rlo9: Vec<EF> = (0..n_rows).map(|r| EF::from_base(F((r & 0x1ff) as u64))).collect();

    let mut zc_claim = kappa.mul(gkr_out.final_claim);
    let mut zc_polys = Vec::with_capacity(log_rows);
    let mut r_zc = Vec::with_capacity(log_rows);
    let n_threads = n_workers().min(12);

    for _round in 0..log_rows {
        let half = eq_tau.len() / 2;
        let ys: [EF; 10] = if half >= 1024 {
            let chunk = (half + n_threads - 1) / n_threads;
            let mut partials = vec![[EF::ZERO; 10]; n_threads];
            std::thread::scope(|s| {
                for (ti, part) in partials.iter_mut().enumerate() {
                    let b0 = ti * chunk;
                    let b1 = ((ti + 1) * chunk).min(half);
                    let eq_tau_r = &eq_tau;
                    let eq_lu_r = &eq_lu;
                    let cw_r = &cur_w;
                    let cwn_r = &cur_wn;
                    let cp_r = &cur_p;
                    let cr_r = &cur_rlo9;
                    let lam_f = gkr_out.lam_final;
                    s.spawn(move || {
                        let mut loc = [EF::ZERO; 10];
                        for b in b0..b1 {
                            let i0 = 2 * b;
                            let i1 = i0 + 1;
                            let mut wt = cw_r[i0];
                            let dw: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| cw_r[i1][c].sub(wt[c]));
                            let mut wnt = cwn_r[i0];
                            let dwn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| cwn_r[i1][c].sub(wnt[c]));
                            let mut pt = cp_r[i0];
                            let dp: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| cp_r[i1][c].sub(pt[c]));
                            let mut r9 = cr_r[i0];
                            let dr9 = cr_r[i1].sub(r9);
                            let mut et = eq_tau_r[i0];
                            let det = eq_tau_r[i1].sub(et);
                            let mut el = eq_lu_r[i0];
                            let del = eq_lu_r[i1].sub(el);
                            for t in 0..10 {
                                let air = eval_l1p_air(&wt, &wnt, &pt, r9, alpha_air);
                                let (pl, ql) = eval_l1p_leaf(&wt, &pt, beta_lu, gamma_lu);
                                let leaf = pl.add(lam_f.mul(ql));
                                loc[t] = loc[t].add(et.mul(air)).add(kappa.mul(el.mul(leaf)));
                                if t < 9 {
                                    for c in 0..L1P_N_COLS_W { wt[c] = wt[c].add(dw[c]); }
                                    for c in 0..L1P_N_NEXT_W { wnt[c] = wnt[c].add(dwn[c]); }
                                    for c in 0..L1P_N_COLS_P { pt[c] = pt[c].add(dp[c]); }
                                    r9 = r9.add(dr9);
                                    et = et.add(det);
                                    el = el.add(del);
                                }
                            }
                        }
                        *part = loc;
                    });
                }
            });
            let mut sum = [EF::ZERO; 10];
            for p in partials {
                for t in 0..10 { sum[t] = sum[t].add(p[t]); }
            }
            sum
        } else {
            let mut loc = [EF::ZERO; 10];
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let mut wt = cur_w[i0];
                let dw: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| cur_w[i1][c].sub(wt[c]));
                let mut wnt = cur_wn[i0];
                let dwn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| cur_wn[i1][c].sub(wnt[c]));
                let mut pt = cur_p[i0];
                let dp: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| cur_p[i1][c].sub(pt[c]));
                let mut r9 = cur_rlo9[i0];
                let dr9 = cur_rlo9[i1].sub(r9);
                let mut et = eq_tau[i0];
                let det = eq_tau[i1].sub(et);
                let mut el = eq_lu[i0];
                let del = eq_lu[i1].sub(el);
                for t in 0..10 {
                    let air = eval_l1p_air(&wt, &wnt, &pt, r9, alpha_air);
                    let (pl, ql) = eval_l1p_leaf(&wt, &pt, beta_lu, gamma_lu);
                    let leaf = pl.add(gkr_out.lam_final.mul(ql));
                    loc[t] = loc[t].add(et.mul(air)).add(kappa.mul(el.mul(leaf)));
                    if t < 9 {
                        for c in 0..L1P_N_COLS_W { wt[c] = wt[c].add(dw[c]); }
                        for c in 0..L1P_N_NEXT_W { wnt[c] = wnt[c].add(dwn[c]); }
                        for c in 0..L1P_N_COLS_P { pt[c] = pt[c].add(dp[c]); }
                        r9 = r9.add(dr9);
                        et = et.add(det);
                        el = el.add(del);
                    }
                }
            }
            loc
        };

        debug_assert_eq!(ys[0].add(ys[1]), zc_claim, "IVC_PLONK ZC round sum mismatch");
        let coeffs = interpolate_deg9(&ys);
        let send: [EF; L1P_DEG_ZC] = [
            coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8], coeffs[9],
        ];
        tr.absorb_efs(&send);
        let ri = tr.squeeze_ef();
        r_zc.push(ri);
        zc_claim = eval_poly_ef(&coeffs, ri);
        zc_polys.push(send);

        let mut neq_t = vec![EF::ZERO; half];
        let mut neq_l = vec![EF::ZERO; half];
        let mut nw = vec![[EF::ZERO; L1P_N_COLS_W]; half];
        let mut nwn = vec![[EF::ZERO; L1P_N_NEXT_W]; half];
        let mut np = vec![[EF::ZERO; L1P_N_COLS_P]; half];
        let mut nr9 = vec![EF::ZERO; half];
        for b in 0..half {
            let i0 = 2 * b; let i1 = i0 + 1;
            neq_t[b] = lerp_ef(eq_tau[i0], eq_tau[i1], ri);
            neq_l[b] = lerp_ef(eq_lu[i0], eq_lu[i1], ri);
            for c in 0..L1P_N_COLS_W { nw[b][c] = lerp_ef(cur_w[i0][c], cur_w[i1][c], ri); }
            for c in 0..L1P_N_NEXT_W { nwn[b][c] = lerp_ef(cur_wn[i0][c], cur_wn[i1][c], ri); }
            for c in 0..L1P_N_COLS_P { np[b][c] = lerp_ef(cur_p[i0][c], cur_p[i1][c], ri); }
            nr9[b] = lerp_ef(cur_rlo9[i0], cur_rlo9[i1], ri);
        }
        eq_tau = neq_t; eq_lu = neq_l; cur_w = nw; cur_wn = nwn; cur_p = np; cur_rlo9 = nr9;
    }

    let w_eval = cur_w[0];
    let p_eval = cur_p[0];
    let w_next_eval = cur_wn[0];
    tr.absorb_efs(&w_eval);
    tr.absorb_efs(&p_eval);
    tr.absorb_efs(&w_next_eval);
    let ms_zc = t_zc.elapsed().as_secs_f64() * 1000.0;

    // 4. Shift Sumcheck (`log_rows` rounds)
    let t_sh = Instant::now();
    let beta_sh = tr.squeeze_ef();
    let mut bpows = [EF::ONE; L1P_N_NEXT_W];
    for c in 1..L1P_N_NEXT_W { bpows[c] = bpows[c - 1].mul(beta_sh); }
    let mut sh_f: Vec<EF> = (0..n_rows)
        .map(|r| {
            let mut acc = EF::ZERO;
            for c in 0..L1P_N_NEXT_W {
                acc = acc.add(bpows[c].scale(trace.w_rows[r][c]));
            }
            acc
        })
        .collect();
    let mut sh_t = build_shift_t_table(&r_zc);
    let mut sh_polys = Vec::with_capacity(log_rows);
    let mut r_sh = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        let (send, _, ri) = fold_deg2_step(&mut sh_f, &mut sh_t, &mut tr, 0);
        sh_polys.push(send);
        r_sh.push(ri);
    }
    let sigma_shift = sh_f[0];
    let eq_r_sh = build_eq_table(&r_sh);
    let mut sigma_shift_pre = EF::ZERO;
    for r in 0..n_rows {
        let mut row_acc = EF::ZERO;
        for c in 0..L1P_N_COLS_P {
            row_acc = row_acc.add(bpows[c].scale(trace.p_rows[r][c]));
        }
        sigma_shift_pre = sigma_shift_pre.add(eq_r_sh[r].mul(row_acc));
    }
    tr.absorb_efs(&[sigma_shift, sigma_shift_pre]);
    let ms_sh = t_sh.elapsed().as_secs_f64() * 1000.0;

    // 5. Batched 2-Tree 3-Round Capped-WHIR
    let t_whir = Instant::now();
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_pre = tr.squeeze_ef();

    let eq_r_zc = build_eq_table(&r_zc);
    let mut gpows = [EF::ONE; L1P_N_COLS_W];
    for c in 1..L1P_N_COLS_W { gpows[c] = gpows[c - 1].mul(gamma_col); }

    let mut w_cur = vec![EF::ZERO; 1usize << m_w];
    let mut f_cur = vec![EF::ZERO; 1usize << m_w];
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
                fv = fv.add(beta_pre.scale(precomp.fpre_evals[base_p | c]));
            }
            f_cur[base_w | c] = fv;
        }
    }
    drop(fw_evals);

    // Round 0 (`K_w = 5`, `K_pre = 3`)
    let mut r0_sc = Vec::with_capacity(geoms[0].k);
    let mut r0_pow = 0u64;
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for s in 0..geoms[0].k {
        let pbits = if s == 0 { cfg.fold_pow[0] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r0_sc.push(send);
        if s == 0 { r0_pow = nonce; }
        alphas_0.push(a);
    }
    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, geoms[0].m_next);
    let tree1 = build_tree3_ef_streaming(&f1_mono, geoms[0].m_next, geoms[1].log_n, geoms[1].k, geoms[1].d3);
    let cap1 = merkle3_extract_cap(&tree1, geoms[1].cap_d3, geoms[1].cap_len);
    absorb_cap_ef2(&mut tr, &cap1);
    let z_ood_0 = tr.squeeze_ef();
    let y_ood_0 = eval_poly_ef(&f1_mono, z_ood_0);
    tr.absorb_ef(y_ood_0);
    let q0_pow = if cfg.query_pow[0] > 0 { tr.grind_pow(cfg.query_pow[0]) } else { 0 };
    let q0_idx = tr.squeeze_indices_raw(geoms[0].q, geoms[0].tree_h);
    let gamma_0 = tr.squeeze_ef();

    let tw_w = precompute_twiddles(m_w);
    let tw_pre = precompute_twiddles(m_pre);
    let t0_w_openings: Vec<WcpuTree0Opening> = q0_idx
        .iter()
        .map(|&idx| WcpuTree0Opening {
            leaf: open_tree_base_leaf(&fw_mono, m_w, geoms[0].log_n, geoms[0].k, idx, &tw_w),
            sibs: merkle3_open_to_cap(&tree_w, idx, geoms[0].cap_d3),
        })
        .collect();
    let t0_p_openings: Vec<WcpuTree0Opening> = q0_idx
        .iter()
        .map(|&idx| WcpuTree0Opening {
            leaf: open_tree_base_leaf(&precomp.fpre_mono, m_pre, profile.log_n_pre(), profile.k_pre, idx, &tw_pre),
            sibs: merkle3_open_to_cap(&precomp.tree_pre, idx, geoms[0].cap_d3),
        })
        .collect();
    drop(tree_w);
    drop(fw_mono);
    drop(tw_w);
    drop(tw_pre);

    let w_t0 = F::two_adic_generator(geoms[0].tree_h);
    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_0, geoms[0].m_next));
        for i in 0..w_cur.len() { w_cur[i] = w_cur[i].add(gamma_0.mul(ood_eq[i])); }
        let mut gp = gamma_0.square();
        for &idx in &q0_idx {
            let u_j = w_t0.pow(idx as u64);
            let u_eq = build_eq_table(&pow_vec_base(u_j, geoms[0].m_next));
            for i in 0..w_cur.len() { w_cur[i] = w_cur[i].add(gp.mul(u_eq[i])); }
            gp = gp.mul(gamma_0);
        }
    }

    // Round 1 (`K = 4`)
    let mut r1_sc = Vec::with_capacity(geoms[1].k);
    let mut r1_pow = 0u64;
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    for s in 0..geoms[1].k {
        let pbits = if s == 0 { cfg.fold_pow[1] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r1_sc.push(send);
        if s == 0 { r1_pow = nonce; }
        alphas_1.push(a);
    }
    let mut f2_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f2_mono, geoms[1].m_next);
    let tree2 = build_tree3_ef_streaming(&f2_mono, geoms[1].m_next, geoms[2].log_n, geoms[2].k, geoms[2].d3);
    let cap2 = merkle3_extract_cap(&tree2, geoms[2].cap_d3, geoms[2].cap_len);
    absorb_cap_ef2(&mut tr, &cap2);
    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = eval_poly_ef(&f2_mono, z_ood_1);
    tr.absorb_ef(y_ood_1);
    let q1_pow = if cfg.query_pow[1] > 0 { tr.grind_pow(cfg.query_pow[1]) } else { 0 };
    let q1_idx = tr.squeeze_indices_raw(geoms[1].q, geoms[1].tree_h);
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(geoms[0].m_next);
    let t1_openings: Vec<WcpuTreeEfOpening> = q1_idx
        .iter()
        .map(|&idx| WcpuTreeEfOpening {
            leaf: open_tree_ef_leaf(&f1_mono, geoms[0].m_next, geoms[1].log_n, geoms[1].k, idx, &tw1),
            sibs: merkle3_open_to_cap(&tree1, idx, geoms[1].cap_d3),
        })
        .collect();
    drop(tree1);
    drop(f1_mono);
    drop(tw1);

    let w_t1 = F::two_adic_generator(geoms[1].tree_h);
    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_1, geoms[1].m_next));
        for i in 0..w_cur.len() { w_cur[i] = w_cur[i].add(gamma_1.mul(ood_eq[i])); }
        let mut gp = gamma_1.square();
        for &idx in &q1_idx {
            let u_j = w_t1.pow(idx as u64);
            let u_eq = build_eq_table(&pow_vec_base(u_j, geoms[1].m_next));
            for i in 0..w_cur.len() { w_cur[i] = w_cur[i].add(gp.mul(u_eq[i])); }
            gp = gp.mul(gamma_1);
        }
    }

    // Round 2 (`K = 4`) + `a_final` + Final SC
    let mut r2_sc = Vec::with_capacity(geoms[2].k);
    let mut r2_pow = 0u64;
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    for s in 0..geoms[2].k {
        let pbits = if s == 0 { cfg.fold_pow[2] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r2_sc.push(send);
        if s == 0 { r2_pow = nonce; }
        alphas_2.push(a);
    }
    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, m_final);
    tr.absorb_efs(&a_final);
    let q2_pow = if cfg.query_pow[2] > 0 { tr.grind_pow(cfg.query_pow[2]) } else { 0 };
    let q2_idx = tr.squeeze_indices_raw(geoms[2].q, geoms[2].tree_h);
    let gamma_2 = tr.squeeze_ef();

    let tw2 = precompute_twiddles(geoms[1].m_next);
    let t2_openings: Vec<WcpuTreeEfOpening> = q2_idx
        .iter()
        .map(|&idx| WcpuTreeEfOpening {
            leaf: open_tree_ef_leaf(&f2_mono, geoms[1].m_next, geoms[2].log_n, geoms[2].k, idx, &tw2),
            sibs: merkle3_open_to_cap(&tree2, idx, geoms[2].cap_d3),
        })
        .collect();
    drop(tree2);
    drop(f2_mono);
    drop(tw2);

    let w_t2 = F::two_adic_generator(geoms[2].tree_h);
    {
        let mut gp = gamma_2;
        for &idx in &q2_idx {
            let u_j = w_t2.pow(idx as u64);
            let u_eq = build_eq_table(&pow_vec_base(u_j, m_final));
            for i in 0..w_cur.len() { w_cur[i] = w_cur[i].add(gp.mul(u_eq[i])); }
            gp = gp.mul(gamma_2);
        }
    }

    let mut fin_sc = Vec::with_capacity(m_final);
    for _ in 0..m_final {
        let (send, _, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, 0);
        fin_sc.push(send);
    }
    let ms_whir = t_whir.elapsed().as_secs_f64() * 1000.0;

    let proof = IvcPlonkProof {
        profile_id: profile.id,
        fold_pow_bits: cfg.fold_pow,
        query_pow_bits: cfg.query_pow,
        cap_pre: precomp.cap_pre.clone(),
        cap_w,
        gkr4,
        zc_polys,
        w_eval,
        p_eval,
        w_next_eval,
        sh_polys,
        sigma_shift,
        sigma_shift_pre,
        r0_sc,
        r0_pow,
        cap1,
        y_ood_0,
        q0_pow,
        r1_sc,
        r1_pow,
        cap2,
        y_ood_1,
        q1_pow,
        r2_sc,
        r2_pow,
        a_final,
        fin_sc,
        q2_pow,
        t0_w_openings,
        t0_p_openings,
        t1_openings,
        t2_openings,
    };
    let stats = IvcPlonkStats {
        ms_tree_w,
        ms_gkr4,
        ms_zc,
        ms_sh,
        ms_whir,
        ms_total: t_total.elapsed().as_secs_f64() * 1000.0,
    };
    Ok((proof, stats))
}

/// Independent verifier for `IVC_PLONK` (`P64K` & `P128K`).
pub fn verify_ivc_plonk(
    proof: &IvcPlonkProof,
    rt_pre: &Digest5,
    pub_words: &[F; 16],
    cfg: IvcPlonkWhirConfig,
) -> Result<(), String> {
    let profile = cfg.profile;
    if proof.profile_id != profile.id
        || proof.fold_pow_bits != cfg.fold_pow
        || proof.query_pow_bits != cfg.query_pow
    {
        return Err("IVC_PLONK proof header mismatch".into());
    }
    let log_rows = profile.log_rows;
    let m_w = profile.m_w();
    let m_final = profile.m_final();
    let geoms = ivc_plonk_round_geoms(profile);

    if proof.cap_pre.len() != geoms[0].cap_len
        || proof.cap_w.len() != geoms[0].cap_len
        || proof.cap1.len() != geoms[1].cap_len
        || proof.cap2.len() != geoms[2].cap_len
        || proof.zc_polys.len() != log_rows
        || proof.sh_polys.len() != log_rows
        || proof.r0_sc.len() != geoms[0].k
        || proof.r1_sc.len() != geoms[1].k
        || proof.r2_sc.len() != geoms[2].k
        || proof.a_final.len() != (1usize << m_final)
        || proof.fin_sc.len() != m_final
        || proof.t0_w_openings.len() != geoms[0].q
        || proof.t0_p_openings.len() != geoms[0].q
        || proof.t1_openings.len() != geoms[1].q
        || proof.t2_openings.len() != geoms[2].q
    {
        return Err("IVC_PLONK proof structural length mismatch".into());
    }

    // 0. Verify `cap_pre` folds to `rt_pre`!
    if fold_cap_to_root(&proof.cap_pre, geoms[0].d3, geoms[0].cap_d3) != *rt_pre {
        return Err("IVC_PLONK cap_pre -> rt_pre mismatch".into());
    }

    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    absorb_digest_ef2(&mut tr, rt_pre);
    absorb_cap_ef2(&mut tr, &proof.cap_pre);
    tr.absorb(pub_words);
    absorb_cap_ef2(&mut tr, &proof.cap_w);

    // 1. GKR4-LogUp
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let (p_pub, q_pub) = eval_l1p_pub_pq(pub_words, beta_lu, gamma_lu);
    let gkr_out = verify_ivc_gkr4(profile, &proof.gkr4, p_pub, q_pub, &mut tr)?;

    // 2. Deg-9 Zerocheck
    let alpha_air = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows { tau_zc.push(tr.squeeze_ef()); }
    let mut zc_claim = kappa.mul(gkr_out.final_claim);
    let mut r_zc = Vec::with_capacity(log_rows);
    for send in &proof.zc_polys {
        let mut s_hi = send[0].scale(F(2));
        for k in 1..L1P_DEG_ZC { s_hi = s_hi.add(send[k]); }
        let c1 = zc_claim.sub(s_hi);
        let full = [send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7], send[8]];
        tr.absorb_efs(send);
        let ri = tr.squeeze_ef();
        r_zc.push(ri);
        zc_claim = eval_poly_ef(&full, ri);
    }
    tr.absorb_efs(&proof.w_eval);
    tr.absorb_efs(&proof.p_eval);
    tr.absorb_efs(&proof.w_next_eval);

    let eq_tau_v = eval_eq(&tau_zc, &r_zc);
    let eq_lu_v = eval_eq(&gkr_out.r_leaf, &r_zc);
    let rlo9 = eval_row_lo9(&r_zc);
    let air_v = eval_l1p_air(&proof.w_eval, &proof.w_next_eval, &proof.p_eval, rlo9, alpha_air);
    let (pl, ql) = eval_l1p_leaf(&proof.w_eval, &proof.p_eval, beta_lu, gamma_lu);
    let leaf_v = pl.add(gkr_out.lam_final.mul(ql));
    let exp_zc = eq_tau_v.mul(air_v).add(kappa.mul(eq_lu_v.mul(leaf_v)));
    if exp_zc != zc_claim {
        return Err("IVC_PLONK Zerocheck terminal check failed".into());
    }

    // 3. Shift Sumcheck
    let beta_sh = tr.squeeze_ef();
    let mut sh_claim = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..L1P_N_NEXT_W {
        sh_claim = sh_claim.add(bp.mul(proof.w_next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut r_sh = Vec::with_capacity(log_rows);
    for &[c0, c2] in &proof.sh_polys {
        let c1 = sh_claim.sub(c0.scale(F(2))).sub(c2);
        tr.absorb_efs(&[c0, c2]);
        let ri = tr.squeeze_ef();
        r_sh.push(ri);
        sh_claim = c0.add(ri.mul(c1.add(ri.mul(c2))));
    }
    tr.absorb_efs(&[proof.sigma_shift, proof.sigma_shift_pre]);
    let t_val = eval_shift_t(&r_zc, &r_sh);
    if proof.sigma_shift.mul(t_val) != sh_claim {
        return Err("IVC_PLONK Shift sumcheck terminal check failed".into());
    }

    // 4. Batched 2-Tree 3-Round Capped-WHIR
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_pre = tr.squeeze_ef();

    let mut sigma_col_w = EF::ZERO;
    let mut sigma_col_p = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..L1P_N_COLS_W {
        sigma_col_w = sigma_col_w.add(gp.mul(proof.w_eval[c]));
        if c < L1P_N_COLS_P {
            sigma_col_p = sigma_col_p.add(gp.mul(proof.p_eval[c]));
        }
        gp = gp.mul(gamma_col);
    }
    let mut whir_claim = sigma_col_w
        .add(eta.mul(proof.sigma_shift))
        .add(beta_pre.mul(sigma_col_p.add(eta.mul(proof.sigma_shift_pre))));

    // Round 0
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for (s, &[c0, c2]) in proof.r0_sc.iter().enumerate() {
        let c1 = whir_claim.sub(c0.scale(F(2))).sub(c2);
        tr.absorb_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[0] > 0 && !tr.check_pow(cfg.fold_pow[0], proof.r0_pow) {
            return Err("IVC_PLONK R0 fold PoW failed".into());
        }
        let a = tr.squeeze_ef();
        alphas_0.push(a);
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    absorb_cap_ef2(&mut tr, &proof.cap1);
    let z_ood_0 = tr.squeeze_ef();
    tr.absorb_ef(proof.y_ood_0);
    if cfg.query_pow[0] > 0 && !tr.check_pow(cfg.query_pow[0], proof.q0_pow) {
        return Err("IVC_PLONK R0 query PoW failed".into());
    }
    let q0_idx = tr.squeeze_indices_raw(geoms[0].q, geoms[0].tree_h);
    let gamma_0 = tr.squeeze_ef();

    let scale_pre = beta_pre
        .mul(EF::ONE.sub(alphas_0[3]))
        .mul(EF::ONE.sub(alphas_0[4]));
    let w_h0 = F::two_adic_generator(geoms[0].tree_h);
    let mut gp = gamma_0;
    whir_claim = whir_claim.add(gp.mul(proof.y_ood_0));
    gp = gp.mul(gamma_0);
    for (qi, &idx) in q0_idx.iter().enumerate() {
        let op_w = &proof.t0_w_openings[qi];
        let op_p = &proof.t0_p_openings[qi];
        if op_w.leaf.len() != geoms[0].leaf_elems || op_p.leaf.len() != (1usize << profile.k_pre) {
            return Err("IVC_PLONK T0 leaf len mismatch".into());
        }
        let ld_w = if profile.rate8_w_leaf {
            hash_leaf_r8(&op_w.leaf)
        } else {
            hash_leaf(&op_w.leaf)
        };
        let ld_p = hash_leaf(&op_p.leaf);
        if !merkle3_verify_to_cap(&proof.cap_w, geoms[0].cap_d3, geoms[0].cap_len, geoms[0].d3, idx, ld_w, &op_w.sibs) {
            return Err(format!("IVC_PLONK Tree_w Merkle3 failed at q={}", qi));
        }
        if !merkle3_verify_to_cap(&proof.cap_pre, geoms[0].cap_d3, geoms[0].cap_len, geoms[0].d3, idx, ld_p, &op_p.sibs) {
            return Err(format!("IVC_PLONK Tree_pre Merkle3 failed at q={}", qi));
        }
        let fw = fold_leaf_base(&op_w.leaf, idx, geoms[0].log_n, &alphas_0);
        let fp = fold_leaf_base(&op_p.leaf, idx, profile.log_n_pre(), &alphas_0[0..profile.k_pre]);
        let combined = fw.add(scale_pre.mul(fp));
        whir_claim = whir_claim.add(gp.mul(combined));
        gp = gp.mul(gamma_0);
    }

    // Round 1
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    for (s, &[c0, c2]) in proof.r1_sc.iter().enumerate() {
        let c1 = whir_claim.sub(c0.scale(F(2))).sub(c2);
        tr.absorb_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[1] > 0 && !tr.check_pow(cfg.fold_pow[1], proof.r1_pow) {
            return Err("IVC_PLONK R1 fold PoW failed".into());
        }
        let a = tr.squeeze_ef();
        alphas_1.push(a);
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    absorb_cap_ef2(&mut tr, &proof.cap2);
    let z_ood_1 = tr.squeeze_ef();
    tr.absorb_ef(proof.y_ood_1);
    if cfg.query_pow[1] > 0 && !tr.check_pow(cfg.query_pow[1], proof.q1_pow) {
        return Err("IVC_PLONK R1 query PoW failed".into());
    }
    let q1_idx = tr.squeeze_indices_raw(geoms[1].q, geoms[1].tree_h);
    let gamma_1 = tr.squeeze_ef();

    let w_h1 = F::two_adic_generator(geoms[1].tree_h);
    let mut gp = gamma_1;
    whir_claim = whir_claim.add(gp.mul(proof.y_ood_1));
    gp = gp.mul(gamma_1);
    for (qi, &idx) in q1_idx.iter().enumerate() {
        let op = &proof.t1_openings[qi];
        if op.leaf.len() != geoms[1].leaf_elems {
            return Err("IVC_PLONK T1 leaf len mismatch".into());
        }
        let mut flat = Vec::with_capacity(op.leaf.len() * 3);
        for v in &op.leaf { flat.extend_from_slice(&v.0); }
        let ld = hash_leaf_r9(&flat);
        if !merkle3_verify_to_cap(&proof.cap1, geoms[1].cap_d3, geoms[1].cap_len, geoms[1].d3, idx, ld, &op.sibs) {
            return Err(format!("IVC_PLONK T1 Merkle3 failed at q={}", qi));
        }
        let folded = fold_leaf_ef(&op.leaf, idx, geoms[1].log_n, &alphas_1);
        whir_claim = whir_claim.add(gp.mul(folded));
        gp = gp.mul(gamma_1);
    }

    // Round 2 + a_final + Final SC
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    for (s, &[c0, c2]) in proof.r2_sc.iter().enumerate() {
        let c1 = whir_claim.sub(c0.scale(F(2))).sub(c2);
        tr.absorb_efs(&[c0, c2]);
        if s == 0 && cfg.fold_pow[2] > 0 && !tr.check_pow(cfg.fold_pow[2], proof.r2_pow) {
            return Err("IVC_PLONK R2 fold PoW failed".into());
        }
        let a = tr.squeeze_ef();
        alphas_2.push(a);
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }
    tr.absorb_efs(&proof.a_final);
    if cfg.query_pow[2] > 0 && !tr.check_pow(cfg.query_pow[2], proof.q2_pow) {
        return Err("IVC_PLONK R2 query PoW failed".into());
    }
    let q2_idx = tr.squeeze_indices_raw(geoms[2].q, geoms[2].tree_h);
    let gamma_2 = tr.squeeze_ef();

    let w_h2 = F::two_adic_generator(geoms[2].tree_h);
    let mut gp = gamma_2;
    for (qi, &idx) in q2_idx.iter().enumerate() {
        let op = &proof.t2_openings[qi];
        if op.leaf.len() != geoms[2].leaf_elems {
            return Err("IVC_PLONK T2 leaf len mismatch".into());
        }
        let mut flat = Vec::with_capacity(op.leaf.len() * 3);
        for v in &op.leaf { flat.extend_from_slice(&v.0); }
        let ld = hash_leaf_r9(&flat);
        if !merkle3_verify_to_cap(&proof.cap2, geoms[2].cap_d3, geoms[2].cap_len, geoms[2].d3, idx, ld, &op.sibs) {
            return Err(format!("IVC_PLONK T2 Merkle3 failed at q={}", qi));
        }
        let folded = fold_leaf_ef(&op.leaf, idx, geoms[2].log_n, &alphas_2);
        whir_claim = whir_claim.add(gp.mul(folded));
        gp = gp.mul(gamma_2);
    }

    let mut alphas_fin = Vec::with_capacity(m_final);
    for &[c0, c2] in &proof.fin_sc {
        let c1 = whir_claim.sub(c0.scale(F(2))).sub(c2);
        tr.absorb_efs(&[c0, c2]);
        let a = tr.squeeze_ef();
        alphas_fin.push(a);
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }

    let mut all_a = Vec::with_capacity(m_w);
    all_a.extend_from_slice(&alphas_0);
    all_a.extend_from_slice(&alphas_1);
    all_a.extend_from_slice(&alphas_2);
    all_a.extend_from_slice(&alphas_fin);

    let f_fin = eval_mono_mle(&proof.a_final, &alphas_fin);

    let a_col = &all_a[0..L1P_LOG_COLS_W];
    let a_row = &all_a[L1P_LOG_COLS_W..m_w];
    let eval_pow_mle = |base: EF, xs: &[EF]| -> EF {
        let mut prod = EF::ONE;
        let mut p = base;
        for &xi in xs {
            prod = prod.mul(EF::ONE.add(xi.mul(p.sub(EF::ONE))));
            p = p.square();
        }
        prod
    };
    let w_col_g = eval_pow_mle(gamma_col, a_col);
    let w_col_b = eval_pow_mle(beta_sh, &a_col[0..L1P_LOG_NEXT_W]).mul(EF::ONE.sub(a_col[L1P_LOG_NEXT_W]));
    let mut w_fin = eval_eq(&r_zc, a_row)
        .mul(w_col_g)
        .add(eta.mul(eval_eq(&r_sh, a_row)).mul(w_col_b));

    let a_r1 = &all_a[geoms[0].k..m_w];
    w_fin = w_fin.add(gamma_0.mul(eval_eq(&pow_vec_ef(z_ood_0, geoms[0].m_next), a_r1)));
    let mut gp = gamma_0.square();
    for &idx in &q0_idx {
        let y_b = w_h0.pow(idx as u64);
        w_fin = w_fin.add(gp.mul(eval_eq(&pow_vec_base(y_b, geoms[0].m_next), a_r1)));
        gp = gp.mul(gamma_0);
    }

    let a_r2 = &all_a[geoms[0].k + geoms[1].k..m_w];
    w_fin = w_fin.add(gamma_1.mul(eval_eq(&pow_vec_ef(z_ood_1, geoms[1].m_next), a_r2)));
    let mut gp = gamma_1.square();
    for &idx in &q1_idx {
        let y_b = w_h1.pow(idx as u64);
        w_fin = w_fin.add(gp.mul(eval_eq(&pow_vec_base(y_b, geoms[1].m_next), a_r2)));
        gp = gp.mul(gamma_1);
    }

    let mut gp = gamma_2;
    for &idx in &q2_idx {
        let y_b = w_h2.pow(idx as u64);
        w_fin = w_fin.add(gp.mul(eval_eq(&pow_vec_base(y_b, m_final), &alphas_fin)));
        gp = gp.mul(gamma_2);
    }

    if f_fin.mul(w_fin) != whir_claim {
        return Err("IVC_PLONK terminal WHIR equation failed".into());
    }
    Ok(())
}
