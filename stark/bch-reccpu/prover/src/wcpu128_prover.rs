#![allow(dead_code)]
//! Unified Parametric **`WCPU-128`** 1-Tree Non-ZK STARK + `3-ary DM-GL16` Capped-WHIR + `4-ary GKR-LogUp`
//! Prover & Independent Verifier.
//!
//! Supports BOTH verified `whir_bits.py` (`multifold_conservative = True`, `pow <= 28`) profiles:
//! - **`WCPU-128(4K)`** (`LOG_ROWS = 12`, `m0 = 19`, `lb0 = 10`, `K = [5,4,4]`, `ds = [2,2]`, `Q = [22,17,15]`,
//!   `mf = 6`, `cap_d3 = 2` [`9` cap digests/tree]):
//!     * Fast prod (`fp = [27,26,25], qp = [27,25,24]`): **`131.53 b`**
//!     * Hi prod   (`fp = [28,27,26], qp = [27,26,24]`): **`132.11 b`**
//! - **`WCPU-128(8K)`** (`LOG_ROWS = 13`, `m0 = 20`, `lb0 = 6`, `K = [5,4,4]`, `ds = [1,1]`, `Q = [41,26,19]`,
//!   `mf = 7`, `cap_d3 = 3` [`27` cap digests/tree]):
//!     * Prod (`fp = [25,25,25], qp = [25,24,24]`): **`136.53 b`**
//!
//! **Critic 1 M3 Cap Binding:**
//! - Every tree's `3^{cap_d3}` cap digests are absorbed in full into `Gl16Transcript`.
//! - Every query verifies `sibs[0..d3 - cap_d3]` AND checks `cap_idx = leaf_idx / 3^{d3 - cap_d3} < 3^{cap_d3}`
//!   against `cap[cap_idx]`, enforcing all `d3` trits (including the top `cap_d3` trits!).

use std::time::Instant;

use crate::dm_gl16::{
    compress3, hash_leaf, hash_leaf_8x, hash_leaf_r9, hash_leaf_r9_8x, merkle3_depth_for_log2,
    Digest5, Gl16Transcript, Merkle3Tree,
};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::{build_eq_table, eval_eq, GKR4_DEG};
use crate::inner_rv32im::{eval_mono_mle, eval_poly_at_base, eval_poly_ef, pow_vec_base, pow_vec_ef};
use crate::outer_whir::interpolate_deg9;
use crate::rv32im_air::{build_shift_t_table, eval_shift_t};
use crate::wcpu128_air::{
    build_wcpu128_gkr_leaves, eval_wcpu128_combined, eval_wcpu128_pub_pq,
};
use crate::wcpu128_isa::{
    Wcpu128Profile, Wcpu128Trace, DEG_ZC, LOG_COLS, LOG_NEXT, N_COLS, N_NEXT,
};

// ========================================================================= WHIR Config & Geometry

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

pub fn wcpu_round_geoms(profile: Wcpu128Profile) -> [WcpuRoundGeom; 3] {
    let mut m = profile.m0();
    let mut ell = profile.lb0;
    let cap_d3 = profile.cap_d3;
    let mut out = Vec::with_capacity(3);
    for i in 0..3 {
        let k = profile.k[i];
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
        debug_assert!(cap_len <= profile.cap_len());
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

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Wcpu128WhirConfig {
    pub profile: Wcpu128Profile,
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl Wcpu128WhirConfig {
    /// **`WCPU-128(4K)`** fast prod config (`131.53 b` Johnson, `pow <= 27`).
    pub const W4K_PROD_FAST: Self = Self {
        profile: Wcpu128Profile::W4K,
        fold_pow: [27, 26, 25],
        query_pow: [27, 25, 24],
    };

    /// **`WCPU-128(4K)`** high-margin prod config (`132.11 b` Johnson, `pow <= 28`).
    pub const W4K_PROD_HI: Self = Self {
        profile: Wcpu128Profile::W4K,
        fold_pow: [28, 27, 26],
        query_pow: [27, 26, 24],
    };

    /// **`WCPU-128(8K)`** prod config (`130.94 b` conservative `[BCIKS20]` Johnson, `pow <= 28`, `ds = [2,3]`, `cap_len = [8,4,4]`).
    pub const W8K_PROD: Self = Self {
        profile: Wcpu128Profile::W8K,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    /// **`WCPU-128(16K)`** prod config (`132.48 b` conservative `[BCIKS20]` Johnson, `pow <= 28`, `lb0 = 9`, `cap_d3 = 0`).
    pub const W16K_PROD: Self = Self {
        profile: Wcpu128Profile::W16K,
        fold_pow: [28, 28, 28],
        query_pow: [28, 28, 28],
    };

    pub const fn dev_pow8(profile: Wcpu128Profile) -> Self {
        Self {
            profile,
            fold_pow: [8, 8, 8],
            query_pow: [8, 8, 8],
        }
    }

    pub const fn uniform_pow(profile: Wcpu128Profile, bits: u32) -> Self {
        Self {
            profile,
            fold_pow: [bits, bits, bits],
            query_pow: [bits, bits, bits],
        }
    }

    /// Exact `18`-F (`6` aligned `EF`s!) domain header absorbed first into `Gl16Transcript`.
    pub fn header_elems(&self) -> [F; 18] {
        let p = self.profile;
        [
            F(0x5743_5055_3132_3801), // "WCPU128\x01"
            F(p.id as u64),
            F(p.log_rows as u64),
            F(p.m0() as u64),
            F(p.lb0 as u64),
            F(p.cap_d3 as u64),
            F(p.k[0] as u64),
            F(p.k[1] as u64),
            F(p.k[2] as u64),
            F(p.ds[0] as u64),
            F(p.ds[1] as u64),
            F(p.q[0] as u64),
            F(p.q[1] as u64),
            F(p.q[2] as u64),
            F(((self.fold_pow[0] as u64) << 16) | ((self.fold_pow[1] as u64) << 8) | (self.fold_pow[2] as u64)),
            F(((self.query_pow[0] as u64) << 16) | ((self.query_pow[1] as u64) << 8) | (self.query_pow[2] as u64)),
            F(N_COLS as u64),
            F(N_NEXT as u64),
        ]
    }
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

// ========================================================================= Capped 3-ary DM-GL16 Merkle Helpers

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

/// Verify a capped 3-ary `DM-GL16` Merkle path with FULL Critic 1 M3 top-trit enforcement!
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
    // Enforce exact non-empty cap index (`idx < cap_len <= 3^{cap_d3}`) and exact match with `cap[idx]`!
    if idx >= cap_len {
        return false;
    }
    cur == cap[idx]
}

// ========================================================================= Non-ZK 4-ary GKR-LogUp (`4K` & `8K`)

#[inline(always)]
fn add_frac(p0: EF, q0: EF, p1: EF, q1: EF) -> (EF, EF) {
    (p0.mul(q1).add(p1.mul(q0)), q0.mul(q1))
}

#[inline(always)]
pub(crate) fn combine4_frac(p: [EF; 4], q: [EF; 4]) -> (EF, EF) {
    let (p01, q01) = add_frac(p[0], q[0], p[1], q[1]);
    let (p23, q23) = add_frac(p[2], q[2], p[3], q[3]);
    add_frac(p01, q01, p23, q23)
}

#[inline(always)]
fn lerp_ef(a: EF, b: EF, s: EF) -> EF {
    a.add(s.mul(b.sub(a)))
}

#[inline(always)]
pub(crate) fn eval_eq2_pq(ch: &[EF; 8], s0: EF, s1: EF) -> (EF, EF) {
    let p01 = lerp_ef(ch[0], ch[2], s0);
    let p23 = lerp_ef(ch[4], ch[6], s0);
    let q01 = lerp_ef(ch[1], ch[3], s0);
    let q23 = lerp_ef(ch[5], ch[7], s0);
    (lerp_ef(p01, p23, s1), lerp_ef(q01, q23, s1))
}

pub(crate) fn interp_deg5(y: &[EF; 6]) -> [EF; 6] {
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
pub(crate) fn eval_deg5(c: &[EF; 6], x: EF) -> EF {
    c[5].mul(x)
        .add(c[4])
        .mul(x)
        .add(c[3])
        .mul(x)
        .add(c[2])
        .mul(x)
        .add(c[1])
        .mul(x)
        .add(c[0])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuGkrLayerProof {
    pub sc_polys: Vec<[EF; GKR4_DEG]>,
    pub children: [EF; 8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcpuGkrProof {
    /// Len `8` for `4K` (`[p0,q0, p1,q1, p2,q2, p3,q3]`), len `4` for `8K` (`[pl0,ql0, pr0,qr0]`).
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

fn prove_wcpu_gkr4(
    profile: Wcpu128Profile,
    p_leaves: &[EF],
    q_leaves: &[EF],
    p_pub: EF,
    q_pub: EF,
    tr: &mut Gl16Transcript,
) -> Result<(WcpuGkrProof, WcpuGkrOut), String> {
    let n_leaves = profile.n_rows();
    let root_is_4 = profile.gkr_root_is_4();
    let r0_len = profile.gkr_r0_len();
    let n_layers = profile.gkr_layers();
    assert_eq!(p_leaves.len(), n_leaves);
    assert_eq!(q_leaves.len(), n_leaves);

    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); n_layers + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); n_layers + 1];
    layers_p[n_layers] = p_leaves.to_vec();
    layers_q[n_layers] = q_leaves.to_vec();

    for k in (0..n_layers).rev() {
        let len = 1usize << (r0_len + 2 * k);
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];
        let mut lp = vec![EF::ZERO; len];
        let mut lq = vec![EF::ZERO; len];
        for i in 0..len {
            let b = 4 * i;
            let (po, qo) = combine4_frac(
                [cp[b], cp[b + 1], cp[b + 2], cp[b + 3]],
                [cq[b], cq[b + 1], cq[b + 2], cq[b + 3]],
            );
            lp[i] = po;
            lq[i] = qo;
        }
        layers_p[k] = lp;
        layers_q[k] = lq;
    }

    let (root_ch, inv_den0, mut r_cur, mut p_cur, mut q_cur) = if root_is_4 {
        let ch0 = [
            layers_p[0][0], layers_q[0][0],
            layers_p[0][1], layers_q[0][1],
            layers_p[0][2], layers_q[0][2],
            layers_p[0][3], layers_q[0][3],
        ];
        let (p_root, q_root) = combine4_frac(
            [ch0[0], ch0[2], ch0[4], ch0[6]],
            [ch0[1], ch0[3], ch0[5], ch0[7]],
        );
        let (num_all, den_all) = add_frac(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("WCPU GKR4 Layer-0 4-ary grand sum != 0".into());
        }
        if den_all == EF::ZERO {
            return Err("WCPU GKR4 Layer-0 zero denominator".into());
        }
        let inv_den0 = den_all.inv();
        tr.absorb_efs(&ch0);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let (pc, qc) = eval_eq2_pq(&ch0, s0, s1);
        (ch0.to_vec(), inv_den0, vec![s0, s1], pc, qc)
    } else {
        let ch0 = [layers_p[0][0], layers_q[0][0], layers_p[0][1], layers_q[0][1]];
        let (p_root, q_root) = add_frac(ch0[0], ch0[1], ch0[2], ch0[3]);
        let (num_all, den_all) = add_frac(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("WCPU GKR4 Layer-0 binary grand sum != 0".into());
        }
        if den_all == EF::ZERO {
            return Err("WCPU GKR4 Layer-0 zero denominator".into());
        }
        let inv_den0 = den_all.inv();
        tr.absorb_efs(&ch0);
        let s0 = tr.squeeze_ef();
        let pc = lerp_ef(ch0[0], ch0[2], s0);
        let qc = lerp_ef(ch0[1], ch0[3], s0);
        (ch0.to_vec(), inv_den0, vec![s0], pc, qc)
    };

    let mut lam = tr.squeeze_ef();
    let mut claim = p_cur.add(lam.mul(q_cur));
    let mut layer_proofs = Vec::with_capacity(n_layers);

    for k in 1..=n_layers {
        let n_vars = r0_len + 2 * (k - 1);
        let n_nodes = 1usize << n_vars;
        let cp = &layers_p[k];
        let cq = &layers_q[k];

        let mut eq_cur = build_eq_table(&r_cur);
        let mut p_ch: [Vec<EF>; 4] = std::array::from_fn(|_| vec![EF::ZERO; n_nodes]);
        let mut q_ch: [Vec<EF>; 4] = std::array::from_fn(|_| vec![EF::ZERO; n_nodes]);
        for i in 0..n_nodes {
            for j in 0..4 {
                p_ch[j][i] = cp[4 * i + j];
                q_ch[j][i] = cq[4 * i + j];
            }
        }

        let mut sc_polys = Vec::with_capacity(n_vars);
        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let half = 1usize << (n_vars - 1 - round);
            let mut ys = [EF::ZERO; 6];
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let mut cur_e = eq_cur[i0];
                let d_e = eq_cur[i1].sub(cur_e);
                let mut cur_p = [p_ch[0][i0], p_ch[1][i0], p_ch[2][i0], p_ch[3][i0]];
                let mut cur_q = [q_ch[0][i0], q_ch[1][i0], q_ch[2][i0], q_ch[3][i0]];
                let d_p: [EF; 4] = std::array::from_fn(|j| p_ch[j][i1].sub(cur_p[j]));
                let d_q: [EF; 4] = std::array::from_fn(|j| q_ch[j][i1].sub(cur_q[j]));
                for t in 0..6 {
                    let (po, qo) = combine4_frac(cur_p, cur_q);
                    ys[t] = ys[t].add(cur_e.mul(po.add(lam.mul(qo))));
                    if t < 5 {
                        cur_e = cur_e.add(d_e);
                        for j in 0..4 {
                            cur_p[j] = cur_p[j].add(d_p[j]);
                            cur_q[j] = cur_q[j].add(d_q[j]);
                        }
                    }
                }
            }
            let coeffs = interp_deg5(&ys);
            let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
            sc_polys.push(send);
            tr.absorb_efs(&send);

            let c1 = claim
                .sub(send[0].add(send[0]))
                .sub(send[1])
                .sub(send[2])
                .sub(send[3])
                .sub(send[4]);
            let ri = tr.squeeze_ef();
            r_sc.push(ri);
            claim = eval_deg5(&[send[0], c1, send[1], send[2], send[3], send[4]], ri);

            let mut n_e = vec![EF::ZERO; half];
            let mut n_p: [Vec<EF>; 4] = std::array::from_fn(|_| vec![EF::ZERO; half]);
            let mut n_q: [Vec<EF>; 4] = std::array::from_fn(|_| vec![EF::ZERO; half]);
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                n_e[b] = lerp_ef(eq_cur[i0], eq_cur[i1], ri);
                for j in 0..4 {
                    n_p[j][b] = lerp_ef(p_ch[j][i0], p_ch[j][i1], ri);
                    n_q[j][b] = lerp_ef(q_ch[j][i0], q_ch[j][i1], ri);
                }
            }
            eq_cur = n_e;
            p_ch = n_p;
            q_ch = n_q;
        }

        let children = [
            p_ch[0][0], q_ch[0][0],
            p_ch[1][0], q_ch[1][0],
            p_ch[2][0], q_ch[2][0],
            p_ch[3][0], q_ch[3][0],
        ];
        tr.absorb_efs(&children);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        (p_cur, q_cur) = eval_eq2_pq(&children, s0, s1);
        lam = tr.squeeze_ef();
        claim = p_cur.add(lam.mul(q_cur));

        layer_proofs.push(WcpuGkrLayerProof { sc_polys, children });
    }

    Ok((
        WcpuGkrProof {
            root_ch,
            inv_den0,
            layers: layer_proofs,
        },
        WcpuGkrOut {
            r_leaf: r_cur,
            p_leaf: p_cur,
            q_leaf: q_cur,
            lam_final: lam,
            final_claim: claim,
        },
    ))
}

fn verify_wcpu_gkr4(
    profile: Wcpu128Profile,
    proof: &WcpuGkrProof,
    p_pub: EF,
    q_pub: EF,
    tr: &mut Gl16Transcript,
) -> Result<WcpuGkrOut, String> {
    let root_is_4 = profile.gkr_root_is_4();
    let r0_len = profile.gkr_r0_len();
    let n_layers = profile.gkr_layers();
    if proof.layers.len() != n_layers {
        return Err("WCPU GKR4 layer count mismatch".into());
    }

    let (mut r_cur, mut p_cur, mut q_cur) = if root_is_4 {
        if proof.root_ch.len() != 8 {
            return Err("WCPU GKR4 4-ary root_ch len != 8".into());
        }
        let ch0: [EF; 8] = proof.root_ch.as_slice().try_into().unwrap();
        let (p_root, q_root) = combine4_frac(
            [ch0[0], ch0[2], ch0[4], ch0[6]],
            [ch0[1], ch0[3], ch0[5], ch0[7]],
        );
        let (num_all, den_all) = add_frac(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("verify_wcpu_gkr4: Layer-0 4-ary grand sum != 0".into());
        }
        if den_all.mul(proof.inv_den0) != EF::ONE {
            return Err("verify_wcpu_gkr4: Layer-0 zero-denom guard failed".into());
        }
        tr.absorb_efs(&ch0);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let (pc, qc) = eval_eq2_pq(&ch0, s0, s1);
        (vec![s0, s1], pc, qc)
    } else {
        if proof.root_ch.len() != 4 {
            return Err("WCPU GKR4 binary root_ch len != 4".into());
        }
        let ch0: [EF; 4] = proof.root_ch.as_slice().try_into().unwrap();
        let (p_root, q_root) = add_frac(ch0[0], ch0[1], ch0[2], ch0[3]);
        let (num_all, den_all) = add_frac(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("verify_wcpu_gkr4: Layer-0 binary grand sum != 0".into());
        }
        if den_all.mul(proof.inv_den0) != EF::ONE {
            return Err("verify_wcpu_gkr4: Layer-0 zero-denom guard failed".into());
        }
        tr.absorb_efs(&ch0);
        let s0 = tr.squeeze_ef();
        let pc = lerp_ef(ch0[0], ch0[2], s0);
        let qc = lerp_ef(ch0[1], ch0[3], s0);
        (vec![s0], pc, qc)
    };

    let mut lam = tr.squeeze_ef();
    let mut claim = p_cur.add(lam.mul(q_cur));

    for k in 1..=n_layers {
        let lp = &proof.layers[k - 1];
        let n_vars = r0_len + 2 * (k - 1);
        if lp.sc_polys.len() != n_vars {
            return Err(format!("WCPU GKR4 layer {} sc_polys len mismatch", k));
        }
        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let send = &lp.sc_polys[round];
            tr.absorb_efs(send);
            let c1 = claim
                .sub(send[0].add(send[0]))
                .sub(send[1])
                .sub(send[2])
                .sub(send[3])
                .sub(send[4]);
            let ri = tr.squeeze_ef();
            r_sc.push(ri);
            claim = eval_deg5(&[send[0], c1, send[1], send[2], send[3], send[4]], ri);
        }
        let ch = &lp.children;
        let (p_out, q_out) = combine4_frac(
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        if eq_v.mul(p_out.add(lam.mul(q_out))) != claim {
            return Err(format!("verify_wcpu_gkr4: layer {} terminal mismatch", k));
        }
        tr.absorb_efs(ch);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        (p_cur, q_cur) = eval_eq2_pq(ch, s0, s1);
        lam = tr.squeeze_ef();
        claim = p_cur.add(lam.mul(q_cur));
    }

    Ok(WcpuGkrOut {
        r_leaf: r_cur,
        p_leaf: p_cur,
        q_leaf: q_cur,
        lam_final: lam,
        final_claim: claim,
    })
}

// ========================================================================= Column-LSB `eval_w0_wcpu128` & Leaf Folds

/// Analytic initial WHIR weight `w0(z)` for Column-LSB `WCPU-128` (`z_col = z[0..7]`, `z_row = z[7..m0]`):
/// `w0(z) = eq(r_zc, z_row) * prod_{b=0..7} (1 - z_b + gamma_col^{2^b} * z_b)`
///        `+ eta * eq(r_sh, z_row) * (1 - z_5) * (1 - z_6) * prod_{b=0..5} (1 - z_b + beta_sh^{2^b} * z_b)`.
pub fn eval_w0_wcpu128(
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let log_rows = r_zc.len();
    debug_assert_eq!(z.len(), log_rows + LOG_COLS);
    debug_assert_eq!(r_sh.len(), log_rows);
    let z_row = &z[LOG_COLS..];

    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..LOG_COLS {
        let zb = z[b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        if b + 1 < LOG_COLS {
            gp = gp.square();
        }
    }

    let mut col_w_beta = EF::ONE.sub(z[5]).mul(EF::ONE.sub(z[6])); // gates col < 32
    let mut bp = beta_sh;
    for b in 0..LOG_NEXT {
        let zb = z[b];
        col_w_beta = col_w_beta.mul(EF::ONE.sub(zb).add(bp.mul(zb)));
        if b + 1 < LOG_NEXT {
            bp = bp.square();
        }
    }

    eval_eq(r_zc, z_row)
        .mul(col_w_gamma)
        .add(eta.mul(eval_eq(r_sh, z_row).mul(col_w_beta)))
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

// ========================================================================= Streaming AVX-512F 3-ary DM-GL16 Trees

pub(crate) fn build_tree3_base_streaming(f_mono: &[F], g: &WcpuRoundGeom) -> Merkle3Tree {
    let m = g.m;
    let ell = g.ell;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - g.k);
    let leaf_elems = g.leaf_elems;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(g.log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, g.k)).collect();

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(24);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << g.tree_h];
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
                if st >= en {
                    continue;
                }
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
                                    leaf8[lane][pos] = buf[(q + lane) + (br_ref[pos] << (m - g.k))];
                                }
                            }
                            let refs: [&[F]; 8] = std::array::from_fn(|l| leaf8[l].as_slice());
                            let res = hash_leaf_8x(&refs);
                            digs_c[q..q + 8].copy_from_slice(&res);
                            q += 8;
                        }
                        while q < q_per_coset {
                            for pos in 0..leaf_elems {
                                leaf8[0][pos] = buf[q + (br_ref[pos] << (m - g.k))];
                            }
                            digs_c[q] = hash_leaf(&leaf8[0]);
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
    Merkle3Tree::from_leaves_with_depth(leaf_digests, g.d3)
}

pub(crate) fn open_tree_base_leaf(f_mono: &[F], g: &WcpuRoundGeom, leaf_idx: usize, tw: &[F]) -> Vec<F> {
    let c = leaf_idx & ((1 << g.ell) - 1);
    let q = leaf_idx >> g.ell;
    let w_n = F::two_adic_generator(g.log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![F::ZERO; 1 << g.m];
    eval_coset_base(f_mono, g.m, shift, tw, &mut buf);
    let mut vals = vec![F::ZERO; g.leaf_elems];
    for pos in 0..g.leaf_elems {
        let j = bitrev(pos, g.k);
        vals[pos] = buf[q + (j << (g.m - g.k))];
    }
    vals
}

pub(crate) fn build_tree3_ef_streaming(f_mono: &[EF], g: &WcpuRoundGeom) -> Merkle3Tree {
    let m = g.m;
    let ell = g.ell;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - g.k);
    let leaf_elems = g.leaf_elems;
    let leaf_f_len = leaf_elems * 3;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(g.log_n);
    let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, g.k)).collect();

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(24);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << g.tree_h];
    let cosets_per_batch = (n_threads * 16).min(n_cosets);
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
                if st >= en {
                    continue;
                }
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
                                    let v = buf[(q + lane) + (br_ref[pos] << (m - g.k))];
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
                                let v = buf[q + (br_ref[pos] << (m - g.k))];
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
    Merkle3Tree::from_leaves_with_depth(leaf_digests, g.d3)
}

pub(crate) fn open_tree_ef_leaf(f_mono: &[EF], g: &WcpuRoundGeom, leaf_idx: usize, tw: &[F]) -> Vec<EF> {
    let c = leaf_idx & ((1 << g.ell) - 1);
    let q = leaf_idx >> g.ell;
    let w_n = F::two_adic_generator(g.log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << g.m];
    eval_coset_ef(f_mono, g.m, shift, tw, &mut buf);
    let mut vals = vec![EF::ZERO; g.leaf_elems];
    for pos in 0..g.leaf_elems {
        let j = bitrev(pos, g.k);
        vals[pos] = buf[q + (j << (g.m - g.k))];
    }
    vals
}

pub(crate) fn fold_deg2_step(
    f_evals: &mut Vec<EF>,
    w_evals: &mut Vec<EF>,
    tr: &mut Gl16Transcript,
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

// ========================================================================= Proof Struct & Prover / Verifier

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wcpu128Proof {
    pub profile_id: u8,
    pub fold_pow_bits: [u32; 3],
    pub query_pow_bits: [u32; 3],
    pub cap0: Vec<Digest5>,
    pub gkr4: WcpuGkrProof,
    pub zc_polys: Vec<[EF; DEG_ZC]>,
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    pub sh_polys: Vec<[EF; 2]>,
    pub sigma_shift: EF,

    // WHIR Round 0 (`K0 = 5`)
    pub r0_sc: Vec<[EF; 2]>,
    pub r0_pow: u64,
    pub cap1: Vec<Digest5>,
    pub y_ood_0: EF,
    pub q0_pow: u64,

    // WHIR Round 1 (`K1 = 4`)
    pub r1_sc: Vec<[EF; 2]>,
    pub r1_pow: u64,
    pub cap2: Vec<Digest5>,
    pub y_ood_1: EF,
    pub q1_pow: u64,

    // WHIR Round 2 (`K2 = 4`) + `a_final` + Final SC
    pub r2_sc: Vec<[EF; 2]>,
    pub r2_pow: u64,
    pub a_final: Vec<EF>,
    pub fin_sc: Vec<[EF; 2]>,
    pub q2_pow: u64,

    // Capped 3-ary DM-GL16 Merkle Openings (Non-ZK -> 0 leaf salts!)
    pub t0_openings: Vec<WcpuTree0Opening>,
    pub t1_openings: Vec<WcpuTreeEfOpening>,
    pub t2_openings: Vec<WcpuTreeEfOpening>,
}

#[derive(Clone, Debug)]
pub struct Wcpu128Stats {
    pub ms_tree0: f64,
    pub ms_gkr4: f64,
    pub ms_zc: f64,
    pub ms_sh: f64,
    pub ms_whir: f64,
    pub ms_total: f64,
}

/// Prove a `WCPU-128(4K)` or `WCPU-128(8K)` trace (`1-Tree Non-ZK`, capped 3-ary `DM-GL16` WHIR + 4-ary GKR-LogUp)!
pub fn prove_wcpu128(
    trace: &Wcpu128Trace,
    cfg: Wcpu128WhirConfig,
) -> Result<(Wcpu128Proof, Wcpu128Stats), String> {
    let t_total = Instant::now();
    let profile = cfg.profile;
    if trace.profile != profile {
        return Err("trace profile != config profile".into());
    }
    let log_rows = profile.log_rows;
    let n_rows = profile.n_rows();
    let m0 = profile.m0();
    let m_final = profile.m_final();
    let geoms = wcpu_round_geoms(profile);

    // 1. Commit `f0` (Column-LSB) via streaming AVX-512F 3-ary `DM-GL16` Tree 0
    let t0 = Instant::now();
    let f0_evals = trace.to_f0_evals();
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, m0);
    let tree0 = build_tree3_base_streaming(&f0_mono, &geoms[0]);
    let cap0 = merkle3_extract_cap(&tree0, geoms[0].cap_d3, geoms[0].cap_len);
    let ms_tree0 = t0.elapsed().as_secs_f64() * 1000.0;

    // 2. Initialize `Gl16Transcript`: header + `rom_hash` + `pub_words` + `cap0`
    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    absorb_digest_ef2(&mut tr, &trace.rom_hash);
    tr.absorb(&trace.pub_words);
    absorb_cap_ef2(&mut tr, &cap0);

    // 3. Non-ZK `4-ary GKR-LogUp` (`4K`: 4^6 = 30 SC rds; `8K`: 2*4^6 = 36 SC rds)
    let t_gkr = Instant::now();
    let beta_lu = tr.squeeze_ef();
    let gamma_lu = tr.squeeze_ef();
    let (p_leaves, q_leaves) = build_wcpu128_gkr_leaves(trace, beta_lu, gamma_lu);
    let (p_pub, q_pub) = eval_wcpu128_pub_pq(&trace.pub_words, beta_lu, gamma_lu);
    let (gkr4, gkr_out) = prove_wcpu_gkr4(profile, &p_leaves, &q_leaves, p_pub, q_pub, &mut tr)?;
    let ms_gkr4 = t_gkr.elapsed().as_secs_f64() * 1000.0;

    // 4. `LOG_ROWS`-Round Deg-9 Outer Zerocheck (`WCPU-128` AIR + 4-frac Leaf)
    let t_zc = Instant::now();
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau_zc.push(tr.squeeze_ef());
    }
    let mut eq_tau = build_eq_table(&tau_zc);
    let mut eq_leaf = build_eq_table(&gkr_out.r_leaf);
    let mut cur_col: Vec<[EF; N_COLS]> = (0..n_rows)
        .map(|r| std::array::from_fn(|c| EF::from_base(trace.rows[r][c])))
        .collect();
    let mut cur_nxt: Vec<[EF; N_NEXT]> = (0..n_rows)
        .map(|r| {
            let rn = (r + 1) & (n_rows - 1);
            std::array::from_fn(|c| EF::from_base(trace.rows[rn][c]))
        })
        .collect();

    let mut zc_polys = Vec::with_capacity(log_rows);
    let mut r_zc = Vec::with_capacity(log_rows);
    let mut zc_claim = alpha_lu.mul(gkr_out.final_claim);
    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(16);

    for round in 0..log_rows {
        let half = 1usize << (log_rows - 1 - round);
        let r_zc_prefix = &r_zc;
        let eval_range = |b_start: usize, b_end: usize| -> [EF; DEG_ZC + 1] {
            let mut ys = [EF::ZERO; DEG_ZC + 1];
            let mut r_pt = vec![EF::ZERO; log_rows];
            for k in 0..round {
                r_pt[k] = r_zc_prefix[k];
            }
            for b in b_start..b_end {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                for rem in 0..(log_rows - 1 - round) {
                    r_pt[round + 1 + rem] = if ((b >> rem) & 1) != 0 { EF::ONE } else { EF::ZERO };
                }
                let mut e_t = eq_tau[i0];
                let d_et = eq_tau[i1].sub(e_t);
                let mut e_l = eq_leaf[i0];
                let d_el = eq_leaf[i1].sub(e_l);
                let mut c_cur = cur_col[i0];
                let d_c: [EF; N_COLS] = std::array::from_fn(|j| cur_col[i1][j].sub(c_cur[j]));
                let mut n_cur = cur_nxt[i0];
                let d_n: [EF; N_NEXT] = std::array::from_fn(|j| cur_nxt[i1][j].sub(n_cur[j]));
                for t in 0..=DEG_ZC {
                    r_pt[round] = EF::from_base(F(t as u64));
                    let v = eval_wcpu128_combined(
                        &r_pt,
                        &c_cur,
                        &n_cur,
                        &trace.rom_hash,
                        e_t,
                        e_l,
                        alpha_air,
                        alpha_lu,
                        beta_lu,
                        gamma_lu,
                        gkr_out.lam_final,
                    );
                    ys[t] = ys[t].add(v);
                    if t < DEG_ZC {
                        e_t = e_t.add(d_et);
                        e_l = e_l.add(d_el);
                        for j in 0..N_COLS {
                            c_cur[j] = c_cur[j].add(d_c[j]);
                        }
                        for j in 0..N_NEXT {
                            n_cur[j] = n_cur[j].add(d_n[j]);
                        }
                    }
                }
            }
            ys
        };

        let ys = if half >= 128 {
            let chunk = (half + n_threads - 1) / n_threads;
            let parts: Vec<[EF; DEG_ZC + 1]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let st = t * chunk;
                    let en = (st + chunk).min(half);
                    if st < en {
                        let er = &eval_range;
                        hs.push(s.spawn(move || er(st, en)));
                    }
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut sum = [EF::ZERO; DEG_ZC + 1];
            for p in parts {
                for t in 0..=DEG_ZC {
                    sum[t] = sum[t].add(p[t]);
                }
            }
            sum
        } else {
            eval_range(0, half)
        };

        let coeffs = interpolate_deg9(&ys);
        let send: [EF; DEG_ZC] = [
            coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8],
            coeffs[9],
        ];
        debug_assert_eq!(
            ys[0].add(ys[1]),
            zc_claim,
            "WCPU-128 ZC round {} sum mismatch",
            round
        );
        tr.absorb_efs(&send);
        let ri = tr.squeeze_ef();
        r_zc.push(ri);
        zc_claim = eval_poly_ef(&coeffs, ri);
        zc_polys.push(send);

        let mut next_et = vec![EF::ZERO; half];
        let mut next_el = vec![EF::ZERO; half];
        let mut next_col = vec![[EF::ZERO; N_COLS]; half];
        let mut next_nxt = vec![[EF::ZERO; N_NEXT]; half];
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            next_et[b] = lerp_ef(eq_tau[i0], eq_tau[i1], ri);
            next_el[b] = lerp_ef(eq_leaf[i0], eq_leaf[i1], ri);
            for j in 0..N_COLS {
                next_col[b][j] = lerp_ef(cur_col[i0][j], cur_col[i1][j], ri);
            }
            for j in 0..N_NEXT {
                next_nxt[b][j] = lerp_ef(cur_nxt[i0][j], cur_nxt[i1][j], ri);
            }
        }
        eq_tau = next_et;
        eq_leaf = next_el;
        cur_col = next_col;
        cur_nxt = next_nxt;
    }

    let col_eval = cur_col[0];
    let next_eval = cur_nxt[0];
    tr.absorb_efs(&col_eval);
    tr.absorb_efs(&next_eval);
    debug_assert_eq!(
        eval_wcpu128_combined(
            &r_zc,
            &col_eval,
            &next_eval,
            &trace.rom_hash,
            eq_tau[0],
            eq_leaf[0],
            alpha_air,
            alpha_lu,
            beta_lu,
            gamma_lu,
            gkr_out.lam_final,
        ),
        zc_claim
    );
    let ms_zc = t_zc.elapsed().as_secs_f64() * 1000.0;

    // 5. `LOG_ROWS`-Round Deg-2 Shift Sumcheck (`next_eval[0..32]` -> `sigma_shift` at `r_sh`)
    let t_sh = Instant::now();
    let beta_sh = tr.squeeze_ef();
    let mut b_pows = [EF::ONE; N_NEXT];
    for j in 1..N_NEXT {
        b_pows[j] = b_pows[j - 1].mul(beta_sh);
    }
    let mut sh_f: Vec<EF> = (0..n_rows)
        .map(|r| {
            let mut acc = EF::ZERO;
            for j in 0..N_NEXT {
                acc = acc.add(b_pows[j].scale(trace.rows[r][j]));
            }
            acc
        })
        .collect();
    let mut sh_t = build_shift_t_table(&r_zc);
    let mut sh_polys = Vec::with_capacity(log_rows);
    let mut r_sh = Vec::with_capacity(log_rows);
    for _round in 0..log_rows {
        let (send, _, ri) = fold_deg2_step(&mut sh_f, &mut sh_t, &mut tr, 0);
        sh_polys.push(send);
        r_sh.push(ri);
    }
    let sigma_shift = sh_f[0];
    tr.absorb_ef(sigma_shift);
    let ms_sh = t_sh.elapsed().as_secs_f64() * 1000.0;

    // 6. 3-Round Capped WHIR (`K = [5, 4, 4]`, Column-LSB)
    let t_whir = Instant::now();
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();
    let eq_r_zc = build_eq_table(&r_zc);
    let eq_r_sh = build_eq_table(&r_sh);
    let mut g_pows = [EF::ONE; N_COLS];
    for c in 1..N_COLS {
        g_pows[c] = g_pows[c - 1].mul(gamma_col);
    }
    let mut w_cur = vec![EF::ZERO; 1usize << m0];
    for r in 0..n_rows {
        let base = r << LOG_COLS;
        let er = eq_r_zc[r];
        let es = eq_r_sh[r].mul(eta);
        for c in 0..N_COLS {
            let mut v = er.mul(g_pows[c]);
            if c < N_NEXT {
                v = v.add(es.mul(b_pows[c]));
            }
            w_cur[base + c] = v;
        }
    }

    // Round 0 (`K0 = 5`) -> `Tree 1`
    let mut r0_sc = Vec::with_capacity(geoms[0].k);
    let mut r0_pow = 0u64;
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for s in 0..geoms[0].k {
        let pbits = if s == 0 { cfg.fold_pow[0] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r0_sc.push(send);
        if s == 0 {
            r0_pow = nonce;
        }
        alphas_0.push(a);
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, geoms[1].m);
    let tree1 = build_tree3_ef_streaming(&f1_mono, &geoms[1]);
    let cap1 = merkle3_extract_cap(&tree1, geoms[1].cap_d3, geoms[1].cap_len);
    absorb_cap_ef2(&mut tr, &cap1);

    let z_ood_0 = tr.squeeze_ef();
    let y_ood_0 = eval_poly_ef(&f1_mono, z_ood_0);
    tr.absorb_ef(y_ood_0);
    let q0_pow = if cfg.query_pow[0] > 0 { tr.grind_pow(cfg.query_pow[0]) } else { 0 };
    let q0_idxs = tr.squeeze_indices_raw(geoms[0].q, geoms[0].tree_h);
    let gamma_0 = tr.squeeze_ef();

    let tw0 = precompute_twiddles(m0);
    let t0_openings: Vec<WcpuTree0Opening> = q0_idxs
        .iter()
        .map(|&idx| WcpuTree0Opening {
            leaf: open_tree_base_leaf(&f0_mono, &geoms[0], idx, &tw0),
            sibs: merkle3_open_to_cap(&tree0, idx, geoms[0].cap_d3),
        })
        .collect();
    drop(tree0);
    drop(f0_mono);
    drop(tw0);

    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_0, geoms[0].m_next));
        for i in 0..w_cur.len() {
            w_cur[i] = w_cur[i].add(gamma_0.mul(ood_eq[i]));
        }
        let w_t0 = F::two_adic_generator(geoms[0].tree_h);
        let mut gp = gamma_0.square();
        for (j, &idx) in q0_idxs.iter().enumerate() {
            let u_j = w_t0.pow(idx as u64);
            debug_assert_eq!(
                fold_leaf_base(&t0_openings[j].leaf, idx, geoms[0].log_n, &alphas_0),
                eval_poly_at_base(&f1_mono, u_j)
            );
            let u_eq = build_eq_table(&pow_vec_base(u_j, geoms[0].m_next));
            for i in 0..w_cur.len() {
                w_cur[i] = w_cur[i].add(gp.mul(u_eq[i]));
            }
            gp = gp.mul(gamma_0);
        }
    }

    // Round 1 (`K1 = 4`) -> `Tree 2`
    let mut r1_sc = Vec::with_capacity(geoms[1].k);
    let mut r1_pow = 0u64;
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    for s in 0..geoms[1].k {
        let pbits = if s == 0 { cfg.fold_pow[1] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r1_sc.push(send);
        if s == 0 {
            r1_pow = nonce;
        }
        alphas_1.push(a);
    }

    let mut f2_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f2_mono, geoms[2].m);
    let tree2 = build_tree3_ef_streaming(&f2_mono, &geoms[2]);
    let cap2 = merkle3_extract_cap(&tree2, geoms[2].cap_d3, geoms[2].cap_len);
    absorb_cap_ef2(&mut tr, &cap2);

    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = eval_poly_ef(&f2_mono, z_ood_1);
    tr.absorb_ef(y_ood_1);
    let q1_pow = if cfg.query_pow[1] > 0 { tr.grind_pow(cfg.query_pow[1]) } else { 0 };
    let q1_idxs = tr.squeeze_indices_raw(geoms[1].q, geoms[1].tree_h);
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(geoms[1].m);
    let t1_openings: Vec<WcpuTreeEfOpening> = q1_idxs
        .iter()
        .map(|&idx| WcpuTreeEfOpening {
            leaf: open_tree_ef_leaf(&f1_mono, &geoms[1], idx, &tw1),
            sibs: merkle3_open_to_cap(&tree1, idx, geoms[1].cap_d3),
        })
        .collect();
    drop(tree1);
    drop(f1_mono);
    drop(tw1);

    {
        let ood_eq = build_eq_table(&pow_vec_ef(z_ood_1, geoms[1].m_next));
        for i in 0..w_cur.len() {
            w_cur[i] = w_cur[i].add(gamma_1.mul(ood_eq[i]));
        }
        let w_t1 = F::two_adic_generator(geoms[1].tree_h);
        let mut gp = gamma_1.square();
        for (j, &idx) in q1_idxs.iter().enumerate() {
            let u_j = w_t1.pow(idx as u64);
            debug_assert_eq!(
                fold_leaf_ef(&t1_openings[j].leaf, idx, geoms[1].log_n, &alphas_1),
                eval_poly_at_base(&f2_mono, u_j)
            );
            let u_eq = build_eq_table(&pow_vec_base(u_j, geoms[1].m_next));
            for i in 0..w_cur.len() {
                w_cur[i] = w_cur[i].add(gp.mul(u_eq[i]));
            }
            gp = gp.mul(gamma_1);
        }
    }

    // Round 2 (`K2 = 4`) -> `a_final` + `q2_pow` + `q2_idxs` + `gamma_2`-batched `fin_sc` (`m_final`)
    let mut r2_sc = Vec::with_capacity(geoms[2].k);
    let mut r2_pow = 0u64;
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    for s in 0..geoms[2].k {
        let pbits = if s == 0 { cfg.fold_pow[2] } else { 0 };
        let (send, nonce, a) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, pbits);
        r2_sc.push(send);
        if s == 0 {
            r2_pow = nonce;
        }
        alphas_2.push(a);
    }

    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, m_final);
    tr.absorb_efs(&a_final);

    let q2_pow = if cfg.query_pow[2] > 0 { tr.grind_pow(cfg.query_pow[2]) } else { 0 };
    let q2_idxs = tr.squeeze_indices_raw(geoms[2].q, geoms[2].tree_h);
    let gamma_2 = tr.squeeze_ef();

    let tw2 = precompute_twiddles(geoms[2].m);
    let t2_openings: Vec<WcpuTreeEfOpening> = q2_idxs
        .iter()
        .map(|&idx| WcpuTreeEfOpening {
            leaf: open_tree_ef_leaf(&f2_mono, &geoms[2], idx, &tw2),
            sibs: merkle3_open_to_cap(&tree2, idx, geoms[2].cap_d3),
        })
        .collect();
    drop(tree2);
    drop(f2_mono);
    drop(tw2);

    // Batch all `Q2` Tree-2 evaluation checks `a_final(u_j) == fv_j` into `fin_sc` via `gamma_2^{j+1}` (`> 188 b` SZ)!
    {
        let w_t2 = F::two_adic_generator(geoms[2].tree_h);
        let mut gp = gamma_2;
        for (j, &idx) in q2_idxs.iter().enumerate() {
            let u_j = w_t2.pow(idx as u64);
            debug_assert_eq!(
                fold_leaf_ef(&t2_openings[j].leaf, idx, geoms[2].log_n, &alphas_2),
                eval_poly_at_base(&a_final, u_j)
            );
            let u_eq = build_eq_table(&pow_vec_base(u_j, m_final));
            for i in 0..w_cur.len() {
                w_cur[i] = w_cur[i].add(gp.mul(u_eq[i]));
            }
            gp = gp.mul(gamma_2);
        }
    }

    let mut fin_sc = Vec::with_capacity(m_final);
    for _ in 0..m_final {
        let (send, _, _) = fold_deg2_step(&mut f_cur, &mut w_cur, &mut tr, 0);
        fin_sc.push(send);
    }

    let ms_whir = t_whir.elapsed().as_secs_f64() * 1000.0;
    let ms_total = t_total.elapsed().as_secs_f64() * 1000.0;

    Ok((
        Wcpu128Proof {
            profile_id: profile.id,
            fold_pow_bits: cfg.fold_pow,
            query_pow_bits: cfg.query_pow,
            cap0,
            gkr4,
            zc_polys,
            col_eval,
            next_eval,
            sh_polys,
            sigma_shift,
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
            t0_openings,
            t1_openings,
            t2_openings,
        },
        Wcpu128Stats {
            ms_tree0,
            ms_gkr4,
            ms_zc,
            ms_sh,
            ms_whir,
            ms_total,
        },
    ))
}

/// Independent Verifier for **`WCPU-128(4K)`** and **`WCPU-128(8K)`**!
pub fn verify_wcpu128(
    proof: &Wcpu128Proof,
    rom_hash: &Digest5,
    pub_words: &[F; 16],
    cfg: Wcpu128WhirConfig,
) -> Result<(), String> {
    let profile = cfg.profile;
    if proof.profile_id != profile.id {
        return Err("WCPU-128 proof profile_id mismatch".into());
    }
    if proof.fold_pow_bits != cfg.fold_pow || proof.query_pow_bits != cfg.query_pow {
        return Err("WCPU-128 proof PoW config mismatch".into());
    }
    let log_rows = profile.log_rows;
    let m0 = profile.m0();
    let m_final = profile.m_final();
    let geoms = wcpu_round_geoms(profile);
    if proof.cap0.len() != geoms[0].cap_len
        || proof.cap1.len() != geoms[1].cap_len
        || proof.cap2.len() != geoms[2].cap_len
    {
        return Err("WCPU-128 cap length mismatch".into());
    }
    if proof.zc_polys.len() != log_rows || proof.sh_polys.len() != log_rows {
        return Err("WCPU-128 ZC/SH round count mismatch".into());
    }
    if proof.r0_sc.len() != geoms[0].k
        || proof.r1_sc.len() != geoms[1].k
        || proof.r2_sc.len() != geoms[2].k
        || proof.fin_sc.len() != m_final
        || proof.a_final.len() != (1usize << m_final)
    {
        return Err("WCPU-128 WHIR SC/a_final length mismatch".into());
    }

    // 1. Transcript init
    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    absorb_digest_ef2(&mut tr, rom_hash);
    tr.absorb(pub_words);
    absorb_cap_ef2(&mut tr, &proof.cap0);

    // 2. 4-ary GKR-LogUp
    let beta_lu = tr.squeeze_ef();
    let gamma_lu = tr.squeeze_ef();
    let (p_pub, q_pub) = eval_wcpu128_pub_pq(pub_words, beta_lu, gamma_lu);
    let gkr_out = verify_wcpu_gkr4(profile, &proof.gkr4, p_pub, q_pub, &mut tr)?;

    // 3. Deg-9 Outer Zerocheck
    let alpha_air = tr.squeeze_ef();
    let alpha_lu = tr.squeeze_ef();
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau_zc.push(tr.squeeze_ef());
    }
    let mut zc_claim = alpha_lu.mul(gkr_out.final_claim);
    let mut r_zc = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send = &proof.zc_polys[round];
        tr.absorb_efs(send);
        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for &c in &send[1..] {
            c1 = c1.sub(c);
        }
        let ri = tr.squeeze_ef();
        r_zc.push(ri);
        let full = [
            send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7], send[8],
        ];
        zc_claim = eval_poly_ef(&full, ri);
    }
    tr.absorb_efs(&proof.col_eval);
    tr.absorb_efs(&proof.next_eval);

    let eq_tau = eval_eq(&tau_zc, &r_zc);
    let eq_leaf = eval_eq(&gkr_out.r_leaf, &r_zc);
    let zc_rhs = eval_wcpu128_combined(
        &r_zc,
        &proof.col_eval,
        &proof.next_eval,
        rom_hash,
        eq_tau,
        eq_leaf,
        alpha_air,
        alpha_lu,
        beta_lu,
        gamma_lu,
        gkr_out.lam_final,
    );
    if zc_rhs != zc_claim {
        return Err("WCPU-128 Zerocheck terminal check failed".into());
    }

    // 4. Deg-2 Shift Sumcheck
    let beta_sh = tr.squeeze_ef();
    let mut sh_claim = eval_poly_ef(&proof.next_eval, beta_sh);
    let mut r_sh = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send = &proof.sh_polys[round];
        tr.absorb_efs(send);
        let c1 = sh_claim.sub(send[0].add(send[0])).sub(send[1]);
        let ri = tr.squeeze_ef();
        r_sh.push(ri);
        sh_claim = eval_poly_ef(&[send[0], c1, send[1]], ri);
    }
    tr.absorb_ef(proof.sigma_shift);
    if proof.sigma_shift.mul(eval_shift_t(&r_zc, &r_sh)) != sh_claim {
        return Err("WCPU-128 Shift sumcheck terminal check failed".into());
    }

    // 5. 3-Round Capped WHIR
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut whir_claim = eval_poly_ef(&proof.col_eval, gamma_col).add(eta.mul(proof.sigma_shift));

    // Round 0
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for s in 0..geoms[0].k {
        let send = &proof.r0_sc[s];
        tr.absorb_efs(send);
        if s == 0 && cfg.fold_pow[0] > 0 && !tr.check_pow(cfg.fold_pow[0], proof.r0_pow) {
            return Err("WCPU-128 WHIR R0 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_0.push(a);
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    absorb_cap_ef2(&mut tr, &proof.cap1);
    let z_ood_0 = tr.squeeze_ef();
    tr.absorb_ef(proof.y_ood_0);
    if cfg.query_pow[0] > 0 && !tr.check_pow(cfg.query_pow[0], proof.q0_pow) {
        return Err("WCPU-128 WHIR R0 query PoW failed".into());
    }
    let q0_idxs = tr.squeeze_indices_raw(geoms[0].q, geoms[0].tree_h);
    let gamma_0 = tr.squeeze_ef();

    if proof.t0_openings.len() != geoms[0].q {
        return Err("WCPU-128 Tree 0 opening count mismatch".into());
    }
    whir_claim = whir_claim.add(gamma_0.mul(proof.y_ood_0));
    let mut gp0 = gamma_0.square();
    for (j, &idx) in q0_idxs.iter().enumerate() {
        let op = &proof.t0_openings[j];
        if op.leaf.len() != geoms[0].leaf_elems {
            return Err("WCPU-128 Tree 0 leaf len mismatch".into());
        }
        let ld = hash_leaf(&op.leaf);
        if !merkle3_verify_to_cap(
            &proof.cap0,
            geoms[0].cap_d3,
            geoms[0].cap_len,
            geoms[0].d3,
            idx,
            ld,
            &op.sibs,
        ) {
            return Err(format!("WCPU-128 Tree 0 Merkle cap verify failed at query {}", j));
        }
        let fv = fold_leaf_base(&op.leaf, idx, geoms[0].log_n, &alphas_0);
        whir_claim = whir_claim.add(gp0.mul(fv));
        gp0 = gp0.mul(gamma_0);
    }

    // Round 1
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    for s in 0..geoms[1].k {
        let send = &proof.r1_sc[s];
        tr.absorb_efs(send);
        if s == 0 && cfg.fold_pow[1] > 0 && !tr.check_pow(cfg.fold_pow[1], proof.r1_pow) {
            return Err("WCPU-128 WHIR R1 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_1.push(a);
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    absorb_cap_ef2(&mut tr, &proof.cap2);
    let z_ood_1 = tr.squeeze_ef();
    tr.absorb_ef(proof.y_ood_1);
    if cfg.query_pow[1] > 0 && !tr.check_pow(cfg.query_pow[1], proof.q1_pow) {
        return Err("WCPU-128 WHIR R1 query PoW failed".into());
    }
    let q1_idxs = tr.squeeze_indices_raw(geoms[1].q, geoms[1].tree_h);
    let gamma_1 = tr.squeeze_ef();

    if proof.t1_openings.len() != geoms[1].q {
        return Err("WCPU-128 Tree 1 opening count mismatch".into());
    }
    whir_claim = whir_claim.add(gamma_1.mul(proof.y_ood_1));
    let mut gp1 = gamma_1.square();
    for (j, &idx) in q1_idxs.iter().enumerate() {
        let op = &proof.t1_openings[j];
        if op.leaf.len() != geoms[1].leaf_elems {
            return Err("WCPU-128 Tree 1 leaf len mismatch".into());
        }
        let mut lf = Vec::with_capacity(op.leaf.len() * 3);
        for &e in &op.leaf {
            lf.extend_from_slice(&e.0);
        }
        let ld = hash_leaf_r9(&lf);
        if !merkle3_verify_to_cap(
            &proof.cap1,
            geoms[1].cap_d3,
            geoms[1].cap_len,
            geoms[1].d3,
            idx,
            ld,
            &op.sibs,
        ) {
            return Err(format!("WCPU-128 Tree 1 Merkle cap verify failed at query {}", j));
        }
        let fv = fold_leaf_ef(&op.leaf, idx, geoms[1].log_n, &alphas_1);
        whir_claim = whir_claim.add(gp1.mul(fv));
        gp1 = gp1.mul(gamma_1);
    }

    // Round 2 + `a_final` + `q2_pow`/`q2_idxs`/`gamma_2` + batched `fin_sc`
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    for s in 0..geoms[2].k {
        let send = &proof.r2_sc[s];
        tr.absorb_efs(send);
        if s == 0 && cfg.fold_pow[2] > 0 && !tr.check_pow(cfg.fold_pow[2], proof.r2_pow) {
            return Err("WCPU-128 WHIR R2 fold PoW failed".into());
        }
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_2.push(a);
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }
    tr.absorb_efs(&proof.a_final);

    if cfg.query_pow[2] > 0 && !tr.check_pow(cfg.query_pow[2], proof.q2_pow) {
        return Err("WCPU-128 WHIR R2 query PoW failed".into());
    }
    let q2_idxs = tr.squeeze_indices_raw(geoms[2].q, geoms[2].tree_h);
    let gamma_2 = tr.squeeze_ef();

    if proof.t2_openings.len() != geoms[2].q {
        return Err("WCPU-128 Tree 2 opening count mismatch".into());
    }
    let mut gp2 = gamma_2;
    for (j, &idx) in q2_idxs.iter().enumerate() {
        let op = &proof.t2_openings[j];
        if op.leaf.len() != geoms[2].leaf_elems {
            return Err("WCPU-128 Tree 2 leaf len mismatch".into());
        }
        let mut lf = Vec::with_capacity(op.leaf.len() * 3);
        for &e in &op.leaf {
            lf.extend_from_slice(&e.0);
        }
        let ld = hash_leaf_r9(&lf);
        if !merkle3_verify_to_cap(
            &proof.cap2,
            geoms[2].cap_d3,
            geoms[2].cap_len,
            geoms[2].d3,
            idx,
            ld,
            &op.sibs,
        ) {
            return Err(format!("WCPU-128 Tree 2 Merkle cap verify failed at query {}", j));
        }
        let fv = fold_leaf_ef(&op.leaf, idx, geoms[2].log_n, &alphas_2);
        whir_claim = whir_claim.add(gp2.mul(fv));
        gp2 = gp2.mul(gamma_2);
    }

    let mut alphas_fin = Vec::with_capacity(m_final);
    for s in 0..m_final {
        let send = &proof.fin_sc[s];
        tr.absorb_efs(send);
        let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
        let a = tr.squeeze_ef();
        alphas_fin.push(a);
        whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);
    }

    // 6. Terminal WHIR Check
    let mut z_full = Vec::with_capacity(m0);
    z_full.extend_from_slice(&alphas_0);
    z_full.extend_from_slice(&alphas_1);
    z_full.extend_from_slice(&alphas_2);
    z_full.extend_from_slice(&alphas_fin);

    let mut w_final = eval_w0_wcpu128(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);

    let z_suf_0 = &z_full[geoms[0].k..];
    w_final = w_final.add(gamma_0.mul(eval_eq(&pow_vec_ef(z_ood_0, geoms[0].m_next), z_suf_0)));
    let w_t0 = F::two_adic_generator(geoms[0].tree_h);
    let mut gp = gamma_0.square();
    for &idx in &q0_idxs {
        let u_j = w_t0.pow(idx as u64);
        w_final = w_final.add(gp.mul(eval_eq(&pow_vec_base(u_j, geoms[0].m_next), z_suf_0)));
        gp = gp.mul(gamma_0);
    }

    let z_suf_1 = &z_full[geoms[0].k + geoms[1].k..];
    w_final = w_final.add(gamma_1.mul(eval_eq(&pow_vec_ef(z_ood_1, geoms[1].m_next), z_suf_1)));
    let w_t1 = F::two_adic_generator(geoms[1].tree_h);
    let mut gp = gamma_1.square();
    for &idx in &q1_idxs {
        let u_j = w_t1.pow(idx as u64);
        w_final = w_final.add(gp.mul(eval_eq(&pow_vec_base(u_j, geoms[1].m_next), z_suf_1)));
        gp = gp.mul(gamma_1);
    }

    let w_t2 = F::two_adic_generator(geoms[2].tree_h);
    let mut gp = gamma_2;
    for &idx in &q2_idxs {
        let u_j = w_t2.pow(idx as u64);
        w_final = w_final.add(gp.mul(eval_eq(&pow_vec_base(u_j, m_final), &alphas_fin)));
        gp = gp.mul(gamma_2);
    }

    let f_final = eval_mono_mle(&proof.a_final, &alphas_fin);
    if w_final.mul(f_final) != whir_claim {
        return Err("WCPU-128 WHIR terminal check failed".into());
    }

    Ok(())
}
