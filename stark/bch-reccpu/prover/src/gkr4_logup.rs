#![allow(dead_code)]
//! Parametric 4-ary 1-Phase GKR-LogUp ([PH23], ePrint 2023/1284) with Full Libra ZK Sumcheck Masking
//! over Goldilocks³, driven by hardened `Gl16Transcript` (`DM-GL16`, `R_P = 26`).
//!
//! Supports arbitrary tree depth `layers >= 1` (`N_LEAVES = 2 × 4^layers = 2^{1 + 2*layers}`):
//!   - `L0a` (`RV32IM M16`): `layers = 6` -> `8,192 = 2 × 4^6` leaves (`36` deg-5 SC rounds, `49` `gkr_r` EFs, `186` Libra EFs).
//!   - `L0b` (`RV32IM M20`): `layers = 8` -> `131,072 = 2 × 4^8` leaves (`64` deg-5 SC rounds, `81` `gkr_r` EFs, `328` Libra EFs).
//!
//! Critic 1 Full B1-B3 ZK Fix:
//!   - Every layer `k = 1..=layers` sumcheck is Libra-masked by a random degree-5 univariate-sum polynomial
//!     `g_k(x_0..x_{2k-2}) = a_{k,0} + sum_{i=0}^{2k-2} sum_{d=1}^{5} a_{k,i,d} * x_i^d` committed inside
//!     `f0_evals` (B1 `X_0 = 1` half, verified via `rt0_in` WHIR opening!).
//!   - Prover sends `(h_mask_k, v_mask_k)` per layer; verifier checks:
//!       `claim_masked == eq(r_{k-1}, r_sc_k) * (p_out + lambda_k * q_out) + rho_k * v_mask_k`
//!     and binds ALL `(h_mask_k, v_mask_k)` linearly into the WHIR opening weight `w0(z)`.
//!   - Paired with dual-half `TAG_BLIND` (`leaf_idx = (g << LOG_ROWS) | row`, Group 3 `+1/d` vs Group 15 `-1/d`
//!     + independent `is_blind_scale` denominator blinding), every Layer-0 `(pl0, ql0, pr0, qr0)` and every
//!     sumcheck polynomial is completely randomized!

use crate::dm_gl16::Gl16Transcript;
use crate::field::{EF, F};

pub const GKR4_DEG: usize = 5;
pub const GKR4_DEG_MASKED_R0: usize = 9;

/// Number of `gkr_r` EF elements for `layers`:
/// - `root_is_4 = false` (odd log_leaves): `sum_{k=0..=layers} (2k + 1) = (layers + 1)^2`
/// - `root_is_4 = true` (even log_leaves): `sum_{k=0..=layers} (2k + 2) = (layers + 1) * (layers + 2)`
#[inline]
pub const fn gkr4_chal_efs_with_root(layers: usize, root_is_4: bool) -> usize {
    if root_is_4 {
        (layers + 1) * (layers + 2)
    } else {
        (layers + 1) * (layers + 1)
    }
}

/// Number of `gkr_r` EF elements for `layers` (`root_is_4 = false`).
#[inline]
pub const fn gkr4_chal_efs(layers: usize) -> usize {
    gkr4_chal_efs_with_root(layers, false)
}

/// Number of total sumcheck rounds for `layers`:
/// - `root_is_4 = false`: `sum_{k=1..=layers} (2k - 1) = layers^2`
/// - `root_is_4 = true`: `sum_{k=1..=layers} (2k) = layers * (layers + 1)`
#[inline]
pub const fn gkr4_total_rounds_with_root(layers: usize, root_is_4: bool) -> usize {
    if root_is_4 {
        layers * (layers + 1)
    } else {
        layers * layers
    }
}

/// Number of total sumcheck rounds for `layers` (`root_is_4 = false`).
#[inline]
pub const fn gkr4_total_rounds(layers: usize) -> usize {
    gkr4_total_rounds_with_root(layers, false)
}

/// Number of sumcheck variables in layer `k` (`k >= 1`).
#[inline]
pub const fn gkr4_layer_n_vars(k: usize, root_is_4: bool) -> usize {
    if root_is_4 { 2 * k } else { 2 * k - 1 }
}

/// Number of Libra mask EF coefficients for layer `k` (`k >= 1`), optionally with deg-9 Round 0 (`mask_r0`).
#[inline]
pub const fn gkr4_libra_layer_efs_full(k: usize, root_is_4: bool, mask_r0: bool) -> usize {
    let nv = gkr4_layer_n_vars(k, root_is_4);
    if mask_r0 {
        1 + GKR4_DEG_MASKED_R0 + (nv - 1) * GKR4_DEG
    } else {
        1 + nv * GKR4_DEG
    }
}

/// Number of Libra mask EF coefficients for layer `k` (`k >= 1`).
#[inline]
pub const fn gkr4_libra_layer_efs_with_root(k: usize, root_is_4: bool) -> usize {
    gkr4_libra_layer_efs_full(k, root_is_4, false)
}

/// Number of Libra mask EF coefficients for layer `k` (`k >= 1`, `root_is_4 = false`).
#[inline]
pub const fn gkr4_libra_layer_efs(k: usize) -> usize {
    gkr4_libra_layer_efs_with_root(k, false)
}

/// Total Libra mask EF coefficients across all `layers`.
#[inline]
pub const fn gkr4_libra_total_efs_with_root(layers: usize, root_is_4: bool) -> usize {
    layers + GKR4_DEG * gkr4_total_rounds_with_root(layers, root_is_4)
}

/// Total Libra mask EF coefficients across all `layers` (`root_is_4 = false`).
#[inline]
pub const fn gkr4_libra_total_efs(layers: usize) -> usize {
    gkr4_libra_total_efs_with_root(layers, false)
}

/// Exact serialized byte length of `Gkr4Proof` for `layers`, `use_libra`, `root_is_4`, and `mask_children`.
#[inline]
pub const fn gkr4_proof_bytes_full(
    layers: usize,
    use_libra: bool,
    root_is_4: bool,
    mask_children: bool,
) -> usize {
    let root_efs = if root_is_4 { 9 } else { 5 };
    let sc_bytes = gkr4_total_rounds_with_root(layers, root_is_4) * 5 * 24;
    let r0_deg9_bytes = if mask_children && layers > 1 {
        (layers - 1) * 4 * 24
    } else {
        0
    };
    let child_bytes = layers * 8 * 24;
    let libra_bytes = if use_libra { layers * 2 * 24 } else { 0 };
    root_efs * 24 + sc_bytes + r0_deg9_bytes + child_bytes + libra_bytes
}

/// Exact serialized byte length of `Gkr4Proof` for `layers`, `use_libra`, and `root_is_4`.
#[inline]
pub const fn gkr4_proof_bytes_with_root(layers: usize, use_libra: bool, root_is_4: bool) -> usize {
    gkr4_proof_bytes_full(layers, use_libra, root_is_4, false)
}

/// Exact serialized byte length of `Gkr4Proof` for `layers` (`root_is_4 = false`).
#[inline]
pub const fn gkr4_proof_bytes(layers: usize, use_libra: bool) -> usize {
    gkr4_proof_bytes_with_root(layers, use_libra, false)
}

pub fn build_eq_table(r: &[EF]) -> Vec<EF> {
    let m = r.len();
    let mut out = vec![EF::ZERO; 1 << m];
    out[0] = EF::ONE;
    for b in 0..m {
        let rb = r[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = out[i];
            out[i] = v.mul(om);
            out[i + half] = v.mul(rb);
        }
    }
    out
}

pub fn eval_eq(a: &[EF], b: &[EF]) -> EF {
    assert_eq!(a.len(), b.len());
    let mut acc = EF::ONE;
    for i in 0..a.len() {
        let term = a[i].mul(b[i]).add(EF::ONE.sub(a[i]).mul(EF::ONE.sub(b[i])));
        acc = acc.mul(term);
    }
    acc
}

/// Precompute all `layers` `eq_gkr[k-1] = eval_eq(r_{k-1}, r_sc_k)` directly from `gkr_r`.
pub fn eval_eq_gkr_from_r_with_root(gkr_r: &[EF], layers: usize, root_is_4: bool) -> Vec<EF> {
    assert_eq!(gkr_r.len(), gkr4_chal_efs_with_root(layers, root_is_4));
    let mut out = Vec::with_capacity(layers);
    let r_off = |k: usize| if root_is_4 { k * (k + 1) } else { k * k };
    for k in 1..=layers {
        let r_prev = &gkr_r[r_off(k - 1)..r_off(k)];
        let r_sc = &gkr_r[r_off(k) + 2..r_off(k + 1)];
        out.push(eval_eq(r_prev, r_sc));
    }
    out
}

/// Precompute all `layers` `eq_gkr[k-1] = eval_eq(r_{k-1}, r_sc_k)` directly from `gkr_r` (`root_is_4 = false`).
pub fn eval_eq_gkr_from_r(gkr_r: &[EF], layers: usize) -> Vec<EF> {
    eval_eq_gkr_from_r_with_root(gkr_r, layers, false)
}

/// Evaluate a Libra masking polynomial with Round-0 degree `deg0` (`5` or `9`) and Rounds `1..` degree `5`.
pub fn eval_libra_gkr(a: &[EF], r: &[EF], deg0: usize) -> EF {
    assert_eq!(a.len(), 1 + deg0 + (r.len() - 1) * GKR4_DEG);
    let mut acc = a[0];
    let mut k = 1usize;
    for (idx, &ri) in r.iter().enumerate() {
        let deg = if idx == 0 { deg0 } else { GKR4_DEG };
        let mut pw = ri;
        for _d in 1..=deg {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(ri);
            k += 1;
        }
    }
    acc
}

/// Evaluate a Libra deg-5 masking polynomial `g(x) = a[0] + sum_i sum_{d=1}^5 a[1 + 5*i + d - 1] * x[i]^d`.
pub fn eval_libra_deg5(a: &[EF], r: &[EF]) -> EF {
    eval_libra_gkr(a, r, GKR4_DEG)
}

/// Hypercube sum `H = sum_{x in {0,1}^n} g(x) = 2^n * a[0] + 2^{n-1} * sum_{k>=1} a[k]`.
pub fn sum_libra_gkr(a: &[EF], n_vars: usize) -> EF {
    let n_scale = F(1u64 << n_vars);
    let h_scale = F(1u64 << (n_vars - 1));
    let mut h = a[0].scale(n_scale);
    for &c in &a[1..] {
        h = h.add(c.scale(h_scale));
    }
    h
}

/// Hypercube sum `H = sum_{x in {0,1}^n} g(x) = 2^n * a[0] + 2^{n-1} * sum_{k>=1} a[k]`.
pub fn sum_libra_deg5(a: &[EF], n_vars: usize) -> EF {
    assert_eq!(a.len(), 1 + n_vars * GKR4_DEG);
    sum_libra_gkr(a, n_vars)
}

/// Interpolate degree-9 polynomial from evaluations `y[t] = p(t)` for `t = 0..10`.
fn interp_deg9_gkr(y: &[EF; 10]) -> [EF; 10] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 10];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 10];
    for k in 1..10 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..10 {
        for i in (k..10).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 10];
    let mut basis = [F::ZERO; 10];
    basis[0] = F::ONE;
    for k in 0..10 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 9 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 10];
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
fn eval_deg9_gkr(c: &[EF; 10], x: EF) -> EF {
    let mut acc = c[9];
    for i in (0..9).rev() {
        acc = acc.mul(x).add(c[i]);
    }
    acc
}

/// Interpolate degree-5 polynomial from evaluations `y[t] = p(t)` for `t = 0..6`.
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

#[inline]
fn combine4_frac(p: [EF; 4], q: [EF; 4]) -> (EF, EF) {
    let p01 = p[0].mul(q[1]).add(p[1].mul(q[0]));
    let q01 = q[0].mul(q[1]);
    let p23 = p[2].mul(q[3]).add(p[3].mul(q[2]));
    let q23 = q[2].mul(q[3]);
    let p_out = p01.mul(q23).add(p23.mul(q01));
    let q_out = q01.mul(q23);
    (p_out, q_out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gkr4LayerProof {
    /// Libra mask hypercube sum `H_k` (or `h_pad_k = H(g_k) - M_lin_{k-1}` when `mask_children = true`).
    pub h_mask: Option<EF>,
    /// `n_vars` sumcheck rounds, each `[c0, c2, c3, c4, c5]`.
    pub sc_polys: Vec<[EF; 5]>,
    /// High degree-9 Round-0 coefficients `[c6, c7, c8, c9]` when `mask_children = true` on internal layers (`k < layers`).
    pub sc_r0_deg9_hi: Option<[EF; 4]>,
    /// 4 child pairs `[p0, q0, p1, q1, p2, q2, p3, q3]` (blinded by `r_0*(1-r_0)*m_k` when `mask_children = true` on `k < layers`).
    pub children: [EF; 8],
    /// Libra mask evaluation `v_k = g_k(r_sc_k)` (present when `use_libra = true`).
    pub v_mask: Option<EF>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gkr4Proof {
    pub pl0: EF,
    pub ql0: EF,
    pub pr0: EF,
    pub qr0: EF,
    /// Optional extra root pair `[p2, q2, p3, q3]` when `root_is_4 = true` (even `LOG_LEAVES`).
    pub root4: Option<[EF; 4]>,
    pub inv_den0: EF,
    pub layers: Vec<Gkr4LayerProof>,
}

impl Gkr4Proof {
    pub fn to_bytes(&self, layers: usize, use_libra: bool) -> Vec<u8> {
        self.to_bytes_with_root(layers, use_libra, false)
    }

    pub fn to_bytes_with_root(&self, layers: usize, use_libra: bool, root_is_4: bool) -> Vec<u8> {
        self.to_bytes_full(layers, use_libra, root_is_4, false)
    }

    pub fn to_bytes_full(
        &self,
        layers: usize,
        use_libra: bool,
        root_is_4: bool,
        mask_children: bool,
    ) -> Vec<u8> {
        assert_eq!(self.layers.len(), layers);
        let expected_len = gkr4_proof_bytes_full(layers, use_libra, root_is_4, mask_children);
        let mut out = Vec::with_capacity(expected_len);
        for v in [self.pl0, self.ql0, self.pr0, self.qr0] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        if root_is_4 {
            let r4 = self.root4.expect("missing root4 in 4-ary root GKR4 proof");
            for v in r4 {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.extend_from_slice(&self.inv_den0.to_le_bytes());
        for (idx, layer) in self.layers.iter().enumerate() {
            let k = idx + 1;
            assert_eq!(layer.sc_polys.len(), gkr4_layer_n_vars(k, root_is_4));
            if use_libra {
                let h = layer.h_mask.expect("missing h_mask in Libra GKR4 proof");
                out.extend_from_slice(&h.to_le_bytes());
            }
            for poly in &layer.sc_polys {
                for &v in poly {
                    out.extend_from_slice(&v.to_le_bytes());
                }
            }
            if mask_children && k < layers {
                let hi = layer
                    .sc_r0_deg9_hi
                    .expect("missing sc_r0_deg9_hi in mask_children GKR4 proof");
                for v in hi {
                    out.extend_from_slice(&v.to_le_bytes());
                }
            }
            for &v in &layer.children {
                out.extend_from_slice(&v.to_le_bytes());
            }
            if use_libra {
                let v = layer.v_mask.expect("missing v_mask in Libra GKR4 proof");
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        debug_assert_eq!(out.len(), expected_len);
        out
    }

    pub fn from_bytes(bytes: &[u8], layers: usize, use_libra: bool) -> Result<Self, String> {
        Self::from_bytes_full(bytes, layers, use_libra, false, false)
    }

    pub fn from_bytes_with_root(
        bytes: &[u8],
        layers: usize,
        use_libra: bool,
        root_is_4: bool,
    ) -> Result<Self, String> {
        Self::from_bytes_full(bytes, layers, use_libra, root_is_4, false)
    }

    pub fn from_bytes_full(
        bytes: &[u8],
        layers: usize,
        use_libra: bool,
        root_is_4: bool,
        mask_children: bool,
    ) -> Result<Self, String> {
        let expected_len = gkr4_proof_bytes_full(layers, use_libra, root_is_4, mask_children);
        if bytes.len() != expected_len {
            return Err(format!("GKR4 proof len {} != {}", bytes.len(), expected_len));
        }
        let mut pos = 0usize;
        let read_ef = |pos: &mut usize| -> Result<EF, String> {
            let ef = EF::from_le_bytes_checked(&bytes[*pos..*pos + 24])
                .ok_or_else(|| "non-canonical EF in GKR4".to_string())?;
            *pos += 24;
            Ok(ef)
        };
        let pl0 = read_ef(&mut pos)?;
        let ql0 = read_ef(&mut pos)?;
        let pr0 = read_ef(&mut pos)?;
        let qr0 = read_ef(&mut pos)?;
        let root4 = if root_is_4 {
            Some([read_ef(&mut pos)?, read_ef(&mut pos)?, read_ef(&mut pos)?, read_ef(&mut pos)?])
        } else {
            None
        };
        let inv_den0 = read_ef(&mut pos)?;
        let mut layer_vec = Vec::with_capacity(layers);
        for k in 1..=layers {
            let h_mask = if use_libra { Some(read_ef(&mut pos)?) } else { None };
            let n_rounds = gkr4_layer_n_vars(k, root_is_4);
            let mut sc_polys = Vec::with_capacity(n_rounds);
            for _ in 0..n_rounds {
                sc_polys.push([
                    read_ef(&mut pos)?,
                    read_ef(&mut pos)?,
                    read_ef(&mut pos)?,
                    read_ef(&mut pos)?,
                    read_ef(&mut pos)?,
                ]);
            }
            let sc_r0_deg9_hi = if mask_children && k < layers {
                Some([read_ef(&mut pos)?, read_ef(&mut pos)?, read_ef(&mut pos)?, read_ef(&mut pos)?])
            } else {
                None
            };
            let mut children = [EF::ZERO; 8];
            for c in &mut children {
                *c = read_ef(&mut pos)?;
            }
            let v_mask = if use_libra { Some(read_ef(&mut pos)?) } else { None };
            layer_vec.push(Gkr4LayerProof {
                h_mask,
                sc_polys,
                sc_r0_deg9_hi,
                children,
                v_mask,
            });
        }
        debug_assert_eq!(pos, expected_len);
        Ok(Self { pl0, ql0, pr0, qr0, root4, inv_den0, layers: layer_vec })
    }
}

#[derive(Clone, Debug)]
pub struct Gkr4ScStepTrace {
    pub claim_in: EF,
    pub full_coeffs: [EF; 6],
    pub challenge: EF,
    pub claim_out: EF,
}

#[derive(Clone, Debug)]
pub struct Gkr4LayerTrace {
    pub layer_k: usize,
    pub lambda_k: EF,
    pub rho_k: Option<EF>,
    pub h_mask: Option<EF>,
    pub v_mask: Option<EF>,
    pub claim_in: EF,
    pub sc_steps: Vec<Gkr4ScStepTrace>,
    pub r_sc: Vec<EF>,
    pub children: [EF; 8],
    pub p_out: EF,
    pub q_out: EF,
    pub eq_val: EF,
    pub s0: EF,
    pub s1: EF,
    pub p_next: EF,
    pub q_next: EF,
}

#[derive(Clone, Debug)]
pub struct Gkr4ClaimOut {
    pub layers: usize,
    pub gkr_r: Vec<EF>,
    pub lambdas: Vec<EF>,
    pub eq_gkr: Vec<EF>,
    pub r_leaf: Vec<EF>,
    pub p_leaf: EF,
    pub q_leaf: EF,
    pub h_masks: Vec<EF>,
    pub v_masks: Vec<EF>,
    pub rhos: Vec<EF>,
    pub r_scs: Vec<Vec<EF>>,
    pub layer_traces: Vec<Gkr4LayerTrace>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Gkr4Defect {
    None,
    ZeroDenomLayer0,
    GrandSumNonZero,
    SumcheckRound,
    ChildBoundary,
    BadInvDen0,
    LibraMaskEval,
}

/// Prove 4-ary 1-Phase GKR-LogUp on `2 × 4^layers` leaves (`root_is_4 = false`),
/// with optional per-layer Libra deg-5 masking polynomials `libra_masks` (`len == layers`).
pub fn prove_gkr4_logup(
    p_leaves: &[EF],
    q_leaves: &[EF],
    layers: usize,
    libra_masks: Option<&[Vec<EF>]>,
    tr: &mut Gl16Transcript,
    defect: Gkr4Defect,
) -> (Gkr4Proof, Gkr4ClaimOut) {
    prove_gkr4_logup_with_root(p_leaves, q_leaves, layers, false, libra_masks, tr, defect)
}

/// Prove 4-ary 1-Phase GKR-LogUp supporting BOTH odd (`root_is_4 = false`) and even (`root_is_4 = true`)
/// `LOG_LEAVES`, without Libra §4.3 child masking.
pub fn prove_gkr4_logup_with_root(
    p_leaves: &[EF],
    q_leaves: &[EF],
    layers: usize,
    root_is_4: bool,
    libra_masks: Option<&[Vec<EF>]>,
    tr: &mut Gl16Transcript,
    defect: Gkr4Defect,
) -> (Gkr4Proof, Gkr4ClaimOut) {
    prove_gkr4_logup_full(p_leaves, q_leaves, layers, root_is_4, libra_masks, None, tr, defect)
}

/// Full 4-ary 1-Phase GKR-LogUp prover supporting optional Libra §4.3 Masked-Children ZK-GKR
/// (`child_masks: Some(&[[EF; 8]; layers - 1])` on all internal layers `k = 1..=layers-1`).
pub fn prove_gkr4_logup_full(
    p_leaves: &[EF],
    q_leaves: &[EF],
    layers: usize,
    root_is_4: bool,
    libra_masks: Option<&[Vec<EF>]>,
    child_masks: Option<&[[EF; 8]]>,
    tr: &mut Gl16Transcript,
    defect: Gkr4Defect,
) -> (Gkr4Proof, Gkr4ClaimOut) {
    let mask_children = child_masks.is_some();
    if mask_children {
        assert!(libra_masks.is_some(), "mask_children requires Libra masking");
        assert_eq!(child_masks.unwrap().len(), layers - 1);
    }
    let root_arity = if root_is_4 { 4usize } else { 2usize };
    let n_leaves = root_arity << (2 * layers);
    assert_eq!(p_leaves.len(), n_leaves);
    assert_eq!(q_leaves.len(), n_leaves);
    if let Some(masks) = libra_masks {
        assert_eq!(masks.len(), layers);
        for k in 1..=layers {
            let mask_r0 = mask_children && k < layers;
            assert_eq!(masks[k - 1].len(), gkr4_libra_layer_efs_full(k, root_is_4, mask_r0));
        }
    }

    // Build layers bottom-up: layers_p[layers] has len n_leaves; layers_p[k] has len root_arity * 4^k.
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); layers + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); layers + 1];
    layers_p[layers] = p_leaves.to_vec();
    layers_q[layers] = q_leaves.to_vec();

    let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);

    for k in (0..layers).rev() {
        let len = root_arity << (2 * k);
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];
        let mut lp = vec![EF::ZERO; len];
        let mut lq = vec![EF::ZERO; len];
        if len >= 1024 {
            let chunk = (len + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                for (t_idx, (p_chunk, q_chunk)) in
                    lp.chunks_mut(chunk).zip(lq.chunks_mut(chunk)).enumerate()
                {
                    let start = t_idx * chunk;
                    s.spawn(move || {
                        for i in 0..p_chunk.len() {
                            let b = 4 * (start + i);
                            let (po, qo) = combine4_frac(
                                [cp[b], cp[b + 1], cp[b + 2], cp[b + 3]],
                                [cq[b], cq[b + 1], cq[b + 2], cq[b + 3]],
                            );
                            p_chunk[i] = po;
                            q_chunk[i] = qo;
                        }
                    });
                }
            });
        } else {
            for i in 0..len {
                let b = 4 * i;
                let (po, qo) = combine4_frac(
                    [cp[b], cp[b + 1], cp[b + 2], cp[b + 3]],
                    [cq[b], cq[b + 1], cq[b + 2], cq[b + 3]],
                );
                lp[i] = po;
                lq[i] = qo;
            }
        }
        layers_p[k] = lp;
        layers_q[k] = lq;
    }

    // Layer 0 (2-ary or 4-ary root)
    let mut pl0 = layers_p[0][0];
    let mut ql0 = layers_q[0][0];
    let pr0 = layers_p[0][1];
    let qr0 = layers_q[0][1];
    let root4 = if root_is_4 {
        Some([layers_p[0][2], layers_q[0][2], layers_p[0][3], layers_q[0][3]])
    } else {
        None
    };
    let mut inv_den0 = {
        let den0 = if let Some(r4) = root4 {
            ql0.mul(qr0).mul(r4[1]).mul(r4[3])
        } else {
            ql0.mul(qr0)
        };
        if den0 == EF::ZERO { EF::ZERO } else { den0.inv() }
    };
    match defect {
        Gkr4Defect::ZeroDenomLayer0 => {
            ql0 = EF::ZERO;
            inv_den0 = EF::ONE;
        }
        Gkr4Defect::GrandSumNonZero => {
            pl0 = pl0.add(EF::ONE);
        }
        Gkr4Defect::BadInvDen0 => {
            inv_den0 = inv_den0.add(EF::ONE);
        }
        _ => {}
    }

    let r_off = |k: usize| if root_is_4 { k * (k + 1) } else { k * k };
    let mut gkr_r = vec![EF::ZERO; gkr4_chal_efs_with_root(layers, root_is_4)];
    let (mut r_cur, mut p_cur, mut q_cur, mut lambda) = if let Some(r4) = root4 {
        tr.absorb_efs(&[pl0, ql0, pr0, qr0, r4[0], r4[1], r4[2], r4[3]]);
        let s0_0 = tr.squeeze_ef();
        let s1_0 = tr.squeeze_ef();
        let lam = tr.squeeze_ef();
        gkr_r[0] = s0_0;
        gkr_r[1] = s1_0;
        let om0 = EF::ONE.sub(s0_0);
        let om1 = EF::ONE.sub(s1_0);
        let w = [om0.mul(om1), s0_0.mul(om1), om0.mul(s1_0), s0_0.mul(s1_0)];
        let pc = w[0].mul(pl0).add(w[1].mul(pr0)).add(w[2].mul(r4[0])).add(w[3].mul(r4[2]));
        let qc = w[0].mul(ql0).add(w[1].mul(qr0)).add(w[2].mul(r4[1])).add(w[3].mul(r4[3]));
        (vec![s0_0, s1_0], pc, qc, lam)
    } else {
        tr.absorb_efs(&[pl0, ql0, pr0, qr0]);
        let s0_0 = tr.squeeze_ef();
        let lam = tr.squeeze_ef();
        gkr_r[0] = s0_0;
        let pc = EF::ONE.sub(s0_0).mul(pl0).add(s0_0.mul(pr0));
        let qc = EF::ONE.sub(s0_0).mul(ql0).add(s0_0.mul(qr0));
        (vec![s0_0], pc, qc, lam)
    };
    let mut claim = p_cur.add(lambda.mul(q_cur));

    let mut lambdas = Vec::with_capacity(layers);
    let mut eq_gkr = Vec::with_capacity(layers);
    let mut h_masks = Vec::with_capacity(layers);
    let mut v_masks = Vec::with_capacity(layers);
    let mut rhos = Vec::with_capacity(layers);
    let mut r_scs = Vec::with_capacity(layers);

    let mut layer_proofs = Vec::with_capacity(layers);
    let mut layer_traces = Vec::with_capacity(layers);
    // For Libra §4.3 masked children: track (delta_prev = r0*(1-r0), w_prev = [w00,w10,w01,w11], m_prev = m_{k-1})
    let mut prev_child_mask_info: Option<(EF, [EF; 4], [EF; 8])> = None;

    for k in 1..=layers {
        let n_vars = gkr4_layer_n_vars(k, root_is_4);
        let n_nodes = 1usize << n_vars;
        let mask_this_layer = mask_children && k < layers;
        let deg0 = if mask_this_layer { GKR4_DEG_MASKED_R0 } else { GKR4_DEG };
        let cur_m_opt = if mask_this_layer { Some(child_masks.unwrap()[k - 1]) } else { None };
        lambdas.push(lambda);

        // Optional Libra mask for this layer's sumcheck:
        // - When `mask_children = true` (Libra §4.3): `g_k` is pre-committed in `rt0_in`, so NO `rho_k` is needed!
        //   Prover sends `h_pad_k = H(g_k) - M_lin_{k-1}` where `M_lin_{k-1} = delta_{k-1} * combine_s(s_{k-1}, lam_k, m_{k-1})`.
        //   Then `claim + h_pad_k = (true_sum_k + M_lin_{k-1}) + (H(g_k) - M_lin_{k-1}) = true_sum_k + H(g_k)`.
        // - When `mask_children = false` (legacy Stage 3): absorb `H(g_k)`, squeeze `rho_k`, `claim += rho_k * H(g_k)`.
        let mask_poly = libra_masks.map(|m| m[k - 1].as_slice());
        let (h_mask_opt, rho_opt) = if let Some(a) = mask_poly {
            if mask_children {
                let mut h = sum_libra_gkr(a, n_vars);
                if let Some((delta_prev, w_prev, m_prev)) = prev_child_mask_info {
                    let mut mp = EF::ZERO;
                    let mut mq = EF::ZERO;
                    for j in 0..4 {
                        mp = mp.add(w_prev[j].mul(m_prev[2 * j]));
                        mq = mq.add(w_prev[j].mul(m_prev[2 * j + 1]));
                    }
                    let m_lin = delta_prev.mul(mp.add(lambda.mul(mq)));
                    h = h.sub(m_lin);
                }
                tr.absorb_ef(h);
                claim = claim.add(h);
                h_masks.push(h);
                rhos.push(EF::ONE);
                (Some(h), Some(EF::ONE))
            } else {
                let h = sum_libra_deg5(a, n_vars);
                tr.absorb_ef(h);
                let rho = tr.squeeze_ef();
                claim = claim.add(rho.mul(h));
                h_masks.push(h);
                rhos.push(rho);
                (Some(h), Some(rho))
            }
        } else {
            (None, None)
        };
        let layer_claim_in = claim;

        let cp = &layers_p[k];
        let cq = &layers_q[k];
        debug_assert_eq!(cp.len(), 4 * n_nodes);

        let mut eq_cur = build_eq_table(&r_cur);
        let mut p_ch: [Vec<EF>; 4] = std::array::from_fn(|_| Vec::with_capacity(n_nodes));
        let mut q_ch: [Vec<EF>; 4] = std::array::from_fn(|_| Vec::with_capacity(n_nodes));
        for i in 0..n_nodes {
            for j in 0..4 {
                p_ch[j].push(cp[4 * i + j]);
                q_ch[j].push(cq[4 * i + j]);
            }
        }

        let mut libra_prefix = mask_poly.map_or(EF::ZERO, |a| a[0]);
        let mut libra_rem_sums = vec![EF::ZERO; n_vars];
        if let Some(a) = mask_poly {
            let mut off = 1usize;
            for i in 0..n_vars {
                let deg_i = if i == 0 { deg0 } else { GKR4_DEG };
                let mut s = EF::ZERO;
                for d in 0..deg_i {
                    s = s.add(a[off + d]);
                }
                libra_rem_sums[i] = s;
                off += deg_i;
            }
        }

        let mut sc_polys = Vec::with_capacity(n_vars);
        let mut sc_r0_deg9_hi: Option<[EF; 4]> = None;
        let mut sc_steps = Vec::with_capacity(n_vars);
        let mut r_sc = Vec::with_capacity(n_vars);

        for round in 0..n_vars {
            let half = 1usize << (n_vars - 1 - round);
            let rem_bits = n_vars - 1 - round;
            let is_masked_r0 = mask_this_layer && round == 0;
            let n_pts = if is_masked_r0 { 10 } else { 6 };
            let libra_round_off = if round == 0 { 1 } else { 1 + deg0 + (round - 1) * GKR4_DEG };
            let libra_round_deg = if round == 0 { deg0 } else { GKR4_DEG };

            let eval_range = |b_start: usize, b_end: usize| -> [EF; 10] {
                let mut ys = [EF::ZERO; 10];
                for b in b_start..b_end {
                    let i0 = 2 * b;
                    let i1 = i0 + 1;

                    let e0 = eq_cur[i0];
                    let de = eq_cur[i1].sub(e0);
                    let mut cur_e = e0;

                    let mut cur_p = [p_ch[0][i0], p_ch[1][i0], p_ch[2][i0], p_ch[3][i0]];
                    let mut cur_q = [q_ch[0][i0], q_ch[1][i0], q_ch[2][i0], q_ch[3][i0]];
                    let dp = [
                        p_ch[0][i1].sub(cur_p[0]),
                        p_ch[1][i1].sub(cur_p[1]),
                        p_ch[2][i1].sub(cur_p[2]),
                        p_ch[3][i1].sub(cur_p[3]),
                    ];
                    let dq = [
                        q_ch[0][i1].sub(cur_q[0]),
                        q_ch[1][i1].sub(cur_q[1]),
                        q_ch[2][i1].sub(cur_q[2]),
                        q_ch[3][i1].sub(cur_q[3]),
                    ];

                    for t in 0..n_pts {
                        let (eval_p, eval_q) = if let Some(mk) = cur_m_opt {
                            if is_masked_r0 && t >= 2 {
                                // V'_c(t, x_{1..}) = V_c(t, x_{1..}) + t*(1 - t)*m_k[c]
                                let tf = F(t as u64);
                                let t_om_t = tf.mul(F::ONE.sub(tf));
                                let ep: [EF; 4] = std::array::from_fn(|j| cur_p[j].add(mk[2 * j].scale(t_om_t)));
                                let eq: [EF; 4] = std::array::from_fn(|j| cur_q[j].add(mk[2 * j + 1].scale(t_om_t)));
                                (ep, eq)
                            } else {
                                (cur_p, cur_q)
                            }
                        } else {
                            (cur_p, cur_q)
                        };
                        let (po, qo) = combine4_frac(eval_p, eval_q);
                        ys[t] = ys[t].add(cur_e.mul(po.add(lambda.mul(qo))));
                        if t + 1 < n_pts {
                            cur_e = cur_e.add(de);
                            for j in 0..4 {
                                cur_p[j] = cur_p[j].add(dp[j]);
                                cur_q[j] = cur_q[j].add(dq[j]);
                            }
                        }
                    }
                }
                ys
            };

            let mut ys = if half >= 512 {
                let chunk = (half + n_threads - 1) / n_threads;
                let parts: Vec<[EF; 10]> = std::thread::scope(|s| {
                    let mut hs = Vec::new();
                    for t in 0..n_threads {
                        let st = t * chunk;
                        let en = (st + chunk).min(half);
                        if st >= en {
                            continue;
                        }
                        let er = &eval_range;
                        hs.push(s.spawn(move || er(st, en)));
                    }
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let mut acc = [EF::ZERO; 10];
                for p in parts {
                    for t in 0..n_pts {
                        acc[t] = acc[t].add(p[t]);
                    }
                }
                acc
            } else {
                eval_range(0, half)
            };

            // Add Libra masking contribution if enabled
            if let (Some(a), Some(rho)) = (mask_poly, rho_opt) {
                let mut suffix_libra = EF::ZERO;
                if rem_bits > 0 {
                    let suf_scale = F(1u64 << (rem_bits - 1));
                    for j in (round + 1)..n_vars {
                        suffix_libra = suffix_libra.add(libra_rem_sums[j].scale(suf_scale));
                    }
                }
                let mult_rem = F(1u64 << rem_bits);
                for t in 0..n_pts {
                    let tf = EF::from_base(F(t as u64));
                    let mut g_cur = libra_prefix;
                    let mut pw = tf;
                    for d in 0..libra_round_deg {
                        g_cur = g_cur.add(a[libra_round_off + d].mul(pw));
                        pw = pw.mul(tf);
                    }
                    let libra_tot = g_cur.scale(mult_rem).add(suffix_libra);
                    ys[t] = ys[t].add(rho.mul(libra_tot));
                }
            }

            let ri = if is_masked_r0 {
                let mut coeffs = interp_deg9_gkr(&ys);
                if defect == Gkr4Defect::SumcheckRound && k == 3 && round == 0 {
                    coeffs[0] = coeffs[0].add(EF::ONE);
                }
                let send_lo = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
                let send_hi = [coeffs[6], coeffs[7], coeffs[8], coeffs[9]];
                sc_polys.push(send_lo);
                sc_r0_deg9_hi = Some(send_hi);
                let send9 = [
                    send_lo[0], send_lo[1], send_lo[2], send_lo[3], send_lo[4],
                    send_hi[0], send_hi[1], send_hi[2], send_hi[3],
                ];
                tr.absorb_efs(&send9);
                let claim_in = claim;
                let mut c1 = claim.sub(send9[0].add(send9[0]));
                for j in 1..9 {
                    c1 = c1.sub(send9[j]);
                }
                let full_c10 = [
                    send9[0], c1, send9[1], send9[2], send9[3], send9[4],
                    send9[5], send9[6], send9[7], send9[8],
                ];
                let ri = tr.squeeze_ef();
                r_sc.push(ri);
                claim = eval_deg9_gkr(&full_c10, ri);
                sc_steps.push(Gkr4ScStepTrace {
                    claim_in,
                    full_coeffs: [full_c10[0], full_c10[1], full_c10[2], full_c10[3], full_c10[4], full_c10[5]],
                    challenge: ri,
                    claim_out: claim,
                });
                ri
            } else {
                let ys6: [EF; 6] = [ys[0], ys[1], ys[2], ys[3], ys[4], ys[5]];
                let mut coeffs = interp_deg5(&ys6);
                if defect == Gkr4Defect::SumcheckRound && k == 3 && round == 0 {
                    coeffs[0] = coeffs[0].add(EF::ONE);
                }
                let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
                sc_polys.push(send);
                tr.absorb_efs(&send);

                let claim_in = claim;
                let c1 = claim
                    .sub(send[0].add(send[0]))
                    .sub(send[1])
                    .sub(send[2])
                    .sub(send[3])
                    .sub(send[4]);
                let full_c = [send[0], c1, send[1], send[2], send[3], send[4]];
                let ri = tr.squeeze_ef();
                r_sc.push(ri);
                claim = eval_deg5(&full_c, ri);
                sc_steps.push(Gkr4ScStepTrace {
                    claim_in,
                    full_coeffs: full_c,
                    challenge: ri,
                    claim_out: claim,
                });
                ri
            };

            if let Some(a) = mask_poly {
                let mut pw = ri;
                for d in 0..libra_round_deg {
                    libra_prefix = libra_prefix.add(a[libra_round_off + d].mul(pw));
                    pw = pw.mul(ri);
                }
            }

            // Fold tables along ri (adding constant `r0*(1 - r0)*m_k` after Round 0 when `mask_this_layer`!)
            let delta_m = if is_masked_r0 {
                let d0 = ri.mul(EF::ONE.sub(ri));
                cur_m_opt.map(|mk| std::array::from_fn::<EF, 8, _>(|c| d0.mul(mk[c])))
            } else {
                None
            };
            let mut ne = Vec::with_capacity(half);
            let mut np: [Vec<EF>; 4] = std::array::from_fn(|_| Vec::with_capacity(half));
            let mut nq: [Vec<EF>; 4] = std::array::from_fn(|_| Vec::with_capacity(half));
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                ne.push(eq_cur[i0].add(ri.mul(eq_cur[i1].sub(eq_cur[i0]))));
                for j in 0..4 {
                    let mut pv = p_ch[j][i0].add(ri.mul(p_ch[j][i1].sub(p_ch[j][i0])));
                    let mut qv = q_ch[j][i0].add(ri.mul(q_ch[j][i1].sub(q_ch[j][i0])));
                    if let Some(ref dm) = delta_m {
                        pv = pv.add(dm[2 * j]);
                        qv = qv.add(dm[2 * j + 1]);
                    }
                    np[j].push(pv);
                    nq[j].push(qv);
                }
            }
            eq_cur = ne;
            p_ch = np;
            q_ch = nq;
        }

        let mut children = [
            p_ch[0][0], q_ch[0][0],
            p_ch[1][0], q_ch[1][0],
            p_ch[2][0], q_ch[2][0],
            p_ch[3][0], q_ch[3][0],
        ];
        if defect == Gkr4Defect::ChildBoundary && k == 2 {
            children[0] = children[0].add(EF::ONE);
        }
        let v_mask_opt = mask_poly.map(|a| {
            let mut v = eval_libra_gkr(a, &r_sc, deg0);
            debug_assert_eq!(v, libra_prefix);
            if defect == Gkr4Defect::LibraMaskEval && k == 2 {
                v = v.add(EF::ONE);
            }
            v_masks.push(v);
            v
        });

        let (p_out, q_out) = combine4_frac(
            [children[0], children[2], children[4], children[6]],
            [children[1], children[3], children[5], children[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        eq_gkr.push(eq_v);

        tr.absorb_efs(&children);
        if let Some(vm) = v_mask_opt {
            tr.absorb_ef(vm);
        }
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();

        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        gkr_r[r_off(k)..r_off(k + 1)].copy_from_slice(&r_next);
        r_cur = r_next;
        r_scs.push(r_sc.clone());

        let om0 = EF::ONE.sub(s0);
        let om1 = EF::ONE.sub(s1);
        let w = [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)];
        p_cur = w[0]
            .mul(children[0])
            .add(w[1].mul(children[2]))
            .add(w[2].mul(children[4]))
            .add(w[3].mul(children[6]));
        q_cur = w[0]
            .mul(children[1])
            .add(w[1].mul(children[3]))
            .add(w[2].mul(children[5]))
            .add(w[3].mul(children[7]));

        if let Some(mk) = cur_m_opt {
            let r0 = r_sc[0];
            prev_child_mask_info = Some((r0.mul(EF::ONE.sub(r0)), w, mk));
        } else {
            prev_child_mask_info = None;
        }

        layer_proofs.push(Gkr4LayerProof {
            h_mask: h_mask_opt,
            sc_polys,
            sc_r0_deg9_hi,
            children,
            v_mask: v_mask_opt,
        });
        layer_traces.push(Gkr4LayerTrace {
            layer_k: k,
            lambda_k: lambda,
            rho_k: rho_opt,
            h_mask: h_mask_opt,
            v_mask: v_mask_opt,
            claim_in: layer_claim_in,
            sc_steps,
            r_sc,
            children,
            p_out,
            q_out,
            eq_val: eq_v,
            s0,
            s1,
            p_next: p_cur,
            q_next: q_cur,
        });

        if k < layers {
            lambda = tr.squeeze_ef();
            claim = p_cur.add(lambda.mul(q_cur));
        }
    }

    let r_leaf = gkr_r[r_off(layers)..r_off(layers + 1)].to_vec();
    let proof = Gkr4Proof { pl0, ql0, pr0, qr0, root4, inv_den0, layers: layer_proofs };
    let out = Gkr4ClaimOut {
        layers,
        gkr_r,
        lambdas,
        eq_gkr,
        r_leaf,
        p_leaf: p_cur,
        q_leaf: q_cur,
        h_masks,
        v_masks,
        rhos,
        r_scs,
        layer_traces,
    };
    (proof, out)
}

/// Independent native verifier for parametric 4-ary 1-Phase GKR-LogUp (`root_is_4 = false`).
pub fn verify_gkr4_logup(
    proof: &Gkr4Proof,
    layers: usize,
    use_libra: bool,
    tr: &mut Gl16Transcript,
) -> Result<Gkr4ClaimOut, String> {
    verify_gkr4_logup_with_root(proof, layers, false, use_libra, tr)
}

/// Independent native verifier for parametric 4-ary 1-Phase GKR-LogUp (`mask_children = false`).
pub fn verify_gkr4_logup_with_root(
    proof: &Gkr4Proof,
    layers: usize,
    root_is_4: bool,
    use_libra: bool,
    tr: &mut Gl16Transcript,
) -> Result<Gkr4ClaimOut, String> {
    verify_gkr4_logup_full(proof, layers, root_is_4, use_libra, false, tr)
}

/// Independent native verifier for parametric 4-ary 1-Phase GKR-LogUp supporting both
/// `root_is_4` and Libra §4.3 Masked-Children ZK-GKR (`mask_children = true`).
pub fn verify_gkr4_logup_full(
    proof: &Gkr4Proof,
    layers: usize,
    root_is_4: bool,
    use_libra: bool,
    mask_children: bool,
    tr: &mut Gl16Transcript,
) -> Result<Gkr4ClaimOut, String> {
    if mask_children && !use_libra {
        return Err("GKR4 mask_children requires use_libra = true".into());
    }
    if proof.layers.len() != layers {
        return Err(format!("GKR4 layers len {} != {}", proof.layers.len(), layers));
    }

    let r_off = |k: usize| if root_is_4 { k * (k + 1) } else { k * k };
    let mut gkr_r = vec![EF::ZERO; gkr4_chal_efs_with_root(layers, root_is_4)];

    let (mut r_cur, mut p_cur, mut q_cur, mut lambda) = if root_is_4 {
        let r4 = proof
            .root4
            .ok_or_else(|| "GKR4 root_is_4=true requires root4 [p2,q2,p3,q3]".to_string())?;
        let (p_root, q_root) =
            combine4_frac([proof.pl0, proof.pr0, r4[0], r4[2]], [proof.ql0, proof.qr0, r4[1], r4[3]]);
        if p_root != EF::ZERO {
            return Err("GKR4 layer 0 (4-ary root) LogUp grand sum != 0".into());
        }
        if q_root.mul(proof.inv_den0) != EF::ONE {
            return Err("GKR4 layer 0 (4-ary root) zero-denominator guard (q0*q1*q2*q3)*inv_den0 == 1 failed".into());
        }
        tr.absorb_efs(&[proof.pl0, proof.ql0, proof.pr0, proof.qr0, r4[0], r4[1], r4[2], r4[3]]);
        let s0_0 = tr.squeeze_ef();
        let s1_0 = tr.squeeze_ef();
        let lam = tr.squeeze_ef();
        gkr_r[0] = s0_0;
        gkr_r[1] = s1_0;
        let om0 = EF::ONE.sub(s0_0);
        let om1 = EF::ONE.sub(s1_0);
        let w = [om0.mul(om1), s0_0.mul(om1), om0.mul(s1_0), s0_0.mul(s1_0)];
        let pc = w[0].mul(proof.pl0).add(w[1].mul(proof.pr0)).add(w[2].mul(r4[0])).add(w[3].mul(r4[2]));
        let qc = w[0].mul(proof.ql0).add(w[1].mul(proof.qr0)).add(w[2].mul(r4[1])).add(w[3].mul(r4[3]));
        (vec![s0_0, s1_0], pc, qc, lam)
    } else {
        if proof.root4.is_some() {
            return Err("GKR4 root_is_4=false has unexpected root4".into());
        }
        // Layer 0 (binary root): enforce pl0*qr0 + pr0*ql0 == 0 AND (ql0 * qr0) * inv_den0 == 1
        let num0 = proof.pl0.mul(proof.qr0).add(proof.pr0.mul(proof.ql0));
        if num0 != EF::ZERO {
            return Err("GKR4 layer 0 LogUp grand sum != 0".into());
        }
        let den0 = proof.ql0.mul(proof.qr0);
        if den0.mul(proof.inv_den0) != EF::ONE {
            return Err("GKR4 layer 0 zero-denominator guard (ql0*qr0)*inv_den0 == 1 failed".into());
        }

        tr.absorb_efs(&[proof.pl0, proof.ql0, proof.pr0, proof.qr0]);
        let s0_0 = tr.squeeze_ef();
        let lam = tr.squeeze_ef();
        gkr_r[0] = s0_0;
        let pc = EF::ONE.sub(s0_0).mul(proof.pl0).add(s0_0.mul(proof.pr0));
        let qc = EF::ONE.sub(s0_0).mul(proof.ql0).add(s0_0.mul(proof.qr0));
        (vec![s0_0], pc, qc, lam)
    };
    let mut claim = p_cur.add(lambda.mul(q_cur));

    let mut lambdas = Vec::with_capacity(layers);
    let mut eq_gkr = Vec::with_capacity(layers);
    let mut h_masks = Vec::with_capacity(layers);
    let mut v_masks = Vec::with_capacity(layers);
    let mut rhos = Vec::with_capacity(layers);
    let mut r_scs = Vec::with_capacity(layers);

    let mut layer_traces = Vec::with_capacity(layers);

    for k in 1..=layers {
        let n_vars = gkr4_layer_n_vars(k, root_is_4);
        let mask_this_layer = mask_children && k < layers;
        let lp = &proof.layers[k - 1];
        if lp.sc_polys.len() != n_vars {
            return Err(format!("GKR4 layer {} sc_polys len {} != {}", k, lp.sc_polys.len(), n_vars));
        }
        lambdas.push(lambda);

        let (h_mask_opt, rho_opt) = if use_libra {
            let h = lp.h_mask.ok_or_else(|| format!("GKR4 layer {} missing Libra h_mask", k))?;
            tr.absorb_ef(h);
            if mask_children {
                claim = claim.add(h);
                h_masks.push(h);
                rhos.push(EF::ONE);
                (Some(h), Some(EF::ONE))
            } else {
                let rho = tr.squeeze_ef();
                claim = claim.add(rho.mul(h));
                h_masks.push(h);
                rhos.push(rho);
                (Some(h), Some(rho))
            }
        } else {
            if lp.h_mask.is_some() || lp.v_mask.is_some() {
                return Err(format!("GKR4 layer {} unexpected Libra mask in non-ZK mode", k));
            }
            (None, None)
        };
        let layer_claim_in = claim;

        let mut sc_steps = Vec::with_capacity(n_vars);
        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let send = lp.sc_polys[round];
            if mask_this_layer && round == 0 {
                let hi = lp
                    .sc_r0_deg9_hi
                    .ok_or_else(|| format!("GKR4 layer {} missing sc_r0_deg9_hi", k))?;
                let send9 = [
                    send[0], send[1], send[2], send[3], send[4],
                    hi[0], hi[1], hi[2], hi[3],
                ];
                tr.absorb_efs(&send9);
                let claim_in = claim;
                let mut c1 = claim.sub(send9[0].add(send9[0]));
                for j in 1..9 {
                    c1 = c1.sub(send9[j]);
                }
                let full_c10 = [
                    send9[0], c1, send9[1], send9[2], send9[3], send9[4],
                    send9[5], send9[6], send9[7], send9[8],
                ];
                let ri = tr.squeeze_ef();
                r_sc.push(ri);
                claim = eval_deg9_gkr(&full_c10, ri);
                sc_steps.push(Gkr4ScStepTrace {
                    claim_in,
                    full_coeffs: [full_c10[0], full_c10[1], full_c10[2], full_c10[3], full_c10[4], full_c10[5]],
                    challenge: ri,
                    claim_out: claim,
                });
            } else {
                if round == 0 && lp.sc_r0_deg9_hi.is_some() {
                    return Err(format!("GKR4 layer {} unexpected sc_r0_deg9_hi", k));
                }
                tr.absorb_efs(&send);
                let claim_in = claim;
                let c1 = claim
                    .sub(send[0].add(send[0]))
                    .sub(send[1])
                    .sub(send[2])
                    .sub(send[3])
                    .sub(send[4]);
                let full_c = [send[0], c1, send[1], send[2], send[3], send[4]];
                let ri = tr.squeeze_ef();
                r_sc.push(ri);
                claim = eval_deg5(&full_c, ri);
                sc_steps.push(Gkr4ScStepTrace {
                    claim_in,
                    full_coeffs: full_c,
                    challenge: ri,
                    claim_out: claim,
                });
            }
        }

        let ch = lp.children;
        let v_mask_opt = if use_libra {
            let vm = lp.v_mask.ok_or_else(|| format!("GKR4 layer {} missing Libra v_mask", k))?;
            v_masks.push(vm);
            Some(vm)
        } else {
            None
        };

        let (p_out, q_out) = combine4_frac(
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        eq_gkr.push(eq_v);
        let mut expected = eq_v.mul(p_out.add(lambda.mul(q_out)));
        if let (Some(rho), Some(vm)) = (rho_opt, v_mask_opt) {
            expected = expected.add(rho.mul(vm));
        }
        if claim != expected {
            return Err(format!("GKR4 layer {} sumcheck terminal mismatch", k));
        }

        tr.absorb_efs(&ch);
        if let Some(vm) = v_mask_opt {
            tr.absorb_ef(vm);
        }
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();

        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        gkr_r[r_off(k)..r_off(k + 1)].copy_from_slice(&r_next);
        r_cur = r_next;
        r_scs.push(r_sc.clone());

        let om0 = EF::ONE.sub(s0);
        let om1 = EF::ONE.sub(s1);
        let w = [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)];
        p_cur = w[0].mul(ch[0]).add(w[1].mul(ch[2])).add(w[2].mul(ch[4])).add(w[3].mul(ch[6]));
        q_cur = w[0].mul(ch[1]).add(w[1].mul(ch[3])).add(w[2].mul(ch[5])).add(w[3].mul(ch[7]));

        layer_traces.push(Gkr4LayerTrace {
            layer_k: k,
            lambda_k: lambda,
            rho_k: rho_opt,
            h_mask: h_mask_opt,
            v_mask: v_mask_opt,
            claim_in: layer_claim_in,
            sc_steps,
            r_sc,
            children: ch,
            p_out,
            q_out,
            eq_val: eq_v,
            s0,
            s1,
            p_next: p_cur,
            q_next: q_cur,
        });

        if k < layers {
            lambda = tr.squeeze_ef();
            claim = p_cur.add(lambda.mul(q_cur));
        }
    }

    debug_assert_eq!(eq_gkr, eval_eq_gkr_from_r_with_root(&gkr_r, layers, root_is_4));
    let r_leaf = gkr_r[r_off(layers)..r_off(layers + 1)].to_vec();
    Ok(Gkr4ClaimOut {
        layers,
        gkr_r,
        lambdas,
        eq_gkr,
        r_leaf,
        p_leaf: p_cur,
        q_leaf: q_cur,
        h_masks,
        v_masks,
        rhos,
        r_scs,
        layer_traces,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_balanced_leaves(layers: usize) -> (Vec<EF>, Vec<EF>) {
        let n = 2usize << (2 * layers);
        let mut p = vec![EF::ZERO; n];
        let mut q = vec![EF::ONE; n];
        for i in 0..(n / 2) {
            let num = EF([F((i as u64) * 13 + 7), F((i as u64) * 5 + 3), F((i as u64) + 1)]);
            let den = EF([F((i as u64) * 97 + 11), F((i as u64) * 19 + 2), F(3)]);
            p[2 * i] = num;
            q[2 * i] = den;
            p[2 * i + 1] = num.neg();
            q[2 * i + 1] = den;
        }
        (p, q)
    }

    fn make_libra_masks(layers: usize, seed: u64) -> Vec<Vec<EF>> {
        let mut s = seed;
        let mut next_f = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            F::new(s >> 1)
        };
        (1..=layers)
            .map(|k| {
                (0..gkr4_libra_layer_efs(k))
                    .map(|_| EF([next_f(), next_f(), next_f()]))
                    .collect()
            })
            .collect()
    }

    #[test]
    fn test_gkr4_libra_layers6_and_layers8_and_defects() {
        for layers in [6usize, 8usize] {
            let (p_leaves, q_leaves) = make_balanced_leaves(layers);
            let masks1 = make_libra_masks(layers, 0x1111_2222);
            let masks2 = make_libra_masks(layers, 0x9999_8888);

            let mut tr_p = Gl16Transcript::init();
            let (proof, out_p) =
                prove_gkr4_logup(&p_leaves, &q_leaves, layers, Some(&masks1), &mut tr_p, Gkr4Defect::None);
            let raw = proof.to_bytes(layers, true);
            assert_eq!(raw.len(), gkr4_proof_bytes(layers, true));
            let proof_dec = Gkr4Proof::from_bytes(&raw, layers, true).expect("from_bytes failed");
            assert_eq!(proof, proof_dec);

            let mut tr_v = Gl16Transcript::init();
            let out_v =
                verify_gkr4_logup(&proof_dec, layers, true, &mut tr_v).expect("honest Libra GKR4 failed!");
            assert_eq!(out_p.gkr_r, out_v.gkr_r);
            assert_eq!(out_p.p_leaf, out_v.p_leaf);
            assert_eq!(out_p.q_leaf, out_v.q_leaf);
            assert_eq!(out_v.eq_gkr, eval_eq_gkr_from_r(&out_v.gkr_r, layers));
            assert_eq!(tr_p.squeeze_ef(), tr_v.squeeze_ef());

            // Verify p_leaf == MLE(p_leaves)(r_leaf) and q_leaf == MLE(q_leaves)(r_leaf)
            let eq_leaf = build_eq_table(&out_v.r_leaf);
            let mut p_mle = EF::ZERO;
            let mut q_mle = EF::ZERO;
            for i in 0..p_leaves.len() {
                p_mle = p_mle.add(eq_leaf[i].mul(p_leaves[i]));
                q_mle = q_mle.add(eq_leaf[i].mul(q_leaves[i]));
            }
            assert_eq!(out_v.p_leaf, p_mle);
            assert_eq!(out_v.q_leaf, q_mle);

            // Different Libra masks produce completely independent sumcheck polynomials!
            let mut tr_p2 = Gl16Transcript::init();
            let (proof2, _) =
                prove_gkr4_logup(&p_leaves, &q_leaves, layers, Some(&masks2), &mut tr_p2, Gkr4Defect::None);
            let mut tr_v2 = Gl16Transcript::init();
            verify_gkr4_logup(&proof2, layers, true, &mut tr_v2).expect("masks2 verify failed");
            for k in 0..layers {
                assert_ne!(proof.layers[k].h_mask, proof2.layers[k].h_mask);
                assert_ne!(proof.layers[k].sc_polys[0], proof2.layers[k].sc_polys[0]);
                assert_ne!(proof.layers[k].v_mask, proof2.layers[k].v_mask);
            }

            // 6 defect rejections on layers = 6
            if layers == 6 {
                for (label, def) in [
                    ("ZeroDenomLayer0", Gkr4Defect::ZeroDenomLayer0),
                    ("GrandSumNonZero", Gkr4Defect::GrandSumNonZero),
                    ("SumcheckRound", Gkr4Defect::SumcheckRound),
                    ("ChildBoundary", Gkr4Defect::ChildBoundary),
                    ("BadInvDen0", Gkr4Defect::BadInvDen0),
                    ("LibraMaskEval", Gkr4Defect::LibraMaskEval),
                ] {
                    let mut tr_dp = Gl16Transcript::init();
                    let (bad_proof, _) =
                        prove_gkr4_logup(&p_leaves, &q_leaves, layers, Some(&masks1), &mut tr_dp, def);
                    let mut tr_dv = Gl16Transcript::init();
                    assert!(
                        verify_gkr4_logup(&bad_proof, layers, true, &mut tr_dv).is_err(),
                        "GKR4 defect '{}' was wrongly accepted!",
                        label
                    );
                }
            }
        }
    }

    #[test]
    fn test_gkr4_libra_root4_layers7_even_log16_and_defects() {
        let layers = 7usize;
        let n = 4usize << (2 * layers); // 65,536 leaves (LOG_LEAVES = 16)
        let mut p_leaves = vec![EF::ZERO; n];
        let mut q_leaves = vec![EF::ONE; n];
        for i in 0..(n / 2) {
            let num = EF([F((i as u64) * 17 + 5), F((i as u64) * 7 + 2), F((i as u64) + 3)]);
            let den = EF([F((i as u64) * 89 + 13), F((i as u64) * 23 + 4), F(5)]);
            p_leaves[2 * i] = num;
            q_leaves[2 * i] = den;
            p_leaves[2 * i + 1] = num.neg();
            q_leaves[2 * i + 1] = den;
        }
        let mk_masks = |seed: u64| -> Vec<Vec<EF>> {
            let mut s = seed;
            let mut next_f = || {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                F::new(s >> 1)
            };
            (1..=layers)
                .map(|k| {
                    (0..gkr4_libra_layer_efs_with_root(k, true))
                        .map(|_| EF([next_f(), next_f(), next_f()]))
                        .collect()
                })
                .collect()
        };
        let masks1 = mk_masks(0x5555_1111);
        let masks2 = mk_masks(0xAAAA_9999);
        assert_eq!(gkr4_total_rounds_with_root(layers, true), 56);
        assert_eq!(gkr4_libra_total_efs_with_root(layers, true), 287);

        let mut tr_p = Gl16Transcript::init();
        let (proof, out_p) = prove_gkr4_logup_with_root(
            &p_leaves,
            &q_leaves,
            layers,
            true,
            Some(&masks1),
            &mut tr_p,
            Gkr4Defect::None,
        );
        let raw = proof.to_bytes_with_root(layers, true, true);
        assert_eq!(raw.len(), gkr4_proof_bytes_with_root(layers, true, true));
        let proof_dec =
            Gkr4Proof::from_bytes_with_root(&raw, layers, true, true).expect("root4 from_bytes");
        assert_eq!(proof, proof_dec);

        let mut tr_v = Gl16Transcript::init();
        let out_v = verify_gkr4_logup_with_root(&proof_dec, layers, true, true, &mut tr_v)
            .expect("honest root4 Libra GKR4 failed");
        assert_eq!(out_p.gkr_r, out_v.gkr_r);
        assert_eq!(out_v.r_leaf.len(), 16);
        assert_eq!(out_p.p_leaf, out_v.p_leaf);
        assert_eq!(out_p.q_leaf, out_v.q_leaf);
        assert_eq!(tr_p.squeeze_ef(), tr_v.squeeze_ef());

        // Exact MLE match on all 65,536 leaves
        let eq_leaf = build_eq_table(&out_v.r_leaf);
        let mut p_mle = EF::ZERO;
        let mut q_mle = EF::ZERO;
        for i in 0..n {
            p_mle = p_mle.add(eq_leaf[i].mul(p_leaves[i]));
            q_mle = q_mle.add(eq_leaf[i].mul(q_leaves[i]));
        }
        assert_eq!(out_v.p_leaf, p_mle);
        assert_eq!(out_v.q_leaf, q_mle);

        // Fresh Libra masks randomize every layer
        let mut tr_p2 = Gl16Transcript::init();
        let (proof2, _) = prove_gkr4_logup_with_root(
            &p_leaves,
            &q_leaves,
            layers,
            true,
            Some(&masks2),
            &mut tr_p2,
            Gkr4Defect::None,
        );
        let mut tr_v2 = Gl16Transcript::init();
        verify_gkr4_logup_with_root(&proof2, layers, true, true, &mut tr_v2).expect("masks2 failed");
        for k in 0..layers {
            assert_ne!(proof.layers[k].h_mask, proof2.layers[k].h_mask);
            assert_ne!(proof.layers[k].sc_polys[0], proof2.layers[k].sc_polys[0]);
            assert_ne!(proof.layers[k].v_mask, proof2.layers[k].v_mask);
        }

        // All 6 defects + q3 == 0 root guard must fail!
        for (label, def) in [
            ("ZeroDenomLayer0", Gkr4Defect::ZeroDenomLayer0),
            ("GrandSumNonZero", Gkr4Defect::GrandSumNonZero),
            ("SumcheckRound", Gkr4Defect::SumcheckRound),
            ("ChildBoundary", Gkr4Defect::ChildBoundary),
            ("BadInvDen0", Gkr4Defect::BadInvDen0),
            ("LibraMaskEval", Gkr4Defect::LibraMaskEval),
        ] {
            let mut tr_dp = Gl16Transcript::init();
            let (bad_p, _) = prove_gkr4_logup_with_root(
                &p_leaves,
                &q_leaves,
                layers,
                true,
                Some(&masks1),
                &mut tr_dp,
                def,
            );
            let mut tr_dv = Gl16Transcript::init();
            assert!(
                verify_gkr4_logup_with_root(&bad_p, layers, true, true, &mut tr_dv).is_err(),
                "root4 defect '{}' accepted!",
                label
            );
        }
        // Also verify zero q2 or q3 is caught!
        let mut bad_q3 = proof.clone();
        bad_q3.root4.as_mut().unwrap()[3] = EF::ZERO;
        let mut tr_dv = Gl16Transcript::init();
        assert!(verify_gkr4_logup_with_root(&bad_q3, layers, true, true, &mut tr_dv).is_err());

        // Also test Libra §4.3 Masked-Children ZK-GKR on all 6 internal layers!
        let mk_masked = |seed: u64| -> (Vec<Vec<EF>>, Vec<[EF; 8]>) {
            let mut s = seed;
            let mut next_f = || {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                F::new(s >> 1)
            };
            let g_masks = (1..=layers)
                .map(|k| {
                    let cnt = gkr4_libra_layer_efs_full(k, true, k < layers);
                    (0..cnt).map(|_| EF([next_f(), next_f(), next_f()])).collect()
                })
                .collect();
            let c_masks = (0..(layers - 1))
                .map(|_| std::array::from_fn(|_| EF([next_f(), next_f(), next_f()])))
                .collect();
            (g_masks, c_masks)
        };
        let (gm1, cm1) = mk_masked(0x7777_1111);
        let (gm2, cm2) = mk_masked(0x8888_2222);

        let mut tr_mp1 = Gl16Transcript::init();
        let (mp1, mout1) = prove_gkr4_logup_full(
            &p_leaves, &q_leaves, layers, true, Some(&gm1), Some(&cm1), &mut tr_mp1, Gkr4Defect::None,
        );
        let mraw = mp1.to_bytes_full(layers, true, true, true);
        assert_eq!(mraw.len(), gkr4_proof_bytes_full(layers, true, true, true));
        let mdec = Gkr4Proof::from_bytes_full(&mraw, layers, true, true, true).expect("masked from_bytes");
        assert_eq!(mp1, mdec);
        let mut tr_mv1 = Gl16Transcript::init();
        let mv1 = verify_gkr4_logup_full(&mdec, layers, true, true, true, &mut tr_mv1)
            .expect("honest masked-children GKR4 failed");
        assert_eq!(mout1.p_leaf, mv1.p_leaf);
        assert_eq!(mout1.q_leaf, mv1.q_leaf);
        assert_eq!(tr_mp1.squeeze_ef(), tr_mv1.squeeze_ef());
        // Verify final layer (k=7) p_leaf / q_leaf STILL equals exact unmasked MLE(leaves)(r_leaf)!
        let eq_ml = build_eq_table(&mv1.r_leaf);
        let (mut pm, mut qm) = (EF::ZERO, EF::ZERO);
        for i in 0..n {
            pm = pm.add(eq_ml[i].mul(p_leaves[i]));
            qm = qm.add(eq_ml[i].mul(q_leaves[i]));
        }
        assert_eq!(mv1.p_leaf, pm);
        assert_eq!(mv1.q_leaf, qm);

        // Fresh masks completely randomize EVERY internal layer's children[0..8] even on identical leaves!
        let mut tr_mp2 = Gl16Transcript::init();
        let (mp2, _) = prove_gkr4_logup_full(
            &p_leaves, &q_leaves, layers, true, Some(&gm2), Some(&cm2), &mut tr_mp2, Gkr4Defect::None,
        );
        let mut tr_mv2 = Gl16Transcript::init();
        verify_gkr4_logup_full(&mp2, layers, true, true, true, &mut tr_mv2).expect("masked seed2 failed");
        for l_idx in 0..(layers - 1) {
            for c in 0..8 {
                assert_ne!(mp1.layers[l_idx].children[c], mp2.layers[l_idx].children[c]);
            }
            assert_ne!(mp1.layers[l_idx].sc_r0_deg9_hi, mp2.layers[l_idx].sc_r0_deg9_hi);
        }
        // Tampering sc_r0_deg9_hi or children or h_pad must fail!
        let mut bad_hi = mp1.clone();
        bad_hi.layers[0].sc_r0_deg9_hi.as_mut().unwrap()[0] =
            bad_hi.layers[0].sc_r0_deg9_hi.unwrap()[0].add(EF::ONE);
        assert!(verify_gkr4_logup_full(&bad_hi, layers, true, true, true, &mut Gl16Transcript::init()).is_err());
    }
}
