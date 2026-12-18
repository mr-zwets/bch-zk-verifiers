#![allow(dead_code)]
//! 4-ary 1-Phase GKR-LogUp ([PH23], ePrint 2023/1284) on `8,192 = 2 × 4^6` leaves over Goldilocks³,
//! driven by `Gl16Transcript` (`DM-GL16`).
//!
//! Tree geometry (`N_LEAVES = 8,192 = 2^13 = 2 × 4^6`):
//!   - Layer `0` (binary root, `2 -> 1`, 0 sumcheck rounds):
//!       Prover sends `(pl0, ql0, pr0, qr0, inv_den0)`.
//!       Verifier checks `pl0*qr0 + pr0*ql0 == 0` AND `(ql0 * qr0) * inv_den0 == 1` (zero-denom guard!).
//!       Absorbs `[pl0, ql0, pr0, qr0]`, squeezes `(s0_0, lambda_1)`.
//!       `r_0 = [s0_0]` (len 1).
//!   - Layers `k = 1..=6` (4-ary, `2*4^{k-1} -> 2*4^k`):
//!       Runs `2k - 1` degree-5 sumcheck rounds (`1 + 3 + 5 + 7 + 9 + 11 = 36` rounds total!).
//!       Combines 4 child fractions `(p0..p3, q0..q3)` at `(r_sc, 0..3)` via rational addition:
//!         `p01 = p0*q1 + p1*q0`, `q01 = q0*q1`,
//!         `p23 = p2*q3 + p3*q2`, `q23 = q2*q3`,
//!         `p_out = p01*q23 + p23*q01`, `q_out = q01*q23`.
//!       Checks `claim == eq(r_{k-1}, r_sc) * (p_out + lambda_k * q_out)`.
//!       Absorbs `[p0, q0, p1, q1, p2, q2, p3, q3]`, squeezes 2-bit selector `(s0_k, s1_k)`,
//!       forms `r_k = [s0_k, s1_k, r_sc[0..2k-1]]` (len `2k + 1`),
//!       combines `(p_j, q_j)` via `eq2((s0_k, s1_k), j)`, and (for `k < 6`) squeezes `lambda_{k+1}`.
//!
//! Exact `gkr_r[49 EF]` layout (`1,176 B`):
//!   Concatenation `r_0[1] || r_1[3] || r_2[5] || r_3[7] || r_4[9] || r_5[11] || r_6[13]`:
//!     - Layer `k` (`k = 0..=6`) occupies `gkr_r[k*k .. (k+1)*(k+1)]` (len `2k + 1`).
//!     - For `k = 1..=6`: `r_{k-1} = gkr_r[(k-1)^2 .. k^2]`, `r_sc_k = gkr_r[k^2 + 2 .. (k+1)^2]`,
//!       and `eq_gkr[k-1] = eval_eq(r_{k-1}, r_sc_k)`!
//!     - At Layer 6: `r_leaf = gkr_r[36..49]` (13 EFs contiguous):
//!       `r_group = gkr_r[36..40]` (4 EFs), `r_row_lu = gkr_r[40..49]` (9 EFs)!

use crate::dm_gl16::Gl16Transcript;
use crate::field::{EF, F};

pub const GKR4_LAYERS: usize = 6;
pub const GKR4_LOG_LEAVES: usize = 1 + 2 * GKR4_LAYERS; // 13
pub const GKR4_N_LEAVES: usize = 1 << GKR4_LOG_LEAVES;  // 8,192
pub const GKR4_TOTAL_ROUNDS: usize = 36;                // 1 + 3 + 5 + 7 + 9 + 11
pub const GKR4_CHAL_EFS: usize = 49;                    // 1 + 3 + 5 + 7 + 9 + 11 + 13
pub const GKR4_DEG: usize = 5;

/// Exact byte length of serialized `Gkr4Proof`:
/// Layer 0: 5 EFs (`120 B`) + 36 deg-5 SC rounds × 5 EFs (`4,320 B`) + 6 layers × 8 child EFs (`1,152 B`) = `5,592 B`.
pub const GKR4_PROOF_BYTES: usize = 5 * 24 + GKR4_TOTAL_ROUNDS * 5 * 24 + GKR4_LAYERS * 8 * 24;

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

/// Precompute all 6 layer `eq_gkr[k-1] = eval_eq(r_{k-1}, r_sc_k)` directly from `gkr_r[49]`.
pub fn eval_eq_gkr_from_r(gkr_r: &[EF; GKR4_CHAL_EFS]) -> [EF; GKR4_LAYERS] {
    let mut out = [EF::ZERO; GKR4_LAYERS];
    for k in 1..=GKR4_LAYERS {
        let r_prev = &gkr_r[(k - 1) * (k - 1)..k * k];
        let r_sc = &gkr_r[k * k + 2..(k + 1) * (k + 1)];
        out[k - 1] = eval_eq(r_prev, r_sc);
    }
    out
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
fn combine4_frac(
    p: [EF; 4],
    q: [EF; 4],
) -> (EF, EF) {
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
    /// `2k - 1` sumcheck rounds, each `[c0, c2, c3, c4, c5]`.
    pub sc_polys: Vec<[EF; 5]>,
    /// 4 child pairs `[p0, q0, p1, q1, p2, q2, p3, q3]`.
    pub children: [EF; 8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gkr4Proof {
    pub pl0: EF,
    pub ql0: EF,
    pub pr0: EF,
    pub qr0: EF,
    pub inv_den0: EF,
    pub layers: Vec<Gkr4LayerProof>, // length = GKR4_LAYERS = 6
}

impl Gkr4Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        assert_eq!(self.layers.len(), GKR4_LAYERS);
        let mut out = Vec::with_capacity(GKR4_PROOF_BYTES);
        for v in [self.pl0, self.ql0, self.pr0, self.qr0, self.inv_den0] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for (idx, layer) in self.layers.iter().enumerate() {
            let k = idx + 1;
            assert_eq!(layer.sc_polys.len(), 2 * k - 1);
            for poly in &layer.sc_polys {
                for &v in poly {
                    out.extend_from_slice(&v.to_le_bytes());
                }
            }
            for &v in &layer.children {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        debug_assert_eq!(out.len(), GKR4_PROOF_BYTES);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != GKR4_PROOF_BYTES {
            return Err(format!("GKR4 proof len {} != {}", bytes.len(), GKR4_PROOF_BYTES));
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
        let inv_den0 = read_ef(&mut pos)?;
        let mut layers = Vec::with_capacity(GKR4_LAYERS);
        for k in 1..=GKR4_LAYERS {
            let n_rounds = 2 * k - 1;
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
            let mut children = [EF::ZERO; 8];
            for c in &mut children {
                *c = read_ef(&mut pos)?;
            }
            layers.push(Gkr4LayerProof { sc_polys, children });
        }
        debug_assert_eq!(pos, GKR4_PROOF_BYTES);
        Ok(Self { pl0, ql0, pr0, qr0, inv_den0, layers })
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
    pub claim_in: EF,
    pub sc_steps: Vec<Gkr4ScStepTrace>,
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
    pub gkr_r: [EF; GKR4_CHAL_EFS],
    pub lambdas: [EF; GKR4_LAYERS],
    pub eq_gkr: [EF; GKR4_LAYERS],
    pub r_leaf: [EF; GKR4_LOG_LEAVES], // == gkr_r[36..49]
    pub p_leaf: EF,
    pub q_leaf: EF,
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
}

/// Prove 4-ary 1-Phase GKR-LogUp on `8,192 = 2 × 4^6` leaves (`sum_i p[i]/q[i] == 0`),
/// returning `(Gkr4Proof, Gkr4ClaimOut)` and advancing `tr` in lockstep.
pub fn prove_gkr4_logup(
    p_leaves: &[EF],
    q_leaves: &[EF],
    tr: &mut Gl16Transcript,
    defect: Gkr4Defect,
) -> (Gkr4Proof, Gkr4ClaimOut) {
    assert_eq!(p_leaves.len(), GKR4_N_LEAVES);
    assert_eq!(q_leaves.len(), GKR4_N_LEAVES);

    // Build layers bottom-up: layers_p[6] has len 8,192; layers_p[k] has len 2 * 4^k.
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); GKR4_LAYERS + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); GKR4_LAYERS + 1];
    layers_p[GKR4_LAYERS] = p_leaves.to_vec();
    layers_q[GKR4_LAYERS] = q_leaves.to_vec();

    for k in (0..GKR4_LAYERS).rev() {
        let len = 2usize << (2 * k); // 2 * 4^k
        let mut lp = vec![EF::ZERO; len];
        let mut lq = vec![EF::ZERO; len];
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];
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

    // Layer 0 (binary root: 2 nodes -> 1 root)
    let mut pl0 = layers_p[0][0];
    let mut ql0 = layers_q[0][0];
    let pr0 = layers_p[0][1];
    let qr0 = layers_q[0][1];
    let mut inv_den0 = {
        let den0 = ql0.mul(qr0);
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

    tr.absorb_efs(&[pl0, ql0, pr0, qr0]);
    let s0_0 = tr.squeeze_ef();
    let mut lambda = tr.squeeze_ef();

    let mut gkr_r = [EF::ZERO; GKR4_CHAL_EFS];
    gkr_r[0] = s0_0;
    let mut lambdas = [EF::ZERO; GKR4_LAYERS];
    let mut eq_gkr = [EF::ZERO; GKR4_LAYERS];

    let mut r_cur: Vec<EF> = vec![s0_0];
    let mut p_cur = EF::ONE.sub(s0_0).mul(pl0).add(s0_0.mul(pr0));
    let mut q_cur = EF::ONE.sub(s0_0).mul(ql0).add(s0_0.mul(qr0));
    let mut claim = p_cur.add(lambda.mul(q_cur));

    let mut layer_proofs = Vec::with_capacity(GKR4_LAYERS);
    let mut layer_traces = Vec::with_capacity(GKR4_LAYERS);

    // Layers k = 1..=6 (4-ary)
    for k in 1..=GKR4_LAYERS {
        let n_vars = 2 * k - 1;
        let n_nodes = 1usize << n_vars;
        lambdas[k - 1] = lambda;
        let layer_claim_in = claim;

        let cp = &layers_p[k];
        let cq = &layers_q[k];
        debug_assert_eq!(cp.len(), 4 * n_nodes);

        let mut eq_cur = build_eq_table(&r_cur);
        let mut p_ch: [Vec<EF>; 4] = [
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
        ];
        let mut q_ch: [Vec<EF>; 4] = [
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
        ];
        for i in 0..n_nodes {
            for j in 0..4 {
                p_ch[j].push(cp[4 * i + j]);
                q_ch[j].push(cq[4 * i + j]);
            }
        }

        let mut sc_polys = Vec::with_capacity(n_vars);
        let mut sc_steps = Vec::with_capacity(n_vars);
        let mut r_sc = Vec::with_capacity(n_vars);

        for round in 0..n_vars {
            let half = 1usize << (n_vars - 1 - round);
            let mut ys = [EF::ZERO; 6];

            for b in 0..half {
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

                for t in 0..6 {
                    let (po, qo) = combine4_frac(cur_p, cur_q);
                    ys[t] = ys[t].add(cur_e.mul(po.add(lambda.mul(qo))));
                    if t < 5 {
                        cur_e = cur_e.add(de);
                        for j in 0..4 {
                            cur_p[j] = cur_p[j].add(dp[j]);
                            cur_q[j] = cur_q[j].add(dq[j]);
                        }
                    }
                }
            }

            let mut coeffs = interp_deg5(&ys);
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

            // Fold tables along ri
            let mut ne = Vec::with_capacity(half);
            let mut np: [Vec<EF>; 4] = [
                Vec::with_capacity(half),
                Vec::with_capacity(half),
                Vec::with_capacity(half),
                Vec::with_capacity(half),
            ];
            let mut nq: [Vec<EF>; 4] = [
                Vec::with_capacity(half),
                Vec::with_capacity(half),
                Vec::with_capacity(half),
                Vec::with_capacity(half),
            ];
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                ne.push(eq_cur[i0].add(ri.mul(eq_cur[i1].sub(eq_cur[i0]))));
                for j in 0..4 {
                    np[j].push(p_ch[j][i0].add(ri.mul(p_ch[j][i1].sub(p_ch[j][i0]))));
                    nq[j].push(q_ch[j][i0].add(ri.mul(q_ch[j][i1].sub(q_ch[j][i0]))));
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
        let (p_out, q_out) = combine4_frac(
            [children[0], children[2], children[4], children[6]],
            [children[1], children[3], children[5], children[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        eq_gkr[k - 1] = eq_v;

        tr.absorb_efs(&children);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();

        let mut r_next = Vec::with_capacity(2 * k + 1);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        gkr_r[k * k..(k + 1) * (k + 1)].copy_from_slice(&r_next);
        r_cur = r_next;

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

        layer_proofs.push(Gkr4LayerProof { sc_polys, children });
        layer_traces.push(Gkr4LayerTrace {
            layer_k: k,
            lambda_k: lambda,
            claim_in: layer_claim_in,
            sc_steps,
            children,
            p_out,
            q_out,
            eq_val: eq_v,
            s0,
            s1,
            p_next: p_cur,
            q_next: q_cur,
        });

        if k < GKR4_LAYERS {
            lambda = tr.squeeze_ef();
            claim = p_cur.add(lambda.mul(q_cur));
        }
    }

    let r_leaf: [EF; GKR4_LOG_LEAVES] = gkr_r[36..49].try_into().unwrap();
    let proof = Gkr4Proof { pl0, ql0, pr0, qr0, inv_den0, layers: layer_proofs };
    let out = Gkr4ClaimOut { gkr_r, lambdas, eq_gkr, r_leaf, p_leaf: p_cur, q_leaf: q_cur, layer_traces };
    (proof, out)
}

/// Independent native verifier for 4-ary 1-Phase GKR-LogUp.
pub fn verify_gkr4_logup(
    proof: &Gkr4Proof,
    tr: &mut Gl16Transcript,
) -> Result<Gkr4ClaimOut, String> {
    if proof.layers.len() != GKR4_LAYERS {
        return Err(format!("GKR4 layers len {} != {}", proof.layers.len(), GKR4_LAYERS));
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
    let mut lambda = tr.squeeze_ef();

    let mut gkr_r = [EF::ZERO; GKR4_CHAL_EFS];
    gkr_r[0] = s0_0;
    let mut lambdas = [EF::ZERO; GKR4_LAYERS];
    let mut eq_gkr = [EF::ZERO; GKR4_LAYERS];

    let mut r_cur: Vec<EF> = vec![s0_0];
    let mut p_cur = EF::ONE.sub(s0_0).mul(proof.pl0).add(s0_0.mul(proof.pr0));
    let mut q_cur = EF::ONE.sub(s0_0).mul(proof.ql0).add(s0_0.mul(proof.qr0));
    let mut claim = p_cur.add(lambda.mul(q_cur));

    let mut layer_traces = Vec::with_capacity(GKR4_LAYERS);

    for k in 1..=GKR4_LAYERS {
        let n_vars = 2 * k - 1;
        let lp = &proof.layers[k - 1];
        if lp.sc_polys.len() != n_vars {
            return Err(format!("GKR4 layer {} sc_polys len {} != {}", k, lp.sc_polys.len(), n_vars));
        }
        lambdas[k - 1] = lambda;
        let layer_claim_in = claim;

        let mut sc_steps = Vec::with_capacity(n_vars);
        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let send = lp.sc_polys[round];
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

        let ch = lp.children;
        let (p_out, q_out) = combine4_frac(
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        eq_gkr[k - 1] = eq_v;
        let expected = eq_v.mul(p_out.add(lambda.mul(q_out)));
        if claim != expected {
            return Err(format!("GKR4 layer {} sumcheck terminal mismatch", k));
        }

        tr.absorb_efs(&ch);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();

        let mut r_next = Vec::with_capacity(2 * k + 1);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        gkr_r[k * k..(k + 1) * (k + 1)].copy_from_slice(&r_next);
        r_cur = r_next;

        let om0 = EF::ONE.sub(s0);
        let om1 = EF::ONE.sub(s1);
        let w = [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)];
        p_cur = w[0].mul(ch[0]).add(w[1].mul(ch[2])).add(w[2].mul(ch[4])).add(w[3].mul(ch[6]));
        q_cur = w[0].mul(ch[1]).add(w[1].mul(ch[3])).add(w[2].mul(ch[5])).add(w[3].mul(ch[7]));

        layer_traces.push(Gkr4LayerTrace {
            layer_k: k,
            lambda_k: lambda,
            claim_in: layer_claim_in,
            sc_steps,
            children: ch,
            p_out,
            q_out,
            eq_val: eq_v,
            s0,
            s1,
            p_next: p_cur,
            q_next: q_cur,
        });

        if k < GKR4_LAYERS {
            lambda = tr.squeeze_ef();
            claim = p_cur.add(lambda.mul(q_cur));
        }
    }

    // Verify eq_gkr matches CashVM's direct precomputation from gkr_r[49]
    debug_assert_eq!(eq_gkr, eval_eq_gkr_from_r(&gkr_r));

    let r_leaf: [EF; GKR4_LOG_LEAVES] = gkr_r[36..49].try_into().unwrap();
    Ok(Gkr4ClaimOut { gkr_r, lambdas, eq_gkr, r_leaf, p_leaf: p_cur, q_leaf: q_cur, layer_traces })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_balanced_leaves() -> (Vec<EF>, Vec<EF>) {
        // Construct 8,192 leaves with exact cancelling rational pairs so sum_i p[i]/q[i] == 0
        // and all q[i] != 0.
        let mut p = vec![EF::ZERO; GKR4_N_LEAVES];
        let mut q = vec![EF::ONE; GKR4_N_LEAVES];
        for i in 0..(GKR4_N_LEAVES / 2) {
            let num = EF([F((i as u64) * 13 + 7), F((i as u64) * 5 + 3), F((i as u64) + 1)]);
            let den = EF([F((i as u64) * 97 + 11), F((i as u64) * 19 + 2), F(3)]);
            p[2 * i] = num;
            q[2 * i] = den;
            p[2 * i + 1] = num.neg();
            q[2 * i + 1] = den;
        }
        (p, q)
    }

    #[test]
    fn test_gkr4_honest_and_5_defects() {
        let (p_leaves, q_leaves) = make_balanced_leaves();

        // 1. Honest prove + serialize + verify + MLE check + eq_gkr_from_r parity
        let mut tr_p = Gl16Transcript::init();
        let (proof, out_p) = prove_gkr4_logup(&p_leaves, &q_leaves, &mut tr_p, Gkr4Defect::None);
        let raw = proof.to_bytes();
        assert_eq!(raw.len(), GKR4_PROOF_BYTES);
        let proof_dec = Gkr4Proof::from_bytes(&raw).expect("Gkr4Proof::from_bytes failed");
        assert_eq!(proof, proof_dec);

        let mut tr_v = Gl16Transcript::init();
        let out_v = verify_gkr4_logup(&proof_dec, &mut tr_v).expect("honest GKR4 failed!");
        assert_eq!(out_p.gkr_r, out_v.gkr_r);
        assert_eq!(out_p.p_leaf, out_v.p_leaf);
        assert_eq!(out_p.q_leaf, out_v.q_leaf);
        assert_eq!(out_v.eq_gkr, eval_eq_gkr_from_r(&out_v.gkr_r));
        assert_eq!(tr_p.squeeze_ef(), tr_v.squeeze_ef(), "transcript desync after GKR4!");

        // Directly verify p_leaf == MLE(p_leaves)(r_leaf) and q_leaf == MLE(q_leaves)(r_leaf)!
        let eq_leaf = build_eq_table(&out_v.r_leaf);
        let mut p_mle = EF::ZERO;
        let mut q_mle = EF::ZERO;
        for i in 0..GKR4_N_LEAVES {
            p_mle = p_mle.add(eq_leaf[i].mul(p_leaves[i]));
            q_mle = q_mle.add(eq_leaf[i].mul(q_leaves[i]));
        }
        assert_eq!(out_v.p_leaf, p_mle, "p_leaf != MLE(p_leaves)(r_leaf)!");
        assert_eq!(out_v.q_leaf, q_mle, "q_leaf != MLE(q_leaves)(r_leaf)!");

        // 2. Five defect rejections:
        for (label, def) in [
            ("ZeroDenomLayer0", Gkr4Defect::ZeroDenomLayer0),
            ("GrandSumNonZero", Gkr4Defect::GrandSumNonZero),
            ("SumcheckRound", Gkr4Defect::SumcheckRound),
            ("ChildBoundary", Gkr4Defect::ChildBoundary),
            ("BadInvDen0", Gkr4Defect::BadInvDen0),
        ] {
            let mut tr_dp = Gl16Transcript::init();
            let (bad_proof, _) = prove_gkr4_logup(&p_leaves, &q_leaves, &mut tr_dp, def);
            let mut tr_dv = Gl16Transcript::init();
            let res = verify_gkr4_logup(&bad_proof, &mut tr_dv);
            assert!(res.is_err(), "GKR4 defect '{}' was wrongly accepted!", label);
        }

        // 3. Also test genuine zero leaf denominator (sum=0 trivially because 0/0) -> rejected!
        let mut bad_q = q_leaves.clone();
        bad_q[1234] = EF::ZERO;
        let mut tr_zp = Gl16Transcript::init();
        let (zero_proof, _) = prove_gkr4_logup(&p_leaves, &bad_q, &mut tr_zp, Gkr4Defect::None);
        let mut tr_zv = Gl16Transcript::init();
        assert!(
            verify_gkr4_logup(&zero_proof, &mut tr_zv).is_err(),
            "zero denominator leaf was wrongly accepted!"
        );
    }
}
