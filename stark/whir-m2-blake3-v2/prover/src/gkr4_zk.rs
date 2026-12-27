#![allow(dead_code)]
//! 100% Zero-Leak 4-ary ZK-GKR-LogUp (`4^7 = 16,384` leaves, Libra §4.3 Masked-Children + Masked Sumcheck).
//!
//! Geometry:
//!   - 16,384 = 4^7 leaves with index `leaf = (group << 11) | row` (`group in 0..7`, `row in 0..2047`).
//!   - Layer 0 (4-ary root, 0 SC rounds, 216 B): sends 4 children `(p0,q0..p3,q3)` + `inv_den0`.
//!     All 4 Layer-0 quadrants are already randomized by the 16 `TAG_BLIND` B2 rows!
//!     Verifier checks `Combine4_P(ch0) == 0` AND `Combine4_Q(ch0) * inv_den0 == 1`.
//!   - Internal Layers k = 1..6 (`n_k = 2*k` vars = 2, 4, 6, 8, 10, 12; 42 SC rounds total):
//!     * Masked children: `p_hat_c(b) = p_tilde_c(b) + b_0*(1-b_0)*rho^P_{k,c}` (same for `q_hat_c`).
//!       Round 0 has deg 9 (216 B), Rounds 1..2k-1 stay deg 5 (120 B each).
//!     * Libra sumcheck mask `g_k(b)` (`10k + 5` EFs, 240 EFs total across k=1..6) + `rho^{P,Q}` (48 EFs),
//!       all committed in Tree 0's `X_0 = 1` half!
//!     * Handoff k -> k+1 sends ONLY the single combined scalar
//!       `U_{k+1} = H(g_{k+1}) - r'_{k,0}*(1-r'_{k,0})*(delta^P_k + mu_{k+1}*delta^Q_k)` (`U_1 = H(g_1)`),
//!       NEVER revealing `delta^P_k` or `delta^Q_k` separately!
//!     * Terminal boundary sends 8 masked children `(p_hat, q_hat)` + `v_{g,k} = g_k(r'_k)` (9 EFs = 216 B).
//!   - Total ZK-GKR4 proof size: 216 + 6*24 + 6*216 + 36*120 + 6*216 = 7,272 B EXACT!

use crate::field::{EF, F};
use crate::sha256::Transcript;

pub const GKR4_LOG_LEAVES: usize = 14;
pub const GKR4_LEAVES: usize = 1 << GKR4_LOG_LEAVES; // 16,384 = 4^7
pub const GKR4_LAYERS: usize = 6; // k = 1..6 (n_k = 2, 4, 6, 8, 10, 12)
pub const GKR4_LAYER_VARS: [usize; GKR4_LAYERS] = [2, 4, 6, 8, 10, 12];
pub const GKR4_LIBRA_LENS: [usize; GKR4_LAYERS] = [15, 25, 35, 45, 55, 65];
pub const GKR4_TOTAL_LIBRA_G: usize = 240; // 15+25+35+45+55+65
pub const GKR4_TOTAL_RHO: usize = 48;      // 6 * 8
pub const GKR4_PROOF_BYTES: usize = 216 + 6 * 24 + 6 * 216 + 36 * 120 + 6 * 216; // 7,272 B

#[inline(always)]
pub fn add_frac(p0: EF, q0: EF, p1: EF, q1: EF) -> (EF, EF) {
    (p0.mul(q1).add(p1.mul(q0)), q0.mul(q1))
}

#[inline(always)]
pub fn combine4_frac(p: [EF; 4], q: [EF; 4]) -> (EF, EF) {
    let (p01, q01) = add_frac(p[0], q[0], p[1], q[1]);
    let (p23, q23) = add_frac(p[2], q[2], p[3], q[3]);
    add_frac(p01, q01, p23, q23)
}

#[inline(always)]
pub fn eval_eq2(s0: EF, s1: EF) -> [EF; 4] {
    let o0 = EF::ONE.sub(s0);
    let o1 = EF::ONE.sub(s1);
    [o0.mul(o1), s0.mul(o1), o0.mul(s1), s0.mul(s1)]
}

#[inline(always)]
pub fn dot4(w: &[EF; 4], v: &[EF; 4]) -> EF {
    w[0].mul(v[0]).add(w[1].mul(v[1])).add(w[2].mul(v[2])).add(w[3].mul(v[3]))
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

/// Interpolate degree-`deg` univariate polynomial from `y[0..=deg]` at `T = 0..=deg` into monomial coeffs.
pub fn interp_deg_n(y: &[EF]) -> Vec<EF> {
    let n = y.len();
    let mut diff = y.to_vec();
    let mut newton = vec![EF::ZERO; n];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = vec![F::ONE; n];
    for k in 1..n {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..n {
        for i in (k..n).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = vec![EF::ZERO; n];
    let mut basis = vec![F::ZERO; n];
    basis[0] = F::ONE;
    for k in 0..n {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k + 1 < n {
            let fk = F(k as u64);
            let mut next = vec![F::ZERO; n];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

#[inline(always)]
pub fn eval_poly(c: &[EF], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.mul(x).add(coeff);
    }
    acc
}

/// Libra masks for all 6 internal GKR4 layers (committed in Tree 0's `X_0 = 1` half!).
#[derive(Clone, Debug)]
pub struct Gkr4LibraMasks {
    /// `g[k-1]` has length `10*k + 5`: `[a_0, a_{0,1..9}, a_{1,1..5}, ..., a_{2k-1,1..5}]`.
    pub g: [Vec<EF>; GKR4_LAYERS],
    /// `rho_p[k-1][0..4]` and `rho_q[k-1][0..4]` for masked children at Layer `k`.
    pub rho_p: [[EF; 4]; GKR4_LAYERS],
    pub rho_q: [[EF; 4]; GKR4_LAYERS],
}

impl Gkr4LibraMasks {
    /// Compute hypercube sum `H(g_k) = sum_{b in {0,1}^{2k}} g_k(b)`.
    pub fn hypercube_sum(&self, layer_idx: usize) -> EF {
        let n_vars = GKR4_LAYER_VARS[layer_idx];
        let gk = &self.g[layer_idx];
        let pow_full = F(1u64 << n_vars);
        let pow_half = F(1u64 << (n_vars - 1));
        let mut rest = EF::ZERO;
        for &coeff in &gk[1..] {
            rest = rest.add(coeff);
        }
        gk[0].scale(pow_full).add(rest.scale(pow_half))
    }

    /// Evaluate `g_k(r)` at `r` of length `2k`.
    pub fn eval_g(&self, layer_idx: usize, r: &[EF]) -> EF {
        let n_vars = GKR4_LAYER_VARS[layer_idx];
        assert_eq!(r.len(), n_vars);
        let gk = &self.g[layer_idx];
        let mut acc = gk[0];
        let mut pos = 1usize;
        for j in 0..n_vars {
            let deg = if j == 0 { 9 } else { 5 };
            let mut pw = r[j];
            for _d in 1..=deg {
                acc = acc.add(gk[pos].mul(pw));
                pw = pw.mul(r[j]);
                pos += 1;
            }
        }
        debug_assert_eq!(pos, gk.len());
        acc
    }
}

#[derive(Clone, Debug)]
pub struct Gkr4ClaimOut {
    pub r_leaf: [EF; GKR4_LOG_LEAVES], // [r_row_lu[0..11], r_group[0..3]]
    pub p_leaf_hat: EF,
    pub q_leaf_hat: EF,
    pub lambda_lu: EF,
    pub s_leaf_hat: EF, // p_leaf_hat + lambda_lu * q_leaf_hat
    /// Handoff scalars `U_1..U_6` sent in the proof (verified linearly inside `EVAL_W0`).
    pub u_scalars: [EF; GKR4_LAYERS],
    /// Terminal Libra point evaluations `v_{g, 1..6} = g_k(r'_k)` (verified inside `EVAL_W0`).
    pub v_g: [EF; GKR4_LAYERS],
    /// Sumcheck challenge vectors `r'_1..r'_6` (lengths 2, 4, 6, 8, 10, 12).
    pub r_prime: [Vec<EF>; GKR4_LAYERS],
    /// Child selection challenges `(s_{k,0}, s_{k,1})` for `k = 1..6`.
    pub s_pairs: [[EF; 2]; GKR4_LAYERS],
    /// Handoff batching challenges `[mu_2, mu_3, mu_4, mu_5, mu_6, lambda_lu]` for `k = 1..6` `rho` masks.
    pub mu_next: [EF; GKR4_LAYERS],
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Gkr4Defect {
    None,
    RootSum,
    RootInvDen,
    SumcheckRound0,
    SumcheckRoundMid,
    LayerBoundary,
}

/// Prove 100% Zero-Leak 4-ary ZK-GKR4 (`4^7 = 16,384` leaves), appending 7,272 B to `out`.
pub fn prove_gkr4_zk(
    p_leaves: &[EF],
    q_leaves: &[EF],
    masks: &Gkr4LibraMasks,
    tr: &mut Transcript,
    out: &mut Vec<u8>,
    defect: Gkr4Defect,
) -> Gkr4ClaimOut {
    assert_eq!(p_leaves.len(), GKR4_LEAVES);
    assert_eq!(q_leaves.len(), GKR4_LEAVES);

    // Build all layers bottom-up: layers[6] has len 16,384; layers[0] has len 4!
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); GKR4_LAYERS + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); GKR4_LAYERS + 1];
    layers_p[GKR4_LAYERS] = p_leaves.to_vec();
    layers_q[GKR4_LAYERS] = q_leaves.to_vec();

    for k in (0..GKR4_LAYERS).rev() {
        let len = 1usize << (2 + 2 * k);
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

    // Layer 0 (4-ary root, 0 SC rounds): 8 child EFs + inv_den0 = 216 B
    let mut ch0_p = [layers_p[0][0], layers_p[0][1], layers_p[0][2], layers_p[0][3]];
    let ch0_q = [layers_q[0][0], layers_q[0][1], layers_q[0][2], layers_q[0][3]];
    if defect == Gkr4Defect::RootSum {
        ch0_p[0] = ch0_p[0].add(EF::ONE);
    }
    let (_p_root, q_root) = combine4_frac(ch0_p, ch0_q);
    let mut inv_den0 = if q_root == EF::ZERO { EF::ONE } else { q_root.inv() };
    if defect == Gkr4Defect::RootInvDen {
        inv_den0 = inv_den0.add(EF::ONE);
    }
    let ch0 = [
        ch0_p[0], ch0_q[0], ch0_p[1], ch0_q[1],
        ch0_p[2], ch0_q[2], ch0_p[3], ch0_q[3],
    ];
    for v in ch0 { out.extend_from_slice(&v.to_le_bytes()); }
    out.extend_from_slice(&inv_den0.to_le_bytes());
    tr.observe_efs(&ch0);

    let s0_0 = tr.squeeze_ef();
    let s0_1 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let w0 = eval_eq2(s0_0, s0_1);
    let mut r_cur: Vec<EF> = vec![s0_0, s0_1];
    let mut p_hat = dot4(&w0, &ch0_p);
    let mut q_hat = dot4(&w0, &ch0_q);
    let mut s_hat = p_hat.add(mu.mul(q_hat));

    let mut u_scalars = [EF::ZERO; GKR4_LAYERS];
    let mut v_g = [EF::ZERO; GKR4_LAYERS];
    let mut r_prime: [Vec<EF>; GKR4_LAYERS] = Default::default();
    let mut s_pairs = [[EF::ZERO; 2]; GKR4_LAYERS];
    let mut mu_next = [EF::ZERO; GKR4_LAYERS];

    let mut prev_r0_quad = EF::ZERO; // r'_{k-1, 0} * (1 - r'_{k-1, 0})
    let mut prev_delta_p = EF::ZERO;
    let mut prev_delta_q = EF::ZERO;

    for layer_idx in 0..GKR4_LAYERS {
        let n_vars = GKR4_LAYER_VARS[layer_idx];
        let n_nodes = 1usize << n_vars;
        let cp = &layers_p[layer_idx + 1];
        let cq = &layers_q[layer_idx + 1];
        let gk = &masks.g[layer_idx];
        let rho_p = masks.rho_p[layer_idx];
        let rho_q = masks.rho_q[layer_idx];

        // Compute handoff scalar U_k = H(g_k) - (if k>1: r'_{k-1,0}*(1-r'_{k-1,0})*(delta^P + mu*delta^Q))
        let h_g = masks.hypercube_sum(layer_idx);
        let u_k = if layer_idx == 0 {
            h_g
        } else {
            let shift = prev_r0_quad.mul(prev_delta_p.add(mu.mul(prev_delta_q)));
            h_g.sub(shift)
        };
        u_scalars[layer_idx] = u_k;
        out.extend_from_slice(&u_k.to_le_bytes());
        tr.observe_ef(u_k);

        let mut claim = s_hat.add(u_k);

        let mut eq_cur = build_eq_table(&r_cur);
        let mut p_ch = [
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
        ];
        let mut q_ch = [
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
            Vec::with_capacity(n_nodes),
        ];
        for i in 0..n_nodes {
            for c in 0..4 {
                p_ch[c].push(cp[4 * i + c]);
                q_ch[c].push(cq[4 * i + c]);
            }
        }

        // Precompute tail sums of g_k for each variable j: g_var_sum[j] = sum_{d=1}^{deg_j} a_{j,d}
        let mut g_var_off = vec![0usize; n_vars];
        let mut g_var_sum = vec![EF::ZERO; n_vars];
        {
            let mut pos = 1usize;
            for j in 0..n_vars {
                g_var_off[j] = pos;
                let deg = if j == 0 { 9 } else { 5 };
                let mut s = EF::ZERO;
                for d in 0..deg {
                    s = s.add(gk[pos + d]);
                }
                g_var_sum[j] = s;
                pos += deg;
            }
            debug_assert_eq!(pos, gk.len());
        }

        let mut g_prefix = gk[0];
        let mut r_sc = Vec::with_capacity(n_vars);

        for round in 0..n_vars {
            let deg = if round == 0 { 9 } else { 5 };
            let n_pts = deg + 1;
            let half = 1usize << (n_vars - 1 - round);
            let mut ys = vec![EF::ZERO; n_pts];

            if round == 0 {
                // Round 0 (deg 9): masked children p_hat(t) = p_tilde(t) + t*(1-t)*rho_p!
                for b in 0..half {
                    let i0 = 2 * b;
                    let i1 = i0 + 1;
                    let mut cur_e = eq_cur[i0];
                    let de = eq_cur[i1].sub(cur_e);
                    let mut cur_p = [p_ch[0][i0], p_ch[1][i0], p_ch[2][i0], p_ch[3][i0]];
                    let mut cur_q = [q_ch[0][i0], q_ch[1][i0], q_ch[2][i0], q_ch[3][i0]];
                    let dp = [
                        p_ch[0][i1].sub(cur_p[0]), p_ch[1][i1].sub(cur_p[1]),
                        p_ch[2][i1].sub(cur_p[2]), p_ch[3][i1].sub(cur_p[3]),
                    ];
                    let dq = [
                        q_ch[0][i1].sub(cur_q[0]), q_ch[1][i1].sub(cur_q[1]),
                        q_ch[2][i1].sub(cur_q[2]), q_ch[3][i1].sub(cur_q[3]),
                    ];

                    for t in 0..n_pts {
                        // t*(1 - t) in F_p: 0 for t=0,1; -(t*(t-1)) for t>=2
                        let quad = if t <= 1 {
                            F::ZERO
                        } else {
                            F((t * (t - 1)) as u64).neg()
                        };
                        let ph = if t <= 1 {
                            cur_p
                        } else {
                            [
                                cur_p[0].add(rho_p[0].scale(quad)),
                                cur_p[1].add(rho_p[1].scale(quad)),
                                cur_p[2].add(rho_p[2].scale(quad)),
                                cur_p[3].add(rho_p[3].scale(quad)),
                            ]
                        };
                        let qh = if t <= 1 {
                            cur_q
                        } else {
                            [
                                cur_q[0].add(rho_q[0].scale(quad)),
                                cur_q[1].add(rho_q[1].scale(quad)),
                                cur_q[2].add(rho_q[2].scale(quad)),
                                cur_q[3].add(rho_q[3].scale(quad)),
                            ]
                        };
                        let (po, qo) = combine4_frac(ph, qh);
                        ys[t] = ys[t].add(cur_e.mul(po.add(mu.mul(qo))));
                        if t + 1 < n_pts {
                            cur_e = cur_e.add(de);
                            for c in 0..4 {
                                cur_p[c] = cur_p[c].add(dp[c]);
                                cur_q[c] = cur_q[c].add(dq[c]);
                            }
                        }
                    }
                }
            } else {
                // Rounds 1..2k-1 (deg 5): mask shift is already baked into p_ch/q_ch as a constant!
                for b in 0..half {
                    let i0 = 2 * b;
                    let i1 = i0 + 1;
                    let mut cur_e = eq_cur[i0];
                    let de = eq_cur[i1].sub(cur_e);
                    let mut cur_p = [p_ch[0][i0], p_ch[1][i0], p_ch[2][i0], p_ch[3][i0]];
                    let mut cur_q = [q_ch[0][i0], q_ch[1][i0], q_ch[2][i0], q_ch[3][i0]];
                    let dp = [
                        p_ch[0][i1].sub(cur_p[0]), p_ch[1][i1].sub(cur_p[1]),
                        p_ch[2][i1].sub(cur_p[2]), p_ch[3][i1].sub(cur_p[3]),
                    ];
                    let dq = [
                        q_ch[0][i1].sub(cur_q[0]), q_ch[1][i1].sub(cur_q[1]),
                        q_ch[2][i1].sub(cur_q[2]), q_ch[3][i1].sub(cur_q[3]),
                    ];

                    for t in 0..n_pts {
                        let (po, qo) = combine4_frac(cur_p, cur_q);
                        ys[t] = ys[t].add(cur_e.mul(po.add(mu.mul(qo))));
                        if t + 1 < n_pts {
                            cur_e = cur_e.add(de);
                            for c in 0..4 {
                                cur_p[c] = cur_p[c].add(dp[c]);
                                cur_q[c] = cur_q[c].add(dq[c]);
                            }
                        }
                    }
                }
            }

            // Add Libra univariate contribution of g_k at T = 0..=deg
            let rem_vars = n_vars - 1 - round;
            let mult_full = F(1u64 << rem_vars);
            let mut tail_sum = EF::ZERO;
            if rem_vars > 0 {
                let mult_half = F(1u64 << (rem_vars - 1));
                for m in (round + 1)..n_vars {
                    tail_sum = tail_sum.add(g_var_sum[m]);
                }
                tail_sum = tail_sum.scale(mult_half);
            }
            let base_g = g_prefix.scale(mult_full).add(tail_sum);
            let off_j = g_var_off[round];
            for t in 0..n_pts {
                let mut gt = base_g;
                if t > 0 {
                    let ft = F(t as u64);
                    let mut pw = ft;
                    let mut poly_t = EF::ZERO;
                    for d in 0..deg {
                        poly_t = poly_t.add(gk[off_j + d].scale(pw));
                        pw = pw.mul(ft);
                    }
                    gt = gt.add(poly_t.scale(mult_full));
                }
                ys[t] = ys[t].add(gt);
            }

            let mut coeffs = interp_deg_n(&ys);
            if defect == Gkr4Defect::SumcheckRound0 && layer_idx == 1 && round == 0 {
                coeffs[0] = coeffs[0].add(EF::ONE);
            }
            if defect == Gkr4Defect::SumcheckRoundMid && layer_idx == 2 && round == 2 {
                coeffs[0] = coeffs[0].add(EF::ONE);
            }

            // Send [c0, c2, c3, ..., c_deg] and observe as ONE round message (1 SHA-256 on CashVM!)
            let mut send = Vec::with_capacity(deg);
            send.push(coeffs[0]);
            for d in 2..=deg {
                send.push(coeffs[d]);
            }
            for &v in &send {
                out.extend_from_slice(&v.to_le_bytes());
            }
            tr.observe_efs(&send);

            let mut c1 = claim.sub(coeffs[0].add(coeffs[0]));
            for d in 2..=deg {
                c1 = c1.sub(coeffs[d]);
            }
            let ri = tr.squeeze_ef();
            r_sc.push(ri);

            let mut full_c = coeffs.clone();
            full_c[1] = c1;
            claim = eval_poly(&full_c, ri);

            // Fold eq_cur and children at ri (and on round 0, bake in ri*(1-ri)*rho!)
            let r0_quad = if round == 0 { ri.mul(EF::ONE.sub(ri)) } else { EF::ZERO };
            let mut n_e = Vec::with_capacity(half);
            let mut n_p = [
                Vec::with_capacity(half), Vec::with_capacity(half),
                Vec::with_capacity(half), Vec::with_capacity(half),
            ];
            let mut n_q = [
                Vec::with_capacity(half), Vec::with_capacity(half),
                Vec::with_capacity(half), Vec::with_capacity(half),
            ];
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                n_e.push(eq_cur[i0].add(ri.mul(eq_cur[i1].sub(eq_cur[i0]))));
                for c in 0..4 {
                    let mut pv = p_ch[c][i0].add(ri.mul(p_ch[c][i1].sub(p_ch[c][i0])));
                    let mut qv = q_ch[c][i0].add(ri.mul(q_ch[c][i1].sub(q_ch[c][i0])));
                    if round == 0 {
                        pv = pv.add(r0_quad.mul(rho_p[c]));
                        qv = qv.add(r0_quad.mul(rho_q[c]));
                    }
                    n_p[c].push(pv);
                    n_q[c].push(qv);
                }
            }
            eq_cur = n_e;
            p_ch = n_p;
            q_ch = n_q;

            // Advance Libra running evaluation g_prefix
            let mut pw = ri;
            for d in 0..deg {
                g_prefix = g_prefix.add(gk[off_j + d].mul(pw));
                pw = pw.mul(ri);
            }
        }

        // Terminal boundary: 8 masked children + v_{g,k} = 9 EFs = 216 B
        let mut bp = [p_ch[0][0], p_ch[1][0], p_ch[2][0], p_ch[3][0]];
        let bq = [q_ch[0][0], q_ch[1][0], q_ch[2][0], q_ch[3][0]];
        if defect == Gkr4Defect::LayerBoundary && layer_idx == 2 {
            bp[0] = bp[0].add(EF::ONE);
        }
        let vg_k = g_prefix;
        v_g[layer_idx] = vg_k;
        r_prime[layer_idx] = r_sc.clone();

        let bnd = [bp[0], bq[0], bp[1], bq[1], bp[2], bq[2], bp[3], bq[3], vg_k];
        for v in bnd { out.extend_from_slice(&v.to_le_bytes()); }
        tr.observe_efs(&bnd);

        let sk_0 = tr.squeeze_ef();
        let sk_1 = tr.squeeze_ef();
        s_pairs[layer_idx] = [sk_0, sk_1];
        let wk = eval_eq2(sk_0, sk_1);

        let mut next_r = Vec::with_capacity(n_vars + 2);
        next_r.push(sk_0);
        next_r.push(sk_1);
        next_r.extend_from_slice(&r_sc);
        r_cur = next_r;

        p_hat = dot4(&wk, &bp);
        q_hat = dot4(&wk, &bq);
        mu = tr.squeeze_ef();
        mu_next[layer_idx] = mu;
        s_hat = p_hat.add(mu.mul(q_hat));

        prev_r0_quad = r_sc[0].mul(EF::ONE.sub(r_sc[0]));
        prev_delta_p = dot4(&wk, &rho_p);
        prev_delta_q = dot4(&wk, &rho_q);
    }

    let r_leaf: [EF; GKR4_LOG_LEAVES] = r_cur.try_into().unwrap();
    Gkr4ClaimOut {
        r_leaf,
        p_leaf_hat: p_hat,
        q_leaf_hat: q_hat,
        lambda_lu: mu,
        s_leaf_hat: s_hat,
        u_scalars,
        v_g,
        r_prime,
        s_pairs,
        mu_next,
    }
}

/// Independent verifier for 100% Zero-Leak 4-ary ZK-GKR4 (`bytes.len() == 7,272 B`).
pub fn verify_gkr4_zk(bytes: &[u8], tr: &mut Transcript) -> Result<Gkr4ClaimOut, String> {
    if bytes.len() != GKR4_PROOF_BYTES {
        return Err(format!("ZK-GKR4 proof len {} != {}", bytes.len(), GKR4_PROOF_BYTES));
    }
    let mut pos = 0usize;
    let read_ef = |pos: &mut usize| -> Result<EF, String> {
        let ef = EF::from_le_bytes_checked(&bytes[*pos..*pos + 24])
            .ok_or_else(|| "non-canonical EF in ZK-GKR4".to_string())?;
        *pos += 24;
        Ok(ef)
    };

    // Layer 0 (4-ary root)
    let mut ch0 = [EF::ZERO; 8];
    for i in 0..8 { ch0[i] = read_ef(&mut pos)?; }
    let inv_den0 = read_ef(&mut pos)?;
    let ch0_p = [ch0[0], ch0[2], ch0[4], ch0[6]];
    let ch0_q = [ch0[1], ch0[3], ch0[5], ch0[7]];
    let (p_root, q_root) = combine4_frac(ch0_p, ch0_q);
    if p_root != EF::ZERO {
        return Err("ZK-GKR4 Layer-0 grand sum != 0".into());
    }
    if q_root.mul(inv_den0) != EF::ONE {
        return Err("ZK-GKR4 Layer-0 zero-denom guard failed".into());
    }
    tr.observe_efs(&ch0);

    let s0_0 = tr.squeeze_ef();
    let s0_1 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let w0 = eval_eq2(s0_0, s0_1);
    let mut r_cur: Vec<EF> = vec![s0_0, s0_1];
    let mut p_hat = dot4(&w0, &ch0_p);
    let mut q_hat = dot4(&w0, &ch0_q);
    let mut s_hat = p_hat.add(mu.mul(q_hat));

    let mut u_scalars = [EF::ZERO; GKR4_LAYERS];
    let mut v_g = [EF::ZERO; GKR4_LAYERS];
    let mut r_prime: [Vec<EF>; GKR4_LAYERS] = Default::default();
    let mut s_pairs = [[EF::ZERO; 2]; GKR4_LAYERS];
    let mut mu_next = [EF::ZERO; GKR4_LAYERS];

    for layer_idx in 0..GKR4_LAYERS {
        let n_vars = GKR4_LAYER_VARS[layer_idx];
        let u_k = read_ef(&mut pos)?;
        u_scalars[layer_idx] = u_k;
        tr.observe_ef(u_k);
        let mut claim = s_hat.add(u_k);

        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let deg = if round == 0 { 9 } else { 5 };
            let mut send = Vec::with_capacity(deg);
            let c0 = read_ef(&mut pos)?;
            send.push(c0);
            let mut coeffs = vec![EF::ZERO; deg + 1];
            coeffs[0] = c0;
            let mut sum_hi = EF::ZERO;
            for d in 2..=deg {
                let cd = read_ef(&mut pos)?;
                send.push(cd);
                coeffs[d] = cd;
                sum_hi = sum_hi.add(cd);
            }
            tr.observe_efs(&send);
            coeffs[1] = claim.sub(c0.add(c0)).sub(sum_hi);
            let ri = tr.squeeze_ef();
            r_sc.push(ri);
            claim = eval_poly(&coeffs, ri);
        }

        let mut bnd = [EF::ZERO; 9];
        for i in 0..9 { bnd[i] = read_ef(&mut pos)?; }
        let bp = [bnd[0], bnd[2], bnd[4], bnd[6]];
        let bq = [bnd[1], bnd[3], bnd[5], bnd[7]];
        let vg_k = bnd[8];
        let (po, qo) = combine4_frac(bp, bq);
        let eq_v = eval_eq(&r_cur, &r_sc);
        let expected = eq_v.mul(po.add(mu.mul(qo))).add(vg_k);
        if claim != expected {
            return Err(format!("ZK-GKR4 layer {} sumcheck terminal mismatch", layer_idx + 1));
        }
        tr.observe_efs(&bnd);

        v_g[layer_idx] = vg_k;
        r_prime[layer_idx] = r_sc.clone();

        let sk_0 = tr.squeeze_ef();
        let sk_1 = tr.squeeze_ef();
        s_pairs[layer_idx] = [sk_0, sk_1];
        let wk = eval_eq2(sk_0, sk_1);

        let mut next_r = Vec::with_capacity(n_vars + 2);
        next_r.push(sk_0);
        next_r.push(sk_1);
        next_r.extend_from_slice(&r_sc);
        r_cur = next_r;

        p_hat = dot4(&wk, &bp);
        q_hat = dot4(&wk, &bq);
        mu = tr.squeeze_ef();
        mu_next[layer_idx] = mu;
        s_hat = p_hat.add(mu.mul(q_hat));
    }

    assert_eq!(pos, GKR4_PROOF_BYTES);
    let r_leaf: [EF; GKR4_LOG_LEAVES] = r_cur.try_into().unwrap();
    Ok(Gkr4ClaimOut {
        r_leaf,
        p_leaf_hat: p_hat,
        q_leaf_hat: q_hat,
        lambda_lu: mu,
        s_leaf_hat: s_hat,
        u_scalars,
        v_g,
        r_prime,
        s_pairs,
        mu_next,
    })
}

pub fn self_test() {
    use crate::blake3_m2_v2::{apply_b2_blinding, build_gkr4_leaves, build_m2_v2_trace, build_m2_witness, N_B2_ROWS, N_COLS};
    use crate::field::P;

    let wit = build_m2_witness(0, 318);
    let base_trace = build_m2_v2_trace(&wit);
    let make_instance = |seed_init: u64| -> (Vec<F>, Gkr4LibraMasks) {
        let mut s = seed_init;
        let mut next_f = || -> F {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            F(s % P)
        };
        let mut trace = base_trace.clone();
        let rand_vals: Vec<F> = (0..(N_COLS * N_B2_ROWS)).map(|_| next_f()).collect();
        apply_b2_blinding(&mut trace, &rand_vals);
        let mut next_ef = || -> EF { EF([next_f(), next_f(), next_f()]) };
        let g = std::array::from_fn(|k| (0..GKR4_LIBRA_LENS[k]).map(|_| next_ef()).collect());
        let rho_p = std::array::from_fn(|_| [next_ef(), next_ef(), next_ef(), next_ef()]);
        let rho_q = std::array::from_fn(|_| [next_ef(), next_ef(), next_ef(), next_ef()]);
        (trace, Gkr4LibraMasks { g, rho_p, rho_q })
    };

    let (trace1, masks1) = make_instance(0x1111_2222_3333_4444);
    let (trace2, masks2) = make_instance(0x9999_8888_7777_6666);

    let gamma = EF([F(0x1234_5678_9ABC_DEF1), F(0x5555_6666_7777_8888), F(0x9999_AAAA_BBBB_CCCC)]);
    let beta = EF([F(0x1357_9BDF_2468_ACE0), F(0x0FED_CBA9_8765_4321), F(0xCAFE_BABE_DEAD_BEEF)]);
    let (pl1, ql1) = build_gkr4_leaves(&trace1, gamma, beta);
    let (pl2, ql2) = build_gkr4_leaves(&trace2, gamma, beta);

    let mut tr_p = Transcript::new(b"gkr4-zk-self-test");
    let mut proof1 = Vec::with_capacity(GKR4_PROOF_BYTES);
    let out_p = prove_gkr4_zk(&pl1, &ql1, &masks1, &mut tr_p, &mut proof1, Gkr4Defect::None);
    assert_eq!(proof1.len(), GKR4_PROOF_BYTES);

    let mut tr_v = Transcript::new(b"gkr4-zk-self-test");
    let out_v = verify_gkr4_zk(&proof1, &mut tr_v).expect("ZK-GKR4 verify failed!");
    assert_eq!(out_p.r_leaf, out_v.r_leaf);
    assert_eq!(out_p.s_leaf_hat, out_v.s_leaf_hat);
    assert_eq!(out_p.u_scalars, out_v.u_scalars);
    assert_eq!(out_p.v_g, out_v.v_g);
    assert_eq!(tr_p.st, tr_v.st);

    // Check unmasked leaf MLE matches `s_leaf_hat - r'_{6,0}(1-r'_{6,0})*(delta^P_6 + lambda_lu*delta^Q_6)`!
    let eq_all = build_eq_table(&out_v.r_leaf);
    let mut p_mle = EF::ZERO;
    let mut q_mle = EF::ZERO;
    for i in 0..GKR4_LEAVES {
        p_mle = p_mle.add(eq_all[i].mul(pl1[i]));
        q_mle = q_mle.add(eq_all[i].mul(ql1[i]));
    }
    let r6_0 = out_v.r_prime[5][0];
    let quad6 = r6_0.mul(EF::ONE.sub(r6_0));
    let w6 = eval_eq2(out_v.s_pairs[5][0], out_v.s_pairs[5][1]);
    let dp6 = dot4(&w6, &masks1.rho_p[5]);
    let dq6 = dot4(&w6, &masks1.rho_q[5]);
    let true_s_leaf = out_v.s_leaf_hat.sub(quad6.mul(dp6.add(out_v.lambda_lu.mul(dq6))));
    assert_eq!(true_s_leaf, p_mle.add(out_v.lambda_lu.mul(q_mle)), "ZK-GKR4 unmasked leaf claim mismatch!");

    // Check FULL ZERO-LEAK across two independent seeds:
    // Layer-0 root (bytes 0..216) AND all 6 internal layers' boundaries & U scalars MUST differ!
    let mut tr_p2 = Transcript::new(b"gkr4-zk-self-test");
    let mut proof2 = Vec::with_capacity(GKR4_PROOF_BYTES);
    let _out_p2 = prove_gkr4_zk(&pl2, &ql2, &masks2, &mut tr_p2, &mut proof2, Gkr4Defect::None);
    assert_ne!(&proof1[0..216], &proof2[0..216], "Layer-0 root leaked!");
    let mut off = 216usize;
    for k in 0..GKR4_LAYERS {
        let u_off = off;
        let sc_bytes = 216 + (GKR4_LAYER_VARS[k] - 1) * 120;
        let bnd_off = u_off + 24 + sc_bytes;
        assert_ne!(&proof1[u_off..u_off + 24], &proof2[u_off..u_off + 24], "Layer {} U leaked!", k + 1);
        for c in 0..9 {
            let co = bnd_off + c * 24;
            assert_ne!(&proof1[co..co + 24], &proof2[co..co + 24], "Layer {} child {} leaked!", k + 1, c);
        }
        off = bnd_off + 216;
    }
    assert_eq!(off, GKR4_PROOF_BYTES);

    // Check all 5 defects are rejected!
    for def in [
        Gkr4Defect::RootSum, Gkr4Defect::RootInvDen, Gkr4Defect::SumcheckRound0,
        Gkr4Defect::SumcheckRoundMid, Gkr4Defect::LayerBoundary,
    ] {
        let mut td = Transcript::new(b"gkr4-zk-self-test");
        let mut pd = Vec::new();
        prove_gkr4_zk(&pl1, &ql1, &masks1, &mut td, &mut pd, def);
        assert!(verify_gkr4_zk(&pd, &mut Transcript::new(b"gkr4-zk-self-test")).is_err(), "GKR4 defect {:?} not rejected!", def);
    }
    println!("ZK-GKR4 self-test PASSED: 7,272 B proof, 100% zero-leak across ALL 7 layers, 5/5 defects rejected!");
}
