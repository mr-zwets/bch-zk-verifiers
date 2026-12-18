#![allow(dead_code)]
//! Generalized 1-Phase GKR-LogUp ([PH23], ePrint 2023/1284) Prover & Verifier over Goldilocks^3
//! driven by the `DM-GL20` Fiat-Shamir transcript (`Gl20Transcript`).
//!
//! For depth `d` (`2^d` leaves = `N_ROWS` rows × `16` leaf groups, `leaf_idx = (row << 4) | group`):
//!   - Layer 0 (0 sumcheck rounds): prover sends `(pL, qL, pR, qR)` = layer 1 children.
//!     Verifier checks `pL*qR + pR*qL == 0` AND `qL*qR != 0` (proving grand sum == 0 & ALL denominators nonzero!).
//!   - Layers `k = 1..d-1` (`k`-round deg-3 sumcheck + 4-EF boundary):
//!     Reduces `claim_k = P_k(r_k) + mu_k * Q_k(r_k)` to `(pL, qL, pR, qR)` at `r'_k`, checks
//!     `sc_claim == eq(r_k, r'_k) * (pL*qR + pR*qL + mu_k * qL*qR)`, absorbs `(pL, qL, pR, qR)`,
//!     squeezes `(alpha_k, mu_{k+1})`, sets `r_{k+1} = [alpha_k, r'_k[0..k]]`,
//!     `P_{k+1}(r_{k+1}) = (1 - alpha_k)*pL + alpha_k*pR`, `Q_{k+1}(r_{k+1}) = (1 - alpha_k)*qL + alpha_k*qR`.

use crate::dm_gl20::Gl20Transcript;
use crate::field::{EF, F, INV_2};

const INV_6: u64 = 0xD555_5554_8000_0001; // 6^{-1} mod P

#[inline]
pub const fn gkr_total_rounds(depth: usize) -> usize {
    depth * (depth - 1) / 2
}

#[inline]
pub const fn gkr_proof_bytes(depth: usize) -> usize {
    gkr_total_rounds(depth) * 72 + depth * 96
}

#[inline(always)]
fn interp_deg3(y0: EF, y1: EF, y2: EF, y3: EF) -> [EF; 4] {
    let d1_0 = y1.sub(y0);
    let d1_1 = y2.sub(y1);
    let d1_2 = y3.sub(y2);
    let d2_0 = d1_1.sub(d1_0);
    let d2_1 = d1_2.sub(d1_1);
    let d3_0 = d2_1.sub(d2_0);

    let c0 = y0;
    let c3 = d3_0.scale(F(INV_6));
    let c2 = d2_0.scale(F(INV_2)).sub(c3.scale(F(3)));
    let c1 = d1_0.sub(c2).sub(c3);
    [c0, c1, c2, c3]
}

#[inline(always)]
fn eval_deg3(c: &[EF; 4], x: EF) -> EF {
    c[3].mul(x).add(c[2]).mul(x).add(c[1]).mul(x).add(c[0])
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

#[derive(Clone, Debug)]
pub struct GkrClaimOut {
    pub r_leaf: Vec<EF>, // length = depth: [r_group[0..4], r_row_lu[0..log_rows]]
    pub p_leaf: EF,
    pub q_leaf: EF,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GkrDefect {
    None,
    SumcheckRound,
    LayerBoundary,
}

/// Prove 1-Phase GKR-LogUp (`sum_i p_leaves[i] / q_leaves[i] == 0`), appending exact
/// `gkr_proof_bytes(depth)` bytes to `out` and advancing `tr` in lockstep.
pub fn prove_gkr_logup(
    depth: usize,
    p_leaves: &[EF],
    q_leaves: &[EF],
    tr: &mut Gl20Transcript,
    out: &mut Vec<u8>,
    defect: GkrDefect,
) -> GkrClaimOut {
    let n_leaves = 1usize << depth;
    assert_eq!(p_leaves.len(), n_leaves);
    assert_eq!(q_leaves.len(), n_leaves);

    // Build all layers bottom-up: layers_p[d] has length 2^d
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); depth + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); depth + 1];
    layers_p[depth] = p_leaves.to_vec();
    layers_q[depth] = q_leaves.to_vec();

    for k in (0..depth).rev() {
        let len = 1usize << k;
        let mut lp = vec![EF::ZERO; len];
        let mut lq = vec![EF::ZERO; len];
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];
        for i in 0..len {
            let pl = cp[2 * i];
            let pr = cp[2 * i + 1];
            let ql = cq[2 * i];
            let qr = cq[2 * i + 1];
            lp[i] = pl.mul(qr).add(pr.mul(ql));
            lq[i] = ql.mul(qr);
        }
        layers_p[k] = lp;
        layers_q[k] = lq;
    }

    // Layer 0 (0 sumcheck rounds): emit (pL, qL, pR, qR) = layer 1 children
    let mut pl = layers_p[1][0];
    let ql = layers_q[1][0];
    let pr = layers_p[1][1];
    let qr = layers_q[1][1];
    if defect == GkrDefect::LayerBoundary {
        pl = pl.add(EF::ONE);
    }
    for v in [pl, ql, pr, qr] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    tr.absorb_efs(&[pl, ql, pr, qr]);

    let alpha0 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let mut r_cur: Vec<EF> = vec![alpha0];
    let mut p_cur = EF::ONE.sub(alpha0).mul(pl).add(alpha0.mul(pr));
    let mut q_cur = EF::ONE.sub(alpha0).mul(ql).add(alpha0.mul(qr));
    let mut claim = p_cur.add(mu.mul(q_cur));

    // Layers k = 1 .. depth-1 (each runs a k-round deg-3 sumcheck + 4-EF boundary)
    for k in 1..depth {
        let n = 1usize << k;
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];

        let mut eq_cur = build_eq_table(&r_cur);
        let mut pl_cur = Vec::with_capacity(n);
        let mut pr_cur = Vec::with_capacity(n);
        let mut ql_cur = Vec::with_capacity(n);
        let mut qr_cur = Vec::with_capacity(n);
        for i in 0..n {
            pl_cur.push(cp[2 * i]);
            pr_cur.push(cp[2 * i + 1]);
            ql_cur.push(cq[2 * i]);
            qr_cur.push(cq[2 * i + 1]);
        }

        let mut r_next_tail = Vec::with_capacity(k);
        for round in 0..k {
            let half = 1usize << (k - 1 - round);
            let mut y0 = EF::ZERO;
            let mut y1 = EF::ZERO;
            let mut y2 = EF::ZERO;
            let mut y3 = EF::ZERO;

            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let e0 = eq_cur[i0]; let e1 = eq_cur[i1]; let de = e1.sub(e0);
                let a0 = pl_cur[i0]; let a1 = pl_cur[i1]; let da = a1.sub(a0);
                let b0 = pr_cur[i0]; let b1 = pr_cur[i1]; let db = b1.sub(b0);
                let c0 = ql_cur[i0]; let c1 = ql_cur[i1]; let dc = c1.sub(c0);
                let d0 = qr_cur[i0]; let d1 = qr_cur[i1]; let dd = d1.sub(d0);

                // T = 0
                let f0 = a0.mul(d0).add(b0.mul(c0)).add(mu.mul(c0.mul(d0)));
                y0 = y0.add(e0.mul(f0));
                // T = 1
                let f1 = a1.mul(d1).add(b1.mul(c1)).add(mu.mul(c1.mul(d1)));
                y1 = y1.add(e1.mul(f1));
                // T = 2
                let e2 = e1.add(de);
                let a2 = a1.add(da);
                let b2 = b1.add(db);
                let c2 = c1.add(dc);
                let d2 = d1.add(dd);
                let f2 = a2.mul(d2).add(b2.mul(c2)).add(mu.mul(c2.mul(d2)));
                y2 = y2.add(e2.mul(f2));
                // T = 3
                let e3 = e2.add(de);
                let a3 = a2.add(da);
                let b3 = b2.add(db);
                let c3 = c2.add(dc);
                let d3 = d2.add(dd);
                let f3 = a3.mul(d3).add(b3.mul(c3)).add(mu.mul(c3.mul(d3)));
                y3 = y3.add(e3.mul(f3));
            }

            let mut coeffs = interp_deg3(y0, y1, y2, y3);
            if defect == GkrDefect::SumcheckRound && k == 3 && round == 0 {
                coeffs[0] = coeffs[0].add(EF::ONE);
            }
            let send = [coeffs[0], coeffs[2], coeffs[3]];
            for v in send {
                out.extend_from_slice(&v.to_le_bytes());
            }
            tr.absorb_efs(&send);

            let c1 = claim.sub(send[0].add(send[0])).sub(send[1]).sub(send[2]);
            let ri = tr.squeeze_ef();
            r_next_tail.push(ri);
            claim = eval_deg3(&[send[0], c1, send[1], send[2]], ri);

            let mut ne = Vec::with_capacity(half);
            let mut npl = Vec::with_capacity(half);
            let mut npr = Vec::with_capacity(half);
            let mut nql = Vec::with_capacity(half);
            let mut nqr = Vec::with_capacity(half);
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                ne.push(eq_cur[i0].add(ri.mul(eq_cur[i1].sub(eq_cur[i0]))));
                npl.push(pl_cur[i0].add(ri.mul(pl_cur[i1].sub(pl_cur[i0]))));
                npr.push(pr_cur[i0].add(ri.mul(pr_cur[i1].sub(pr_cur[i0]))));
                nql.push(ql_cur[i0].add(ri.mul(ql_cur[i1].sub(ql_cur[i0]))));
                nqr.push(qr_cur[i0].add(ri.mul(qr_cur[i1].sub(qr_cur[i0]))));
            }
            eq_cur = ne;
            pl_cur = npl;
            pr_cur = npr;
            ql_cur = nql;
            qr_cur = nqr;
        }

        let pl_v = pl_cur[0];
        let ql_v = ql_cur[0];
        let pr_v = pr_cur[0];
        let qr_v = qr_cur[0];
        for v in [pl_v, ql_v, pr_v, qr_v] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        tr.absorb_efs(&[pl_v, ql_v, pr_v, qr_v]);

        let alpha_k = tr.squeeze_ef();
        let mut next_r = Vec::with_capacity(k + 1);
        next_r.push(alpha_k);
        next_r.extend_from_slice(&r_next_tail);
        r_cur = next_r;

        p_cur = EF::ONE.sub(alpha_k).mul(pl_v).add(alpha_k.mul(pr_v));
        q_cur = EF::ONE.sub(alpha_k).mul(ql_v).add(alpha_k.mul(qr_v));
        if k + 1 < depth {
            mu = tr.squeeze_ef();
            claim = p_cur.add(mu.mul(q_cur));
        }
    }

    GkrClaimOut { r_leaf: r_cur, p_leaf: p_cur, q_leaf: q_cur }
}

/// Independent verifier for 1-Phase GKR-LogUp (`bytes` must be exact `gkr_proof_bytes(depth)`).
pub fn verify_gkr_logup(
    depth: usize,
    bytes: &[u8],
    tr: &mut Gl20Transcript,
) -> Result<GkrClaimOut, String> {
    let expected_len = gkr_proof_bytes(depth);
    if bytes.len() != expected_len {
        return Err(format!("GKR proof len {} != {}", bytes.len(), expected_len));
    }
    let mut pos = 0usize;
    let read_ef = |pos: &mut usize| -> Result<EF, String> {
        let ef = EF::from_le_bytes_checked(&bytes[*pos..*pos + 24])
            .ok_or_else(|| "non-canonical EF in GKR".to_string())?;
        *pos += 24;
        Ok(ef)
    };

    // Layer 0 (0 sumcheck rounds): check pL*qR + pR*qL == 0 AND qL*qR != 0
    let pl0 = read_ef(&mut pos)?;
    let ql0 = read_ef(&mut pos)?;
    let pr0 = read_ef(&mut pos)?;
    let qr0 = read_ef(&mut pos)?;
    let num0 = pl0.mul(qr0).add(pr0.mul(ql0));
    let den0 = ql0.mul(qr0);
    if num0 != EF::ZERO {
        return Err("GKR layer 0 LogUp sum != 0".into());
    }
    if den0 == EF::ZERO {
        return Err("GKR layer 0 denominator == 0".into());
    }
    tr.absorb_efs(&[pl0, ql0, pr0, qr0]);

    let alpha0 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let mut r_cur: Vec<EF> = vec![alpha0];
    let mut p_cur = EF::ONE.sub(alpha0).mul(pl0).add(alpha0.mul(pr0));
    let mut q_cur = EF::ONE.sub(alpha0).mul(ql0).add(alpha0.mul(qr0));
    let mut claim = p_cur.add(mu.mul(q_cur));

    for k in 1..depth {
        let mut r_tail = Vec::with_capacity(k);
        for _round in 0..k {
            let c0 = read_ef(&mut pos)?;
            let c2 = read_ef(&mut pos)?;
            let c3 = read_ef(&mut pos)?;
            tr.absorb_efs(&[c0, c2, c3]);
            let c1 = claim.sub(c0.add(c0)).sub(c2).sub(c3);
            let ri = tr.squeeze_ef();
            r_tail.push(ri);
            claim = eval_deg3(&[c0, c1, c2, c3], ri);
        }

        let pl = read_ef(&mut pos)?;
        let ql = read_ef(&mut pos)?;
        let pr = read_ef(&mut pos)?;
        let qr = read_ef(&mut pos)?;
        let eq_v = eval_eq(&r_cur, &r_tail);
        let expected = eq_v.mul(pl.mul(qr).add(pr.mul(ql)).add(mu.mul(ql.mul(qr))));
        if claim != expected {
            return Err(format!("GKR layer {} sumcheck terminal mismatch", k));
        }
        tr.absorb_efs(&[pl, ql, pr, qr]);

        let alpha_k = tr.squeeze_ef();
        let mut next_r = Vec::with_capacity(k + 1);
        next_r.push(alpha_k);
        next_r.extend_from_slice(&r_tail);
        r_cur = next_r;

        p_cur = EF::ONE.sub(alpha_k).mul(pl).add(alpha_k.mul(pr));
        q_cur = EF::ONE.sub(alpha_k).mul(ql).add(alpha_k.mul(qr));
        if k + 1 < depth {
            mu = tr.squeeze_ef();
            claim = p_cur.add(mu.mul(q_cur));
        }
    }

    assert_eq!(pos, expected_len);
    Ok(GkrClaimOut { r_leaf: r_cur, p_leaf: p_cur, q_leaf: q_cur })
}

pub fn self_test() {
    assert_eq!(F(6).mul(F(INV_6)), F::ONE, "INV_6 wrong!");
}
