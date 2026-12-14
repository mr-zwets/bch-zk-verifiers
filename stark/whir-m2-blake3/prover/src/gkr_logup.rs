#![allow(dead_code)]
//! 1-Phase GKR-LogUp ([PH23], ePrint 2023/1284) Prover & Verifier over Goldilocks^3.
//!
//! Depth d = 15 (2^15 = 32,768 leaves = 8,192 rows x 4 leaf groups, leaf idx = (row << 2) | group).
//!   - Layer 0 (0 sumcheck rounds): prover sends (pL, qL, pR, qR) = layer 1 children.
//!     Verifier checks pL*qR + pR*qL == 0 AND qL*qR != 0 (proving grand sum == 0 & ALL denominators nonzero!).
//!   - Layers k = 1..14 (k-round deg-3 sumcheck + 4-EF boundary):
//!     Reduces claim_k = P_k(r_k) + mu_k * Q_k(r_k) to (pL, qL, pR, qR) at r'_k, checks
//!     sc_claim == eq(r_k, r'_k) * (pL*qR + pR*qL + mu_k * qL*qR), absorbs (pL, qL, pR, qR),
//!     squeezes (alpha_k, mu_{k+1}), sets r_{k+1} = [alpha_k, r'_k[0..k]],
//!     P_{k+1}(r_{k+1}) = (1 - alpha_k)*pL + alpha_k*pR, Q_{k+1}(r_{k+1}) = (1 - alpha_k)*qL + alpha_k*qR.
//!   - Total proof size: 105 deg-3 sumcheck rounds * 72 B + 15 layers * 96 B = 9,000 B exact!

use crate::field::{EF, F, INV_2};
use crate::sha256::Transcript;

pub const GKR_DEPTH: usize = 15;
pub const GKR_LEAVES: usize = 1 << GKR_DEPTH; // 32,768
pub const GKR_TOTAL_ROUNDS: usize = GKR_DEPTH * (GKR_DEPTH - 1) / 2; // 105
pub const GKR_PROOF_BYTES: usize = GKR_TOTAL_ROUNDS * 72 + GKR_DEPTH * 96; // 9,000 B

const INV_6: u64 = 0xD555_5554_8000_0001; // 6^{-1} mod P (verified in self_test)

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

fn build_eq_table(r: &[EF]) -> Vec<EF> {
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
    pub r_leaf: [EF; GKR_DEPTH], // [r_group[0], r_group[1], r_row_lu[0..13]]
    pub p_leaf: EF,
    pub q_leaf: EF,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GkrDefect {
    None,
    SumcheckRound,
    LayerBoundary,
}

/// Prove 1-Phase GKR-LogUp (`sum_i p_leaves[i] / q_leaves[i] == 0`), appending 9,000 B to `out`
/// and advancing `tr` in lockstep. Returns `(r_leaf, p_leaf, q_leaf)`.
pub fn prove_gkr_logup(
    p_leaves: &[EF],
    q_leaves: &[EF],
    tr: &mut Transcript,
    out: &mut Vec<u8>,
    defect: GkrDefect,
) -> GkrClaimOut {
    assert_eq!(p_leaves.len(), GKR_LEAVES);
    assert_eq!(q_leaves.len(), GKR_LEAVES);

    // Build all layers bottom-up: layers_p[d] has length 2^d
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); GKR_DEPTH + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); GKR_DEPTH + 1];
    layers_p[GKR_DEPTH] = p_leaves.to_vec();
    layers_q[GKR_DEPTH] = q_leaves.to_vec();

    for k in (0..GKR_DEPTH).rev() {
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
    tr.observe_efs(&[pl, ql, pr, qr]);

    let alpha0 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let mut r_cur: Vec<EF> = vec![alpha0];
    let mut p_cur = EF::ONE.sub(alpha0).mul(pl).add(alpha0.mul(pr));
    let mut q_cur = EF::ONE.sub(alpha0).mul(ql).add(alpha0.mul(qr));
    let mut claim = p_cur.add(mu.mul(q_cur));

    // Layers k = 1 .. GKR_DEPTH-1 (each runs a k-round deg-3 sumcheck + 4-EF boundary)
    for k in 1..GKR_DEPTH {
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
            tr.observe_efs(&send);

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
        tr.observe_efs(&[pl_v, ql_v, pr_v, qr_v]);

        let alpha_k = tr.squeeze_ef();
        let mut next_r = Vec::with_capacity(k + 1);
        next_r.push(alpha_k);
        next_r.extend_from_slice(&r_next_tail);
        r_cur = next_r;

        p_cur = EF::ONE.sub(alpha_k).mul(pl_v).add(alpha_k.mul(pr_v));
        q_cur = EF::ONE.sub(alpha_k).mul(ql_v).add(alpha_k.mul(qr_v));
        if k + 1 < GKR_DEPTH {
            mu = tr.squeeze_ef();
            claim = p_cur.add(mu.mul(q_cur));
        }
    }

    let r_leaf: [EF; GKR_DEPTH] = r_cur.try_into().unwrap();
    GkrClaimOut { r_leaf, p_leaf: p_cur, q_leaf: q_cur }
}

/// Independent verifier for 1-Phase GKR-LogUp (`bytes` must be exact `GKR_PROOF_BYTES = 9,000 B`).
pub fn verify_gkr_logup(bytes: &[u8], tr: &mut Transcript) -> Result<GkrClaimOut, String> {
    if bytes.len() != GKR_PROOF_BYTES {
        return Err(format!("GKR proof len {} != {}", bytes.len(), GKR_PROOF_BYTES));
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
    tr.observe_efs(&[pl0, ql0, pr0, qr0]);

    let alpha0 = tr.squeeze_ef();
    let mut mu = tr.squeeze_ef();
    let mut r_cur: Vec<EF> = vec![alpha0];
    let mut p_cur = EF::ONE.sub(alpha0).mul(pl0).add(alpha0.mul(pr0));
    let mut q_cur = EF::ONE.sub(alpha0).mul(ql0).add(alpha0.mul(qr0));
    let mut claim = p_cur.add(mu.mul(q_cur));

    for k in 1..GKR_DEPTH {
        let mut r_tail = Vec::with_capacity(k);
        for _round in 0..k {
            let c0 = read_ef(&mut pos)?;
            let c2 = read_ef(&mut pos)?;
            let c3 = read_ef(&mut pos)?;
            tr.observe_efs(&[c0, c2, c3]);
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
        tr.observe_efs(&[pl, ql, pr, qr]);

        let alpha_k = tr.squeeze_ef();
        let mut next_r = Vec::with_capacity(k + 1);
        next_r.push(alpha_k);
        next_r.extend_from_slice(&r_tail);
        r_cur = next_r;

        p_cur = EF::ONE.sub(alpha_k).mul(pl).add(alpha_k.mul(pr));
        q_cur = EF::ONE.sub(alpha_k).mul(ql).add(alpha_k.mul(qr));
        if k + 1 < GKR_DEPTH {
            mu = tr.squeeze_ef();
            claim = p_cur.add(mu.mul(q_cur));
        }
    }

    assert_eq!(pos, GKR_PROOF_BYTES);
    let r_leaf: [EF; GKR_DEPTH] = r_cur.try_into().unwrap();
    Ok(GkrClaimOut { r_leaf, p_leaf: p_cur, q_leaf: q_cur })
}

pub fn self_test() {
    assert_eq!(F(6).mul(F(INV_6)), F::ONE, "INV_6 wrong!");
    use crate::blake3_m2::{apply_b2_blinding, build_gkr_leaves, build_m2_trace, build_m2_witness, N_COLS};
    use crate::field::P;

    let wit = build_m2_witness(0, 318);
    let mut trace = build_m2_trace(&wit);
    let mut rand_vals = vec![F::ZERO; N_COLS * 2048];
    let mut seed = 0x1234_5678_9ABC_DEF0u64;
    for v in rand_vals.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *v = F(seed % P);
    }
    apply_b2_blinding(&mut trace, &rand_vals);

    let gamma = EF([F(0x1111_2222_3333_4444), F(0x5555_6666_7777_8888), F(0x9999_AAAA_BBBB_CCCC)]);
    let beta = EF([F(0x1357_9BDF_2468_ACE0), F(0x0FED_CBA9_8765_4321), F(0xCAFE_BABE_DEAD_BEEF)]);
    let (p_leaves, q_leaves) = build_gkr_leaves(&trace, gamma, beta);

    let mut tr_p = Transcript::new(b"gkr-self-test");
    let mut proof = Vec::with_capacity(GKR_PROOF_BYTES);
    let out_p = prove_gkr_logup(&p_leaves, &q_leaves, &mut tr_p, &mut proof, GkrDefect::None);
    assert_eq!(proof.len(), GKR_PROOF_BYTES);

    let mut tr_v = Transcript::new(b"gkr-self-test");
    let out_v = verify_gkr_logup(&proof, &mut tr_v).expect("GKR verify failed!");
    assert_eq!(out_p.r_leaf, out_v.r_leaf);
    assert_eq!(out_p.p_leaf, out_v.p_leaf);
    assert_eq!(out_p.q_leaf, out_v.q_leaf);
    assert_eq!(tr_p.st, tr_v.st);

    // Check that out_v.p_leaf and out_v.q_leaf equal exact MLE(p_leaves)(r_leaf) & MLE(q_leaves)(r_leaf)!
    let eq_all = build_eq_table(&out_v.r_leaf);
    let mut p_mle = EF::ZERO;
    let mut q_mle = EF::ZERO;
    for i in 0..GKR_LEAVES {
        p_mle = p_mle.add(eq_all[i].mul(p_leaves[i]));
        q_mle = q_mle.add(eq_all[i].mul(q_leaves[i]));
    }
    assert_eq!(p_mle, out_v.p_leaf, "GKR P_leaf MLE mismatch!");
    assert_eq!(q_mle, out_v.q_leaf, "GKR Q_leaf MLE mismatch!");

    // Check defects are rejected
    let mut tr_d1 = Transcript::new(b"gkr-self-test");
    let mut p_d1 = Vec::new();
    prove_gkr_logup(&p_leaves, &q_leaves, &mut tr_d1, &mut p_d1, GkrDefect::SumcheckRound);
    assert!(verify_gkr_logup(&p_d1, &mut Transcript::new(b"gkr-self-test")).is_err());

    let mut tr_d2 = Transcript::new(b"gkr-self-test");
    let mut p_d2 = Vec::new();
    prove_gkr_logup(&p_leaves, &q_leaves, &mut tr_d2, &mut p_d2, GkrDefect::LayerBoundary);
    assert!(verify_gkr_logup(&p_d2, &mut Transcript::new(b"gkr-self-test")).is_err());
}
