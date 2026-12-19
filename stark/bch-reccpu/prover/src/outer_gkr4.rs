#![allow(dead_code)]
//! Exact SHA-256 `4-ary GKR-LogUp` Prover & Verifier (100% bit-exact with `onchain/lib/gkr4_cashvm.mjs`).
//!
//! Supports arbitrary `log_leaves >= 2`:
//! - `log_leaves = 15` (`32,768 = 2 × 4^7` leaves, binary root + 7 4-ary layers): **`7,344 B`** proof!
//! - `log_leaves = 14` (`16,384 = 4^7` leaves, 4-ary root + 6 4-ary layers): **`6,408 B`** proof!
//! - `log_leaves = 12` (`4,096 = 4^6` leaves, 4-ary root + 5 4-ary layers): **`4,584 B`** proof!
//!
//! Includes the exact 0-edit bridge to `reccpu_air.rs` / `reccpu_air_spec.mjs`:
//!   `gamma_air = beta_lu`, `beta_air = -(gamma_lu + 1)`, `lam_air = -lam_gkr`,
//!   `p_gkr[r] = -P_leaf(r)`, `q_gkr[r] = Q_leaf(r)`,
//!   Zerocheck leaf target = `-gkr_final_claim`!

use crate::field::{EF, F};
use crate::gkr4_logup::{build_eq_table, eval_eq};
use crate::sha256::{sha256, Transcript};

pub const OUTER_PUB_WORDS: usize = 16;
pub const OUTER_PUB_STMT_BYTES: usize = OUTER_PUB_WORDS * 8; // 128 B
pub const GKR4_CASHVM_TAG_PUB: F = F(4);

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct OuterGkr4Geom {
    pub log_leaves: usize,
    pub n_leaves: usize,
    pub root_is_4: bool,
    pub r0_len: usize,
    pub n_layers: usize,
    pub root_bytes: usize,
    pub total_sc_rounds: usize,
    pub proof_bytes: usize,
}

pub fn outer_gkr4_geom(log_leaves: usize) -> OuterGkr4Geom {
    assert!(log_leaves >= 2);
    let n_leaves = 1usize << log_leaves;
    let root_is_4 = (log_leaves % 2) == 0;
    let r0_len = if root_is_4 { 2 } else { 1 };
    let n_layers = (log_leaves - r0_len) / 2;
    let root_child_efs = if root_is_4 { 8 } else { 4 };
    let root_bytes = (root_child_efs + 1) * 24;
    let mut total_sc_rounds = 0usize;
    for idx in 0..n_layers {
        total_sc_rounds += r0_len + 2 * idx;
    }
    let sc_bytes = total_sc_rounds * 5 * 24;
    let child_bytes = n_layers * 8 * 24;
    OuterGkr4Geom {
        log_leaves,
        n_leaves,
        root_is_4,
        r0_len,
        n_layers,
        root_bytes,
        total_sc_rounds,
        proof_bytes: root_bytes + sc_bytes + child_bytes,
    }
}

/// Exact domain init matching `gkr4_cashvm.mjs::gkr4DomainInit(logLeaves, rt0)`.
pub fn gkr4_domain_init(log_leaves: usize, rt0: &[u8; 32]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(18 + 1 + 32);
    buf.extend_from_slice(b"bch-reccpu-gkr4-v1");
    buf.push(log_leaves as u8);
    buf.extend_from_slice(rt0);
    sha256(&buf)
}

#[inline(always)]
pub fn add_frac_ef(p0: EF, q0: EF, p1: EF, q1: EF) -> (EF, EF) {
    (p0.mul(q1).add(p1.mul(q0)), q0.mul(q1))
}

#[inline(always)]
pub fn combine4_frac_ef(p: [EF; 4], q: [EF; 4]) -> (EF, EF) {
    let (p01, q01) = add_frac_ef(p[0], q[0], p[1], q[1]);
    let (p23, q23) = add_frac_ef(p[2], q[2], p[3], q[3]);
    add_frac_ef(p01, q01, p23, q23)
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

#[inline]
fn eval_deg5_ef(c: &[EF; 6], x: EF) -> EF {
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

fn interp_deg5_ef(y: &[EF; 6]) -> [EF; 6] {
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

/// Exact mirror of `gkr4_cashvm.mjs::calcPubPQJS(pubStmtBytes, gammaLu, betaLu)`:
/// `sum_{i=0}^{15} 1 / (gamma_lu + 4 + i * beta_lu + w_i * beta_lu^2)`.
pub fn calc_pub_pq(
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    gamma_lu: EF,
    beta_lu: EF,
) -> Result<(EF, EF), String> {
    let beta2 = beta_lu.square();
    let mut cur_g = gamma_lu.add_base(GKR4_CASHVM_TAG_PUB);
    let mut p_acc = EF::ZERO;
    let mut q_acc = EF::ONE;
    for i in 0..OUTER_PUB_WORDS {
        let w = F::from_le_bytes_checked(&pub_stmt_bytes[8 * i..8 * i + 8])
            .ok_or_else(|| format!("non-canonical public word {} >= P", i))?;
        let di = cur_g.add(beta2.scale(w));
        p_acc = p_acc.mul(di).add(q_acc);
        q_acc = q_acc.mul(di);
        cur_g = cur_g.add(beta_lu);
    }
    Ok((p_acc, q_acc))
}

/// Exact 0-edit bridge mapping `(gamma_lu, beta_lu)` from `gkr4_cashvm.mjs` to `(gamma_air, beta_air)`
/// for `reccpu_air.rs` / `reccpu_air_spec.mjs`.
#[inline]
pub fn bridge_gkr4_to_reccpu_chals(gamma_lu: EF, beta_lu: EF) -> (EF, EF) {
    let gamma_air = beta_lu;
    let beta_air = gamma_lu.add_base(F::ONE).neg();
    (gamma_air, beta_air)
}

#[derive(Clone, Debug)]
pub struct OuterGkr4Result {
    pub proof_bytes: Vec<u8>,
    pub st_final: [u8; 32],
    pub gamma_lu: EF,
    pub beta_lu: EF,
    pub r_leaf: Vec<EF>,
    pub p_leaf: EF,
    pub q_leaf: EF,
    pub lam_final: EF,
    pub final_claim: EF,
    pub p_pub: EF,
    pub q_pub: EF,
}

/// Peek `(gamma_lu, beta_lu)` from `(st_init, pub_stmt_bytes)` identically to `GKR4_VERIFY`.
pub fn peek_outer_gkr4_chals(
    st_init: &[u8; 32],
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
) -> (EF, EF) {
    let mut tr = Transcript { st: *st_init };
    tr.observe_bytes(pub_stmt_bytes);
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    (gamma_lu, beta_lu)
}

/// Prove SHA-256 `4-ary GKR-LogUp` matching `gkr4_cashvm.mjs::proveGkr4JS` 100% bit-for-bit!
pub fn prove_outer_gkr4(
    log_leaves: usize,
    p_leaves: &[EF],
    q_leaves: &[EF],
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    st_init: &[u8; 32],
) -> Result<OuterGkr4Result, String> {
    let geo = outer_gkr4_geom(log_leaves);
    if p_leaves.len() != geo.n_leaves || q_leaves.len() != geo.n_leaves {
        return Err(format!("leaf count mismatch {} != {}", p_leaves.len(), geo.n_leaves));
    }

    let mut tr = Transcript { st: *st_init };
    tr.observe_bytes(pub_stmt_bytes);
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let (p_pub, q_pub) = calc_pub_pq(pub_stmt_bytes, gamma_lu, beta_lu)?;

    // Build tree layers bottom-up
    let mut layers_p: Vec<Vec<EF>> = vec![Vec::new(); geo.n_layers + 1];
    let mut layers_q: Vec<Vec<EF>> = vec![Vec::new(); geo.n_layers + 1];
    layers_p[geo.n_layers] = p_leaves.to_vec();
    layers_q[geo.n_layers] = q_leaves.to_vec();

    for k in (0..geo.n_layers).rev() {
        let len = 1usize << (geo.r0_len + 2 * k);
        let cp = &layers_p[k + 1];
        let cq = &layers_q[k + 1];
        let mut lp = vec![EF::ZERO; len];
        let mut lq = vec![EF::ZERO; len];
        for i in 0..len {
            let b = 4 * i;
            let (po, qo) = combine4_frac_ef(
                [cp[b], cp[b + 1], cp[b + 2], cp[b + 3]],
                [cq[b], cq[b + 1], cq[b + 2], cq[b + 3]],
            );
            lp[i] = po;
            lq[i] = qo;
        }
        layers_p[k] = lp;
        layers_q[k] = lq;
    }

    let mut proof = Vec::with_capacity(geo.proof_bytes);

    // Layer 0
    let (mut r_cur, mut p_cur, mut q_cur) = if geo.root_is_4 {
        let ch0 = [
            layers_p[0][0], layers_q[0][0],
            layers_p[0][1], layers_q[0][1],
            layers_p[0][2], layers_q[0][2],
            layers_p[0][3], layers_q[0][3],
        ];
        let (p_root, q_root) = combine4_frac_ef(
            [ch0[0], ch0[2], ch0[4], ch0[6]],
            [ch0[1], ch0[3], ch0[5], ch0[7]],
        );
        let (num_all, den_all) = add_frac_ef(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("outer GKR4 Layer-0 4-ary grand sum != 0".into());
        }
        if den_all == EF::ZERO {
            return Err("outer GKR4 Layer-0 zero denominator".into());
        }
        let inv_den0 = den_all.inv();
        let start = proof.len();
        for &e in &ch0 {
            proof.extend_from_slice(&e.to_le_bytes());
        }
        tr.observe_bytes(&proof[start..]);
        proof.extend_from_slice(&inv_den0.to_le_bytes());
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let (pc, qc) = eval_eq2_pq(&ch0, s0, s1);
        (vec![s0, s1], pc, qc)
    } else {
        let pl0 = layers_p[0][0];
        let ql0 = layers_q[0][0];
        let pr0 = layers_p[0][1];
        let qr0 = layers_q[0][1];
        let (p_root, q_root) = add_frac_ef(pl0, ql0, pr0, qr0);
        let (num_all, den_all) = add_frac_ef(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("outer GKR4 Layer-0 binary grand sum != 0".into());
        }
        if den_all == EF::ZERO {
            return Err("outer GKR4 Layer-0 zero denominator".into());
        }
        let inv_den0 = den_all.inv();
        let start = proof.len();
        for e in [pl0, ql0, pr0, qr0] {
            proof.extend_from_slice(&e.to_le_bytes());
        }
        tr.observe_bytes(&proof[start..]);
        proof.extend_from_slice(&inv_den0.to_le_bytes());
        let s0 = tr.squeeze_ef();
        let pc = lerp_ef(pl0, pr0, s0);
        let qc = lerp_ef(ql0, qr0, s0);
        (vec![s0], pc, qc)
    };

    let mut lam = tr.squeeze_ef();
    let mut claim = p_cur.add(lam.mul(q_cur));

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    // Layers 1..=n_layers (all 4-ary)
    for k in 1..=geo.n_layers {
        let n_vars = geo.r0_len + 2 * (k - 1);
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

        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let half = 1usize << (n_vars - 1 - round);
            let eval_range = |b_start: usize, b_end: usize| -> [EF; 6] {
                let mut ys = [EF::ZERO; 6];
                for b in b_start..b_end {
                    let i0 = 2 * b;
                    let i1 = i0 + 1;
                    let mut cur_e = eq_cur[i0];
                    let d_e = eq_cur[i1].sub(cur_e);
                    let mut cur_p = [p_ch[0][i0], p_ch[1][i0], p_ch[2][i0], p_ch[3][i0]];
                    let mut cur_q = [q_ch[0][i0], q_ch[1][i0], q_ch[2][i0], q_ch[3][i0]];
                    let d_p: [EF; 4] = std::array::from_fn(|j| p_ch[j][i1].sub(cur_p[j]));
                    let d_q: [EF; 4] = std::array::from_fn(|j| q_ch[j][i1].sub(cur_q[j]));
                    for t in 0..6 {
                        let (po, qo) = combine4_frac_ef(cur_p, cur_q);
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
                ys
            };

            let ys = if half >= 512 {
                let chunk = (half + n_threads - 1) / n_threads;
                let partials: Vec<[EF; 6]> = std::thread::scope(|s| {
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
                let mut sum = [EF::ZERO; 6];
                for p_ys in partials {
                    for t in 0..6 {
                        sum[t] = sum[t].add(p_ys[t]);
                    }
                }
                sum
            } else {
                eval_range(0, half)
            };

            let coeffs = interp_deg5_ef(&ys);
            let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
            let msg_start = proof.len();
            for &e in &send {
                proof.extend_from_slice(&e.to_le_bytes());
            }
            tr.observe_bytes(&proof[msg_start..]);

            let c1 = claim
                .sub(send[0].add(send[0]))
                .sub(send[1])
                .sub(send[2])
                .sub(send[3])
                .sub(send[4]);
            let ri = tr.squeeze_ef();
            r_sc.push(ri);
            claim = eval_deg5_ef(&[send[0], c1, send[1], send[2], send[3], send[4]], ri);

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

        let ch = [
            p_ch[0][0], q_ch[0][0],
            p_ch[1][0], q_ch[1][0],
            p_ch[2][0], q_ch[2][0],
            p_ch[3][0], q_ch[3][0],
        ];
        let ch_start = proof.len();
        for &e in &ch {
            proof.extend_from_slice(&e.to_le_bytes());
        }
        tr.observe_bytes(&proof[ch_start..]);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        (p_cur, q_cur) = eval_eq2_pq(&ch, s0, s1);

        lam = tr.squeeze_ef();
        claim = p_cur.add(lam.mul(q_cur));
    }

    debug_assert_eq!(proof.len(), geo.proof_bytes);
    Ok(OuterGkr4Result {
        proof_bytes: proof,
        st_final: tr.st,
        gamma_lu,
        beta_lu,
        r_leaf: r_cur,
        p_leaf: p_cur,
        q_leaf: q_cur,
        lam_final: lam,
        final_claim: claim,
        p_pub,
        q_pub,
    })
}

/// Independent Rust Verifier for SHA-256 `4-ary GKR-LogUp` (bit-exact mirror of `gkr4_cashvm.mjs::verifyGkr4JS`).
pub fn verify_outer_gkr4(
    log_leaves: usize,
    proof_bytes: &[u8],
    pub_stmt_bytes: &[u8; OUTER_PUB_STMT_BYTES],
    st_init: &[u8; 32],
) -> Result<OuterGkr4Result, String> {
    let geo = outer_gkr4_geom(log_leaves);
    if proof_bytes.len() != geo.proof_bytes {
        return Err(format!("outer GKR4 len {} != {}", proof_bytes.len(), geo.proof_bytes));
    }
    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
        if *pos + n > proof_bytes.len() {
            return Err("outer GKR4 proof truncated".into());
        }
        let s = &proof_bytes[*pos..*pos + n];
        *pos += n;
        Ok(s)
    };
    let read_ef = |buf: &[u8], off: usize| -> Result<EF, String> {
        EF::from_le_bytes_checked(&buf[off..off + 24])
            .ok_or_else(|| "non-canonical EF limb >= P in outer GKR4".into())
    };

    let mut tr = Transcript { st: *st_init };
    tr.observe_bytes(pub_stmt_bytes);
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let (p_pub, q_pub) = calc_pub_pq(pub_stmt_bytes, gamma_lu, beta_lu)?;

    let (mut r_cur, mut p_cur, mut q_cur) = if geo.root_is_4 {
        let ch192 = take(&mut pos, 192)?;
        let inv24 = take(&mut pos, 24)?;
        tr.observe_bytes(ch192);
        let mut ch = [EF::ZERO; 8];
        for i in 0..8 {
            ch[i] = read_ef(ch192, 24 * i)?;
        }
        let inv_den0 = read_ef(inv24, 0)?;
        let (p_root, q_root) = combine4_frac_ef(
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let (num_all, den_all) = add_frac_ef(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("verify_outer_gkr4: Layer-0 4-ary grand sum != 0".into());
        }
        if den_all.mul(inv_den0) != EF::ONE {
            return Err("verify_outer_gkr4: Layer-0 zero-denom guard failed".into());
        }
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let (pc, qc) = eval_eq2_pq(&ch, s0, s1);
        (vec![s0, s1], pc, qc)
    } else {
        let r96 = take(&mut pos, 96)?;
        let inv24 = take(&mut pos, 24)?;
        tr.observe_bytes(r96);
        let pl0 = read_ef(r96, 0)?;
        let ql0 = read_ef(r96, 24)?;
        let pr0 = read_ef(r96, 48)?;
        let qr0 = read_ef(r96, 72)?;
        let inv_den0 = read_ef(inv24, 0)?;
        let (p_root, q_root) = add_frac_ef(pl0, ql0, pr0, qr0);
        let (num_all, den_all) = add_frac_ef(p_root, q_root, p_pub, q_pub);
        if num_all != EF::ZERO {
            return Err("verify_outer_gkr4: Layer-0 binary grand sum != 0".into());
        }
        if den_all.mul(inv_den0) != EF::ONE {
            return Err("verify_outer_gkr4: Layer-0 zero-denom guard failed".into());
        }
        let s0 = tr.squeeze_ef();
        let pc = lerp_ef(pl0, pr0, s0);
        let qc = lerp_ef(ql0, qr0, s0);
        (vec![s0], pc, qc)
    };

    let mut lam = tr.squeeze_ef();
    let mut claim = p_cur.add(lam.mul(q_cur));

    for k in 1..=geo.n_layers {
        let n_vars = geo.r0_len + 2 * (k - 1);
        let mut r_sc = Vec::with_capacity(n_vars);
        for _ in 0..n_vars {
            let msg120 = take(&mut pos, 120)?;
            tr.observe_bytes(msg120);
            let c0 = read_ef(msg120, 0)?;
            let c2 = read_ef(msg120, 24)?;
            let c3 = read_ef(msg120, 48)?;
            let c4 = read_ef(msg120, 72)?;
            let c5 = read_ef(msg120, 96)?;
            let c1 = claim
                .sub(c0.add(c0))
                .sub(c2)
                .sub(c3)
                .sub(c4)
                .sub(c5);
            let ri = tr.squeeze_ef();
            r_sc.push(ri);
            claim = eval_deg5_ef(&[c0, c1, c2, c3, c4, c5], ri);
        }
        let ch192 = take(&mut pos, 192)?;
        let mut ch = [EF::ZERO; 8];
        for i in 0..8 {
            ch[i] = read_ef(ch192, 24 * i)?;
        }
        let (p_out, q_out) = combine4_frac_ef(
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = eval_eq(&r_cur, &r_sc);
        let expected = eq_v.mul(p_out.add(lam.mul(q_out)));
        if claim != expected {
            return Err(format!("verify_outer_gkr4: layer {} sumcheck terminal mismatch", k));
        }
        tr.observe_bytes(ch192);
        let s0 = tr.squeeze_ef();
        let s1 = tr.squeeze_ef();
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        (p_cur, q_cur) = eval_eq2_pq(&ch, s0, s1);
        lam = tr.squeeze_ef();
        claim = p_cur.add(lam.mul(q_cur));
    }

    if pos != proof_bytes.len() {
        return Err("verify_outer_gkr4: trailing bytes".into());
    }
    Ok(OuterGkr4Result {
        proof_bytes: proof_bytes.to_vec(),
        st_final: tr.st,
        gamma_lu,
        beta_lu,
        r_leaf: r_cur,
        p_leaf: p_cur,
        q_leaf: q_cur,
        lam_final: lam,
        final_claim: claim,
        p_pub,
        q_pub,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reccpu_air::build_reccpu_gkr_leaves;
    use crate::reccpu_isa::{execute_reccpu, Instr, Op, RecCpuProfile, WitnessAdvice};

    #[test]
    fn test_outer_gkr4_15_and_reccpu_bridge() {
        // Build a 32K RecCpu trace that consumes 16 public words!
        let mut pub_words = [F::ZERO; OUTER_PUB_WORDS];
        for i in 0..OUTER_PUB_WORDS {
            pub_words[i] = F(0x1000_0000 + (i as u64) * 997 + 7);
        }
        let mut pub_bytes = [0u8; OUTER_PUB_STMT_BYTES];
        for i in 0..OUTER_PUB_WORDS {
            pub_bytes[8 * i..8 * i + 8].copy_from_slice(&pub_words[i].to_le_bytes());
        }

        let mut prog = vec![Instr::set_idx(0)];
        for i in 0..OUTER_PUB_WORDS {
            prog.push(Instr::set_r0(pub_words[i]));
            prog.push(Instr::new(Op::PubConsume));
        }
        prog.push(Instr::set_lc(1));
        prog.push(Instr::loop_dec(0));

        let trace = execute_reccpu(RecCpuProfile::L2_32K, &prog, &WitnessAdvice::default())
            .expect("32K pub trace failed");
        let rt0 = [0x42u8; 32];
        let st_init = gkr4_domain_init(15, &rt0);
        let (gamma_lu, beta_lu) = peek_outer_gkr4_chals(&st_init, &pub_bytes);
        let (gamma_air, beta_air) = bridge_gkr4_to_reccpu_chals(gamma_lu, beta_lu);

        let (p_raw, q_raw) = build_reccpu_gkr_leaves(&trace, gamma_air, beta_air);
        let p_gkr: Vec<EF> = p_raw.iter().map(|v| v.neg()).collect();

        let res = prove_outer_gkr4(15, &p_gkr, &q_raw, &pub_bytes, &st_init)
            .expect("prove_outer_gkr4 failed");
        assert_eq!(res.proof_bytes.len(), 7344);

        let ver = verify_outer_gkr4(15, &res.proof_bytes, &pub_bytes, &st_init)
            .expect("verify_outer_gkr4 failed");
        assert_eq!(res.st_final, ver.st_final);
        assert_eq!(res.r_leaf, ver.r_leaf);
        assert_eq!(res.final_claim, ver.final_claim);
        assert_eq!(res.lam_final, ver.lam_final);

        // Tamper 1 byte -> must fail!
        let mut bad = res.proof_bytes.clone();
        bad[500] ^= 1;
        assert!(verify_outer_gkr4(15, &bad, &pub_bytes, &st_init).is_err());
        let mut bad_pub = pub_bytes;
        bad_pub[0] ^= 1;
        assert!(verify_outer_gkr4(15, &res.proof_bytes, &bad_pub, &st_init).is_err());
    }
}
