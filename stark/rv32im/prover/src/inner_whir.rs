#![allow(dead_code)]
//! Full-ZK 2-Round `4-ary DM-GL20` WHIR + 1-Phase GKR-LogUp + Batched Deg-8 Zerocheck
//! Prover & Independent Native Verifier for `Goldilocks³` `RV32IM`.
//!
//! Full B1-B3 Zero-Knowledge:
//!   - B1: `X_0` selector at LSB; Libra ZC & SH masks in disjoint `z[m0-8..m0]` buckets on `X_0 = 1`.
//!   - B2: `N_BLIND` top rows (`N_BLIND/2` cancelling `TAG_BLIND` GKR pairs + `N_BLIND/2` uniform random rows).
//!   - B3: 2-F (16 B) per-leaf deterministic salts on Tree 0 & Tree 1 + Libra masks on ZC & SH sumchecks.

use crate::dm_gl20::{hash_leaf, Digest5, Gl20Transcript, Merkle4Tree};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::gkr_logup::{
    build_eq_table, eval_eq, gkr_proof_bytes, prove_gkr_logup, verify_gkr_logup, GkrDefect,
};
use crate::rv32im_air::{
    apply_b2_blinding, build_gkr_leaves, build_shift_t_table, eval_pub_row_at_point,
    eval_row_coords, eval_rv32im_air, eval_rv32im_leaf_combined, eval_shift_t, shift_row,
    PubRowEval, PublicRowTables, PublicStatement, Rv32Profile, DEG_ZC, LOG_GROUPS, N_COLS, N_NEXT,
    NEXT_COLS,
};
use crate::sha256::sha256;

pub const SALT_ELEMS: usize = 2; // 2 base F (16 B)

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WhirPowConfig {
    pub fold_pow: [u32; 2],
    pub query_pow: [u32; 2],
}

impl WhirPowConfig {
    pub fn prod_for(profile: Rv32Profile) -> Self {
        Self {
            fold_pow: profile.prod_fold_pow,
            query_pow: profile.prod_query_pow,
        }
    }

    pub fn uniform(bits: u32) -> Self {
        Self { fold_pow: [bits, bits], query_pow: [bits, bits] }
    }

    pub fn header_elems(&self, profile: Rv32Profile) -> [F; 12] {
        [
            F(0x5256_3332_494d_3031), // "RV32IM01"
            F(profile.m0_in() as u64),
            F(profile.lb_in as u64),
            F(profile.k[0] as u64),
            F(profile.k[1] as u64),
            F(profile.q[0] as u64),
            F(profile.q[1] as u64),
            F(profile.gkr_depth() as u64),
            F(self.fold_pow[0] as u64),
            F(self.fold_pow[1] as u64),
            F(self.query_pow[0] as u64),
            F(self.query_pow[1] as u64),
        ]
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ProofDefect {
    None,
    GkrSumcheck,
    GkrLayer,
    ZcRound,
    AirCol,
    ShRound,
    PowFold,
    PowQuery,
    OodVal,
    MerkleLeaf,
}

#[derive(Clone, Debug)]
pub struct ProofStats {
    pub total_bytes: usize,
    pub gkr_bytes: usize,
    pub prove_ms: f64,
    pub verify_ms: f64,
}

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"rv32im-zk-seedv1");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
}

#[inline]
fn leaf_salt_f2(seed32: &[u8; 32], tree_tag: u8, leaf_idx: usize) -> [F; SALT_ELEMS] {
    let mut buf = [0u8; 45];
    buf[0..32].copy_from_slice(seed32);
    buf[32] = tree_tag;
    buf[33..41].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[41..45].copy_from_slice(b"SALT");
    let h = sha256(&buf);
    let v0 = u64::from_le_bytes(h[0..8].try_into().unwrap()) % P;
    let v1 = u64::from_le_bytes(h[8..16].try_into().unwrap()) % P;
    [F(v0), F(v1)]
}

fn fill_randomizer(seed32: &[u8; 32], tag: &[u8; 4], out: &mut [F]) {
    let mut ctr = 0u64;
    let mut i = 0usize;
    let mut buf = [0u8; 44];
    buf[0..32].copy_from_slice(seed32);
    buf[40..44].copy_from_slice(tag);
    while i < out.len() {
        buf[32..40].copy_from_slice(&ctr.to_le_bytes());
        let h = sha256(&buf);
        for lane in 0..4 {
            if i < out.len() {
                let v = u64::from_le_bytes(h[8 * lane..8 * lane + 8].try_into().unwrap());
                if v < P {
                    out[i] = F(v);
                    i += 1;
                }
            }
        }
        ctr += 1;
    }
}

// ===================================================================== Polynomial & Fold Helpers

#[inline(always)]
fn pow_vec_ef(u: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(cur);
        cur = cur.square();
    }
    out
}

#[inline(always)]
fn pow_vec_base(u: F, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(EF::from_base(cur));
        cur = cur.square();
    }
    out
}

#[inline(always)]
fn eval_poly_ef(c: &[EF], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.mul(x).add(coeff);
    }
    acc
}

#[inline(always)]
fn eval_mono_mle(a: &[EF], pt: &[EF]) -> EF {
    let m = pt.len();
    assert_eq!(a.len(), 1 << m);
    let mut buf = a.to_vec();
    for b in 0..m {
        let half = 1 << (m - 1 - b);
        let p = pt[b];
        for i in 0..half {
            buf[i] = buf[2 * i].add(p.mul(buf[2 * i + 1]));
        }
    }
    buf[0]
}

#[inline(always)]
fn interp_deg2(y0: EF, y1: EF, y2: EF) -> [EF; 3] {
    let c0 = y0;
    let c2 = y0.sub(y1.add(y1)).add(y2).scale(F(INV_2));
    let c1 = y1.sub(c0).sub(c2);
    [c0, c1, c2]
}

fn interp_deg8(y: &[EF; 9]) -> [EF; 9] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 9];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 9];
    for k in 1..9 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..9 {
        for i in (k..9).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 9];
    let mut basis = [F::ZERO; 9];
    basis[0] = F::ONE;
    for k in 0..9 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 8 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 9];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

fn fold_leaf_base(leaf: &[F], log_n0: usize, k0: usize, leaf_idx: usize, alphas: &[EF]) -> EF {
    let w_n0_inv = F::two_adic_generator(log_n0).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);
    let w_k_inv = F::two_adic_generator(k0).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = vec![EF::ZERO; 1 << (k0 - 1)];
    for m in 0..(1 << (k0 - 1)) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w_k_inv.pow(bitrev(m, k0 - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();

    for s in 1..k0 {
        let pairs = 1 << (k0 - 1 - s);
        let w_inv = F::two_adic_generator(k0 - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k0 - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

fn fold_leaf_ef(leaf: &[EF], log_n1: usize, k1: usize, leaf_idx: usize, alphas: &[EF]) -> EF {
    let w_n1_inv = F::two_adic_generator(log_n1).inv();
    let mut y_base_inv = w_n1_inv.pow(leaf_idx as u64);
    let mut cur = leaf.to_vec();
    for s in 0..k1 {
        let pairs = 1 << (k1 - 1 - s);
        let w_inv = F::two_adic_generator(k1 - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k1 - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

/// Evaluate analytic combined weight `w0(z)` at `z in EF^{M0}` for `RV32IM` (`N_COLS = 64`, `NEXT_COLS = [0,1,60,61]`).
pub fn eval_w0_rv32im(
    profile: Rv32Profile,
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let l = profile.log_rows;
    let m0 = profile.m0_in();
    let n_rows = profile.n_rows() as u64;
    let half_rows = n_rows / 2;
    assert_eq!(z.len(), m0);

    let one = EF::ONE;
    let z_row = &z[1..1 + l];
    let z_col = &z[1 + l..m0]; // 6 bits for N_COLS = 64

    // col_w_gamma = prod_{b=0..5} ((1 - z_col[b]) + gamma_col^{2^b} * z_col[b])
    let mut col_w_gamma = one;
    let mut gp = gamma_col;
    for b in 0..6 {
        let zb = z_col[b];
        col_w_gamma = col_w_gamma.mul(one.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    // col_w_beta for NEXT_COLS = [0, 1, 60, 61]:
    //   0  = 000000 -> 1
    //   1  = 100000 -> beta_sh
    //   60 = 001111 -> beta_sh^2
    //   61 = 101111 -> beta_sh^3
    let p0 = one.sub(z_col[0]).add(beta_sh.mul(z_col[0]));
    let n1 = one.sub(z_col[1]);
    let lo_hi4 = one.sub(z_col[2]).mul(one.sub(z_col[3])).mul(one.sub(z_col[4])).mul(one.sub(z_col[5]));
    let hi_hi4 = z_col[2].mul(z_col[3]).mul(z_col[4]).mul(z_col[5]);
    let col_w_beta = n1.mul(p0).mul(lo_hi4.add(beta_sh.square().mul(hi_hi4)));

    let eq_r_z = eval_eq(r_zc, z_row);
    let eq_rp_z = eval_eq(r_sh, z_row);
    let wit_part = one.sub(z[0]).mul(
        eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))),
    );

    // Mask part on z[0] = 1:
    //   bits 1..3: EF lane (0, 1, 2)
    //   bits 3..(m0-8): all 0
    //   bits (m0-8)..(m0-1): 7-bit Libra index k in 0..127
    //   bit  (m0-1): 0 = ZC, 1 = SH
    let mut mid_zero = one;
    for b in 3..(m0 - 8) {
        mid_zero = mid_zero.mul(one.sub(z[b]));
    }
    let lane_w = one
        .sub(z[1])
        .mul(one.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(one.sub(z[2])))
        .add(EF::U2.mul(one.sub(z[1])).mul(z[2]));
    let eq7 = build_eq_table(&z[(m0 - 8)..(m0 - 1)]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    let mut zc_acc = eq7[0].mul(eta2.scale(F(n_rows)).add(eta3));
    let mut k = 1usize;
    for i in 0..l {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let coeff = eta2.scale(F(half_rows)).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq7[k].mul(coeff));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }

    let mut sh_acc = eq7[0].mul(eta4.scale(F(n_rows)).add(eta5));
    let mut ks = 1usize;
    for i in 0..l {
        let r1 = r_sh[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq7[ks].mul(eta4.scale(F(half_rows)).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq7[ks + 1].mul(eta4.scale(F(half_rows)).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = z[0]
        .mul(mid_zero)
        .mul(lane_w)
        .mul(one.sub(z[m0 - 1]).mul(zc_acc).add(z[m0 - 1].mul(sh_acc)));

    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF], r: &[EF]) -> EF {
    let mut acc = a[0];
    let mut k = 1usize;
    for &ri in r {
        let mut pw = ri;
        for _d in 1..=DEG_ZC {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(ri);
            k += 1;
        }
    }
    acc
}

fn eval_libra_sh(b: &[EF], rp: &[EF]) -> EF {
    let mut acc = b[0];
    let mut k = 1usize;
    for &ri in rp {
        acc = acc.add(b[k].mul(ri)).add(b[k + 1].mul(ri.square()));
        k += 2;
    }
    acc
}

// ===================================================================== Tree Builders

fn build_tree0_4ary(
    f0_mono: &[F],
    profile: Rv32Profile,
    seed32: &[u8; 32],
) -> Merkle4Tree {
    let m0 = profile.m0_in();
    let lb0 = profile.lb_in;
    let log_n0 = profile.log_n0();
    let k0 = profile.k[0];
    let tree0_h = profile.tree0_h();
    let leaf0_elems = 1usize << k0;
    let n_cosets = 1usize << lb0;
    let coset_len = 1usize << m0;
    let q_per_coset = 1usize << (m0 - k0);
    let tw = precompute_twiddles(m0);
    let w_n0 = F::two_adic_generator(log_n0);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << tree0_h];

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let mut leaf_f = vec![F::ZERO; leaf0_elems + SALT_ELEMS];
                let mut local = Vec::with_capacity(end - start);
                let mut shift = w_n0.pow(start as u64);
                for k in start..end {
                    eval_coset_base(f0_mono, m0, shift, tw_ref, &mut buf);
                    let mut digests_k = vec![[F::ZERO; 5]; q_per_coset];
                    for q in 0..q_per_coset {
                        let leaf_idx = (q << lb0) | k;
                        for pos in 0..leaf0_elems {
                            let j = bitrev(pos, k0);
                            leaf_f[pos] = buf[q + (j << (m0 - k0))];
                        }
                        let salt = leaf_salt_f2(seed32, 0, leaf_idx);
                        leaf_f[leaf0_elems] = salt[0];
                        leaf_f[leaf0_elems + 1] = salt[1];
                        digests_k[q] = hash_leaf(&leaf_f);
                    }
                    local.push((k, digests_k));
                    shift = shift.mul(w_n0);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (k, digs) in batch {
            for q in 0..q_per_coset {
                leaf_digests[(q << lb0) | k] = digs[q];
            }
        }
    }
    Merkle4Tree::from_leaves(leaf_digests)
}

fn open_tree0_leaf(
    f0_mono: &[F],
    profile: Rv32Profile,
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> (Vec<F>, [F; SALT_ELEMS]) {
    let m0 = profile.m0_in();
    let lb0 = profile.lb_in;
    let log_n0 = profile.log_n0();
    let k0 = profile.k[0];
    let leaf0_elems = 1usize << k0;
    let k = leaf_idx & ((1 << lb0) - 1);
    let q = leaf_idx >> lb0;
    let w_n0 = F::two_adic_generator(log_n0);
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << m0];
    eval_coset_base(f0_mono, m0, shift, tw, &mut buf);
    let mut vals = vec![F::ZERO; leaf0_elems];
    for pos in 0..leaf0_elems {
        let j = bitrev(pos, k0);
        vals[pos] = buf[q + (j << (m0 - k0))];
    }
    (vals, leaf_salt_f2(seed32, 0, leaf_idx))
}

fn build_tree1_4ary(
    f1_mono: &[EF],
    profile: Rv32Profile,
    seed32: &[u8; 32],
) -> Merkle4Tree {
    let m1 = profile.m1_in();
    let log_n1 = profile.log_n1();
    let k1 = profile.k[1];
    let ell = log_n1 - m1;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m1;
    let q_per_coset = 1usize << (m1 - k1);
    let leaf1_elems = 1usize << k1;
    let tree1_h = profile.tree1_h();
    let tw = precompute_twiddles(m1);
    let w_n1 = F::two_adic_generator(log_n1);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << tree1_h];

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![EF::ZERO; coset_len];
                let mut leaf_f = vec![F::ZERO; leaf1_elems * 3 + SALT_ELEMS];
                let mut local = Vec::with_capacity(end - start);
                let mut shift = w_n1.pow(start as u64);
                for c in start..end {
                    eval_coset_ef(f1_mono, m1, shift, tw_ref, &mut buf);
                    let mut digests_c = vec![[F::ZERO; 5]; q_per_coset];
                    for q in 0..q_per_coset {
                        let leaf_idx = (q << ell) | c;
                        for pos in 0..leaf1_elems {
                            let j = bitrev(pos, k1);
                            let v = buf[q + (j << (m1 - k1))];
                            leaf_f[3 * pos] = v.0[0];
                            leaf_f[3 * pos + 1] = v.0[1];
                            leaf_f[3 * pos + 2] = v.0[2];
                        }
                        let salt = leaf_salt_f2(seed32, 1, leaf_idx);
                        leaf_f[leaf1_elems * 3] = salt[0];
                        leaf_f[leaf1_elems * 3 + 1] = salt[1];
                        digests_c[q] = hash_leaf(&leaf_f);
                    }
                    local.push((c, digests_c));
                    shift = shift.mul(w_n1);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (c, digs) in batch {
            for q in 0..q_per_coset {
                leaf_digests[(q << ell) | c] = digs[q];
            }
        }
    }
    Merkle4Tree::from_leaves(leaf_digests)
}

fn open_tree1_leaf(
    f1_mono: &[EF],
    profile: Rv32Profile,
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> (Vec<EF>, [F; SALT_ELEMS]) {
    let m1 = profile.m1_in();
    let log_n1 = profile.log_n1();
    let k1 = profile.k[1];
    let ell = log_n1 - m1;
    let leaf1_elems = 1usize << k1;
    let c = leaf_idx & ((1 << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n1 = F::two_adic_generator(log_n1);
    let shift = w_n1.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << m1];
    eval_coset_ef(f1_mono, m1, shift, tw, &mut buf);
    let mut vals = vec![EF::ZERO; leaf1_elems];
    for pos in 0..leaf1_elems {
        let j = bitrev(pos, k1);
        vals[pos] = buf[q + (j << (m1 - k1))];
    }
    (vals, leaf_salt_f2(seed32, 1, leaf_idx))
}

// ===================================================================== WHIR Fold Step Helper

fn run_fold_sc_step(
    f_cur: &mut Vec<EF>,
    w_cur: &mut Vec<EF>,
    whir_claim: &mut EF,
    tr: &mut Gl20Transcript,
    proof: &mut Vec<u8>,
    fold_pow: u32,
    bad_pow: bool,
) -> EF {
    let half = f_cur.len() / 2;
    let mut y0 = EF::ZERO;
    let mut y1 = EF::ZERO;
    let mut y2 = EF::ZERO;
    for i in 0..half {
        let f0v = f_cur[2 * i];
        let f1v = f_cur[2 * i + 1];
        let w0v = w_cur[2 * i];
        let w1v = w_cur[2 * i + 1];
        y0 = y0.add(f0v.mul(w0v));
        y1 = y1.add(f1v.mul(w1v));
        y2 = y2.add(f1v.add(f1v).sub(f0v).mul(w1v.add(w1v).sub(w0v)));
    }
    let coeffs = interp_deg2(y0, y1, y2);
    proof.extend_from_slice(&coeffs[0].to_le_bytes());
    proof.extend_from_slice(&coeffs[2].to_le_bytes());
    tr.absorb_efs(&[coeffs[0], coeffs[2]]);

    if fold_pow > 0 {
        let nonce = if bad_pow {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.check_pow(fold_pow, bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(fold_pow)
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let c1 = whir_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
    let a = tr.squeeze_ef();
    *whir_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], a);

    let mut nf = Vec::with_capacity(half);
    let mut nw = Vec::with_capacity(half);
    for i in 0..half {
        nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
        nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
    }
    *f_cur = nf;
    *w_cur = nw;
    a
}

// ===================================================================== Prover

pub fn prove_rv32im(
    trace_raw: &[[F; N_COLS]],
    stmt: &PublicStatement,
    zk_seed: u64,
    pow_cfg: WhirPowConfig,
    defect: ProofDefect,
) -> (Vec<u8>, ProofStats) {
    let t0 = std::time::Instant::now();
    let profile = stmt.profile;
    let l = profile.log_rows;
    let n_rows = profile.n_rows();
    let m0 = profile.m0_in();
    let k0 = profile.k[0];
    let k1 = profile.k[1];
    let m1 = profile.m1_in();
    let m_fin = profile.m_final();
    let q0 = profile.q[0];
    let q1 = profile.q[1];
    let gkr_depth = profile.gkr_depth();
    let n_libra_zc = profile.n_libra_zc();
    let n_libra_sh = profile.n_libra_sh();
    let seed32 = expand_zk_seed_u64(zk_seed);

    // 1. Apply B2 blinding to trace
    let mut trace = trace_raw.to_vec();
    let mut b2_rand = vec![F::ZERO; profile.n_blind() * N_COLS];
    fill_randomizer(&seed32, b"B2RN", &mut b2_rand);
    apply_b2_blinding(&mut trace, profile, &b2_rand);

    // 2. Build B1 full hypercube f0_evals (length 2^m0)
    //    z[0] = 0: trace[row][col] at idx = (col << (l+1)) | (row << 1) | 0
    //    z[0] = 1: B1 randomizers + Libra ZC/SH masks at (1 | lane<<1 | k<<(m0-8) | is_sh<<(m0-1))
    let mut f0_evals = vec![F::ZERO; 1usize << m0];
    let mut b1_rand = vec![F::ZERO; 1usize << (m0 - 1)];
    fill_randomizer(&seed32, b"B1RN", &mut b1_rand);
    for i in 0..(1usize << (m0 - 1)) {
        f0_evals[2 * i + 1] = b1_rand[i];
    }
    for r in 0..n_rows {
        for c in 0..N_COLS {
            let idx = (c << (l + 1)) | (r << 1);
            f0_evals[idx] = trace[r][c];
        }
    }

    // Extract Libra ZC & SH mask polynomials from B1 slots
    let mut libra_zc = vec![EF::ZERO; n_libra_zc];
    for k in 0..n_libra_zc {
        let base = 1 | (k << (m0 - 8));
        libra_zc[k] = EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]]);
    }
    let mut libra_sh = vec![EF::ZERO; n_libra_sh];
    for k in 0..n_libra_sh {
        let base = 1 | (k << (m0 - 8)) | (1usize << (m0 - 1));
        libra_sh[k] = EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]]);
    }

    // Compute H_zc = sum_{x in {0,1}^L} g_zc(x) and H_sh = sum_{x in {0,1}^L} g_sh(x)
    let mut h_zc = libra_zc[0].scale(F(n_rows as u64));
    for k in 1..n_libra_zc {
        h_zc = h_zc.add(libra_zc[k].scale(F((n_rows / 2) as u64)));
    }
    let mut h_sh = libra_sh[0].scale(F(n_rows as u64));
    for k in 1..n_libra_sh {
        h_sh = h_sh.add(libra_sh[k].scale(F((n_rows / 2) as u64)));
    }

    // 3. Commit f0 via 4-ary DM-GL20 Merkle tree (Tree 0)
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, m0);
    let tree0 = build_tree0_4ary(&f0_mono, profile, &seed32);
    let rt0 = tree0.root();

    let mut tr = Gl20Transcript::init();
    tr.absorb(&pow_cfg.header_elems(profile));
    tr.absorb(&stmt.transcript_elems());
    tr.absorb_digest(&rt0);

    let mut proof = Vec::with_capacity(128_000);
    for &v in &rt0 {
        proof.extend_from_slice(&v.to_le_bytes());
    }

    // 4. 1-Phase GKR-LogUp
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let pub_tabs = PublicRowTables::build(stmt, gamma_lu);
    let (p_leaves, q_leaves) = build_gkr_leaves(&trace, &pub_tabs, profile, gamma_lu, beta_lu);

    let gkr_start = proof.len();
    let gkr_def = match defect {
        ProofDefect::GkrSumcheck => GkrDefect::SumcheckRound,
        ProofDefect::GkrLayer => GkrDefect::LayerBoundary,
        _ => GkrDefect::None,
    };
    let gkr_out = prove_gkr_logup(gkr_depth, &p_leaves, &q_leaves, &mut tr, &mut proof, gkr_def);
    let gkr_bytes = proof.len() - gkr_start;
    let r_group: [EF; LOG_GROUPS] = gkr_out.r_leaf[0..LOG_GROUPS].try_into().unwrap();
    let r_row_lu = &gkr_out.r_leaf[LOG_GROUPS..];

    // 5. Batched Deg-8 Outer Zerocheck (AIR + GKR Leaf + Libra ZC)
    proof.extend_from_slice(&h_zc.to_le_bytes());
    tr.absorb_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = vec![EF::ZERO; l];
    for i in 0..l {
        tau[i] = tr.squeeze_ef();
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(h_zc));

    // Precompute multilinear tables for Zerocheck folding
    let mut eq_tau_cur = build_eq_table(&tau);
    let mut eq_lu_cur = build_eq_table(r_row_lu);
    let mut cols_cur: Vec<[EF; N_COLS]> = (0..n_rows)
        .map(|r| {
            let mut arr = [EF::ZERO; N_COLS];
            for c in 0..N_COLS {
                arr[c] = EF::from_base(trace[r][c]);
            }
            arr
        })
        .collect();
    let mut next_cur: Vec<[EF; N_NEXT]> = (0..n_rows)
        .map(|r| {
            let nr = shift_row(r, n_rows);
            [
                EF::from_base(trace[nr][NEXT_COLS[0]]),
                EF::from_base(trace[nr][NEXT_COLS[1]]),
                EF::from_base(trace[nr][NEXT_COLS[2]]),
                EF::from_base(trace[nr][NEXT_COLS[3]]),
            ]
        })
        .collect();
    let mut pub_cur: Vec<PubRowEval> = (0..n_rows).map(|r| pub_tabs.at_row(r)).collect();

    // Maintain fixed prefix r_zc[0..round] for eval_row_coords
    let mut r_zc = vec![EF::ZERO; l];
    // Remaining Libra suffix constant sum per round
    let mut libra_prefix = libra_zc[0];
    let mut libra_rem_sums = vec![EF::ZERO; l];
    for i in 0..l {
        let mut s = EF::ZERO;
        for d in 1..=DEG_ZC {
            s = s.add(libra_zc[1 + i * DEG_ZC + (d - 1)]);
        }
        libra_rem_sums[i] = s;
    }

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);

    for round in 0..l {
        let half = 1usize << (l - 1 - round);
        let rem_bits = l - 1 - round;

        // Compute remaining Libra suffix contribution (summed over 2^rem_bits boolean suffix points)
        let mut suffix_libra = EF::ZERO;
        for j in (round + 1)..l {
            suffix_libra = suffix_libra.add(libra_rem_sums[j].scale(F(1u64 << (rem_bits - 1))));
        }
        let mult_rem = F(1u64 << rem_bits);

        let eval_range = |b_start: usize, b_end: usize| -> [EF; 9] {
            let mut ys = [EF::ZERO; 9];
            let mut x_pt = vec![EF::ZERO; l];
            for k in 0..round {
                x_pt[k] = r_zc[k];
            }
            for b in b_start..b_end {
                for bit in 0..rem_bits {
                    x_pt[round + 1 + bit] = if (b >> bit) & 1 == 1 { EF::ONE } else { EF::ZERO };
                }
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let et0 = eq_tau_cur[i0]; let det = eq_tau_cur[i1].sub(et0);
                let el0 = eq_lu_cur[i0]; let del = eq_lu_cur[i1].sub(el0);
                let c0 = &cols_cur[i0]; let c1 = &cols_cur[i1];
                let n0 = &next_cur[i0]; let n1 = &next_cur[i1];
                let p0 = &pub_cur[i0]; let p1 = &pub_cur[i1];

                let mut dc = [EF::ZERO; N_COLS];
                for j in 0..N_COLS { dc[j] = c1[j].sub(c0[j]); }
                let mut dn = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT { dn[j] = n1[j].sub(n0[j]); }
                let dp = PubRowEval {
                    rom_active: p1.rom_active.sub(p0.rom_active),
                    rom_fp: p1.rom_fp.sub(p0.rom_fp),
                    is_elf_init: p1.is_elf_init.sub(p0.is_elf_init),
                    elf_init_addr: p1.elf_init_addr.sub(p0.elf_init_addr),
                    ram_init_val: p1.ram_init_val.sub(p0.ram_init_val),
                    is_extra_ram: p1.is_extra_ram.sub(p0.is_extra_ram),
                    is_ram_step: p1.is_ram_step.sub(p0.is_ram_step),
                    pub_in_active: p1.pub_in_active.sub(p0.pub_in_active),
                    pub_in_fp: p1.pub_in_fp.sub(p0.pub_in_fp),
                    pub_out_active: p1.pub_out_active.sub(p0.pub_out_active),
                    pub_out_fp: p1.pub_out_fp.sub(p0.pub_out_fp),
                };

                let mut cur_et = et0;
                let mut cur_el = el0;
                let mut cur_c = *c0;
                let mut cur_n = *n0;
                let mut cur_p = *p0;

                for t in 0..9 {
                    x_pt[round] = EF::from_base(F(t as u64));
                    let rc = eval_row_coords(&x_pt);
                    let air_v = eval_rv32im_air(
                        &rc, &cur_c, &cur_n, &cur_p, stmt.pc_init, stmt.exit_code, alpha_air,
                    );
                    let leaf_v = eval_rv32im_leaf_combined(
                        &rc, &cur_c, &cur_n, &cur_p, gamma_lu, beta_lu, &r_group, lambda_lu,
                    );
                    ys[t] = ys[t].add(cur_et.mul(air_v).add(kappa.mul(cur_el.mul(leaf_v))));
                    if t < 8 {
                        cur_et = cur_et.add(det);
                        cur_el = cur_el.add(del);
                        for j in 0..N_COLS { cur_c[j] = cur_c[j].add(dc[j]); }
                        for j in 0..N_NEXT { cur_n[j] = cur_n[j].add(dn[j]); }
                        cur_p.rom_active = cur_p.rom_active.add(dp.rom_active);
                        cur_p.rom_fp = cur_p.rom_fp.add(dp.rom_fp);
                        cur_p.is_elf_init = cur_p.is_elf_init.add(dp.is_elf_init);
                        cur_p.elf_init_addr = cur_p.elf_init_addr.add(dp.elf_init_addr);
                        cur_p.ram_init_val = cur_p.ram_init_val.add(dp.ram_init_val);
                        cur_p.is_extra_ram = cur_p.is_extra_ram.add(dp.is_extra_ram);
                        cur_p.is_ram_step = cur_p.is_ram_step.add(dp.is_ram_step);
                        cur_p.pub_in_active = cur_p.pub_in_active.add(dp.pub_in_active);
                        cur_p.pub_in_fp = cur_p.pub_in_fp.add(dp.pub_in_fp);
                        cur_p.pub_out_active = cur_p.pub_out_active.add(dp.pub_out_active);
                        cur_p.pub_out_fp = cur_p.pub_out_fp.add(dp.pub_out_fp);
                    }
                }
            }
            ys
        };

        let mut ys = if half >= 128 {
            let chunk = (half + n_threads - 1) / n_threads;
            let parts: Vec<[EF; 9]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let st = t * chunk;
                    let en = (st + chunk).min(half);
                    if st >= en { continue; }
                    let er = &eval_range;
                    hs.push(s.spawn(move || er(st, en)));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut acc = [EF::ZERO; 9];
            for p in parts {
                for t in 0..9 { acc[t] = acc[t].add(p[t]); }
            }
            acc
        } else {
            eval_range(0, half)
        };

        // Add Libra ZC mask contribution at t = 0..8
        for t in 0..9 {
            let tf = EF::from_base(F(t as u64));
            let mut g_cur = libra_prefix;
            let mut pw = tf;
            for d in 1..=DEG_ZC {
                g_cur = g_cur.add(libra_zc[1 + round * DEG_ZC + (d - 1)].mul(pw));
                pw = pw.mul(tf);
            }
            let libra_tot = g_cur.scale(mult_rem).add(suffix_libra);
            ys[t] = ys[t].add(rho_zc.mul(libra_tot));
        }

        let mut coeffs = interp_deg8(&ys);
        if defect == ProofDefect::ZcRound && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        // Send [c0, c2, c3, c4, c5, c6, c7, c8] (c1 derived from zc_claim!)
        let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8]];
        for v in send {
            proof.extend_from_slice(&v.to_le_bytes());
        }
        tr.absorb_efs(&send);

        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for i in 1..8 { c1 = c1.sub(send[i]); }
        let full_c = [send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);

        // Update Libra prefix
        let mut pw = ri;
        for d in 1..=DEG_ZC {
            libra_prefix = libra_prefix.add(libra_zc[1 + round * DEG_ZC + (d - 1)].mul(pw));
            pw = pw.mul(ri);
        }

        // Fold tables along ri
        let mut net = Vec::with_capacity(half);
        let mut nel = Vec::with_capacity(half);
        let mut nc = Vec::with_capacity(half);
        let mut nn = Vec::with_capacity(half);
        let mut np = Vec::with_capacity(half);
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            net.push(eq_tau_cur[i0].add(ri.mul(eq_tau_cur[i1].sub(eq_tau_cur[i0]))));
            nel.push(eq_lu_cur[i0].add(ri.mul(eq_lu_cur[i1].sub(eq_lu_cur[i0]))));
            let mut fc = [EF::ZERO; N_COLS];
            for j in 0..N_COLS {
                fc[j] = cols_cur[i0][j].add(ri.mul(cols_cur[i1][j].sub(cols_cur[i0][j])));
            }
            nc.push(fc);
            let mut fnx = [EF::ZERO; N_NEXT];
            for j in 0..N_NEXT {
                fnx[j] = next_cur[i0][j].add(ri.mul(next_cur[i1][j].sub(next_cur[i0][j])));
            }
            nn.push(fnx);
            let p0 = &pub_cur[i0];
            let p1 = &pub_cur[i1];
            np.push(PubRowEval {
                rom_active: p0.rom_active.add(ri.mul(p1.rom_active.sub(p0.rom_active))),
                rom_fp: p0.rom_fp.add(ri.mul(p1.rom_fp.sub(p0.rom_fp))),
                is_elf_init: p0.is_elf_init.add(ri.mul(p1.is_elf_init.sub(p0.is_elf_init))),
                elf_init_addr: p0.elf_init_addr.add(ri.mul(p1.elf_init_addr.sub(p0.elf_init_addr))),
                ram_init_val: p0.ram_init_val.add(ri.mul(p1.ram_init_val.sub(p0.ram_init_val))),
                is_extra_ram: p0.is_extra_ram.add(ri.mul(p1.is_extra_ram.sub(p0.is_extra_ram))),
                is_ram_step: p0.is_ram_step.add(ri.mul(p1.is_ram_step.sub(p0.is_ram_step))),
                pub_in_active: p0.pub_in_active.add(ri.mul(p1.pub_in_active.sub(p0.pub_in_active))),
                pub_in_fp: p0.pub_in_fp.add(ri.mul(p1.pub_in_fp.sub(p0.pub_in_fp))),
                pub_out_active: p0.pub_out_active.add(ri.mul(p1.pub_out_active.sub(p0.pub_out_active))),
                pub_out_fp: p0.pub_out_fp.add(ri.mul(p1.pub_out_fp.sub(p0.pub_out_fp))),
            });
        }
        eq_tau_cur = net;
        eq_lu_cur = nel;
        cols_cur = nc;
        next_cur = nn;
        pub_cur = np;
    }

    let mut col_eval = cols_cur[0];
    if defect == ProofDefect::AirCol {
        col_eval[0] = col_eval[0].add(EF::ONE);
    }
    let next_eval = next_cur[0];
    let v_g_zc = eval_libra_zc(&libra_zc, &r_zc);
    for c in 0..N_COLS { proof.extend_from_slice(&col_eval[c].to_le_bytes()); }
    for j in 0..N_NEXT { proof.extend_from_slice(&next_eval[j].to_le_bytes()); }
    proof.extend_from_slice(&v_g_zc.to_le_bytes());
    let mut all_out = Vec::with_capacity(N_COLS + N_NEXT + 1);
    all_out.extend_from_slice(&col_eval);
    all_out.extend_from_slice(&next_eval);
    all_out.push(v_g_zc);
    tr.absorb_efs(&all_out);

    // 6. Deg-2 Outer Shift Sumcheck
    proof.extend_from_slice(&h_sh.to_le_bytes());
    tr.absorb_ef(h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));

    let mut shift_t = build_shift_t_table(&r_zc);
    let mut sigma_cur: Vec<EF> = (0..n_rows)
        .map(|r| {
            let mut acc = EF::ZERO;
            let mut bpow = EF::ONE;
            for j in 0..N_NEXT {
                acc = acc.add(bpow.scale(trace[r][NEXT_COLS[j]]));
                bpow = bpow.mul(beta_sh);
            }
            acc
        })
        .collect();

    let mut r_sh = vec![EF::ZERO; l];
    let mut lsh_pref = libra_sh[0];
    let mut lsh_rem = vec![EF::ZERO; l];
    for i in 0..l {
        lsh_rem[i] = libra_sh[1 + 2 * i].add(libra_sh[1 + 2 * i + 1]);
    }
    for round in 0..l {
        let half = 1usize << (l - 1 - round);
        let rem_bits = l - 1 - round;
        let mut suf = EF::ZERO;
        for j in (round + 1)..l {
            suf = suf.add(lsh_rem[j].scale(F(1u64 << (rem_bits - 1))));
        }
        let mult_rem = F(1u64 << rem_bits);

        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            let t0 = shift_t[i0]; let t1 = shift_t[i1];
            let s0 = sigma_cur[i0]; let s1 = sigma_cur[i1];
            y0 = y0.add(t0.mul(s0));
            y1 = y1.add(t1.mul(s1));
            y2 = y2.add(t1.add(t1).sub(t0).mul(s1.add(s1).sub(s0)));
        }
        let b1 = libra_sh[1 + 2 * round];
        let b2 = libra_sh[1 + 2 * round + 1];
        for (t, y_slot) in [&mut y0, &mut y1, &mut y2].into_iter().enumerate() {
            let tf = EF::from_base(F(t as u64));
            let g_v = lsh_pref.add(b1.mul(tf)).add(b2.mul(tf.square()));
            *y_slot = y_slot.add(rho_sh.mul(g_v.scale(mult_rem).add(suf)));
        }

        let mut coeffs = interp_deg2(y0, y1, y2);
        if defect == ProofDefect::ShRound && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        proof.extend_from_slice(&coeffs[0].to_le_bytes());
        proof.extend_from_slice(&coeffs[2].to_le_bytes());
        tr.absorb_efs(&[coeffs[0], coeffs[2]]);

        let c1 = sh_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], ri);
        lsh_pref = lsh_pref.add(b1.mul(ri)).add(b2.mul(ri.square()));

        let mut nt = Vec::with_capacity(half);
        let mut ns = Vec::with_capacity(half);
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            nt.push(shift_t[i0].add(ri.mul(shift_t[i1].sub(shift_t[i0]))));
            ns.push(sigma_cur[i0].add(ri.mul(sigma_cur[i1].sub(sigma_cur[i0]))));
        }
        shift_t = nt;
        sigma_cur = ns;
    }

    let sigma_shift = sigma_cur[0];
    let v_g_sh = eval_libra_sh(&libra_sh, &r_sh);
    proof.extend_from_slice(&sigma_shift.to_le_bytes());
    proof.extend_from_slice(&v_g_sh.to_le_bytes());
    tr.absorb_efs(&[sigma_shift, v_g_sh]);

    // 7. Combine into initial WHIR claim + build weight table w_cur[0..2^m0]
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let mut whir_claim = sigma_loc
        .add(eta.mul(sigma_shift))
        .add(eta2.mul(h_zc))
        .add(eta3.mul(v_g_zc))
        .add(eta4.mul(h_sh))
        .add(eta5.mul(v_g_sh));

    let eq_rzc = build_eq_table(&r_zc);
    let eq_rsh = build_eq_table(&r_sh);
    let mut col_g = [EF::ONE; N_COLS];
    for c in 1..N_COLS { col_g[c] = col_g[c - 1].mul(gamma_col); }
    let mut col_b = [EF::ZERO; N_COLS];
    let mut bpow = EF::ONE;
    for j in 0..N_NEXT {
        col_b[NEXT_COLS[j]] = bpow;
        bpow = bpow.mul(beta_sh);
    }

    let mut w_cur = vec![EF::ZERO; 1usize << m0];
    for r in 0..n_rows {
        let er = eq_rzc[r];
        let es = eq_rsh[r].mul(eta);
        for c in 0..N_COLS {
            let idx = (c << (l + 1)) | (r << 1);
            w_cur[idx] = er.mul(col_g[c]).add(es.mul(col_b[c]));
        }
    }
    // Mask weights on X_0 = 1
    let mut set_libra_w = |idx_base: usize, w_ef: EF| {
        w_cur[idx_base] = w_ef;
        w_cur[idx_base | 2] = w_ef.mul(EF::U);
        w_cur[idx_base | 4] = w_ef.mul(EF::U2);
    };
    set_libra_w(1, eta2.scale(F(n_rows as u64)).add(eta3));
    let mut k = 1usize;
    for i in 0..l {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            set_libra_w(1 | (k << (m0 - 8)), eta2.scale(F((n_rows / 2) as u64)).add(eta3.mul(rp)));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }
    let sh_bit = 1usize << (m0 - 1);
    set_libra_w(1 | sh_bit, eta4.scale(F(n_rows as u64)).add(eta5));
    let mut ks = 1usize;
    for i in 0..l {
        let r1 = r_sh[i];
        let r2 = r1.square();
        set_libra_w(1 | (ks << (m0 - 8)) | sh_bit, eta4.scale(F((n_rows / 2) as u64)).add(eta5.mul(r1)));
        set_libra_w(1 | ((ks + 1) << (m0 - 8)) | sh_bit, eta4.scale(F((n_rows / 2) as u64)).add(eta5.mul(r2)));
        ks += 2;
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();

    // 8. WHIR Round 0: K0 fold steps -> commit f1 (Tree 1) -> OOD -> Q0 queries
    let mut alphas0 = Vec::with_capacity(k0);
    for s in 0..k0 {
        let a = run_fold_sc_step(
            &mut f_cur,
            &mut w_cur,
            &mut whir_claim,
            &mut tr,
            &mut proof,
            pow_cfg.fold_pow[0],
            defect == ProofDefect::PowFold && s == 0,
        );
        alphas0.push(a);
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, m1);
    let tree1 = build_tree1_4ary(&f1_mono, profile, &seed32);
    let rt1 = tree1.root();
    for &v in &rt1 { proof.extend_from_slice(&v.to_le_bytes()); }
    tr.absorb_digest(&rt1);

    let ood_z1 = tr.squeeze_ef();
    let ood_pt1 = pow_vec_ef(ood_z1, m1);
    let mut ood_y1 = eval_mono_mle(&f1_mono, &ood_pt1);
    if defect == ProofDefect::OodVal {
        ood_y1 = ood_y1.add(EF::ONE);
    }
    proof.extend_from_slice(&ood_y1.to_le_bytes());
    tr.absorb_ef(ood_y1);

    if pow_cfg.query_pow[0] > 0 {
        let nonce = if defect == ProofDefect::PowQuery {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.check_pow(pow_cfg.query_pow[0], bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(pow_cfg.query_pow[0])
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let q0_idx = tr.squeeze_indices_raw(q0, profile.tree0_h());
    let gamma0 = tr.squeeze_ef();

    let tw0 = precompute_twiddles(m0);
    let w_tree0 = F::two_adic_generator(profile.tree0_h());
    let mut tree0_openings = Vec::with_capacity(q0);
    let mut folded0 = Vec::with_capacity(q0);
    for (qi, &leaf_idx) in q0_idx.iter().enumerate() {
        let (mut vals, salt) = open_tree0_leaf(&f0_mono, profile, &seed32, leaf_idx, &tw0);
        let sibs = tree0.open(leaf_idx);
        let fv = fold_leaf_base(&vals, profile.log_n0(), k0, leaf_idx, &alphas0);
        if defect == ProofDefect::MerkleLeaf && qi == 0 {
            vals[0] = vals[0].add(F::ONE);
        }
        folded0.push(fv);
        tree0_openings.push((vals, salt, sibs));
    }

    // Add OOD + Q0 queries to w_cur and whir_claim
    let eq_ood = build_eq_table(&ood_pt1);
    let mut gpow = gamma0;
    for i in 0..(1 << m1) {
        w_cur[i] = w_cur[i].add(gpow.mul(eq_ood[i]));
    }
    whir_claim = whir_claim.add(gpow.mul(ood_y1));
    gpow = gpow.mul(gamma0);
    for (j, &leaf_idx) in q0_idx.iter().enumerate() {
        let u_j = w_tree0.pow(leaf_idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u_j, m1));
        for i in 0..(1 << m1) {
            w_cur[i] = w_cur[i].add(gpow.mul(eq_u[i]));
        }
        whir_claim = whir_claim.add(gpow.mul(folded0[j]));
        gpow = gpow.mul(gamma0);
    }

    // 9. WHIR Round 1: K1 fold steps -> send a_final -> final sumcheck -> Q1 queries
    let mut alphas1 = Vec::with_capacity(k1);
    for _s in 0..k1 {
        let a = run_fold_sc_step(
            &mut f_cur,
            &mut w_cur,
            &mut whir_claim,
            &mut tr,
            &mut proof,
            pow_cfg.fold_pow[1],
            false,
        );
        alphas1.push(a);
    }

    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, m_fin);
    for &v in &a_final {
        proof.extend_from_slice(&v.to_le_bytes());
    }
    tr.absorb_efs(&a_final);

    for _s in 0..m_fin {
        let _ = run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, 0, false);
    }

    if pow_cfg.query_pow[1] > 0 {
        let nonce = tr.grind_pow(pow_cfg.query_pow[1]);
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let q1_idx = tr.squeeze_indices_raw(q1, profile.tree1_h());

    let tw1 = precompute_twiddles(m1);
    let mut tree1_openings = Vec::with_capacity(q1);
    for &leaf_idx in &q1_idx {
        let (vals, salt) = open_tree1_leaf(&f1_mono, profile, &seed32, leaf_idx, &tw1);
        let sibs = tree1.open(leaf_idx);
        tree1_openings.push((vals, salt, sibs));
    }

    // Append Tree 0 & Tree 1 openings
    for (vals, salt, sibs) in tree0_openings {
        for v in vals { proof.extend_from_slice(&v.to_le_bytes()); }
        for v in salt { proof.extend_from_slice(&v.to_le_bytes()); }
        for lvl in sibs {
            for d in lvl {
                for x in d { proof.extend_from_slice(&x.to_le_bytes()); }
            }
        }
    }
    for (vals, salt, sibs) in tree1_openings {
        for v in vals { proof.extend_from_slice(&v.to_le_bytes()); }
        for v in salt { proof.extend_from_slice(&v.to_le_bytes()); }
        for lvl in sibs {
            for d in lvl {
                for x in d { proof.extend_from_slice(&x.to_le_bytes()); }
            }
        }
    }

    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let total_bytes = proof.len();
    (proof, ProofStats { total_bytes, gkr_bytes, prove_ms, verify_ms: 0.0 })
}

// ===================================================================== Independent Native Verifier

pub fn verify_rv32im(
    proof: &[u8],
    stmt: &PublicStatement,
    pow_cfg: WhirPowConfig,
) -> Result<f64, String> {
    let t0 = std::time::Instant::now();
    let profile = stmt.profile;
    let l = profile.log_rows;
    let m0 = profile.m0_in();
    let k0 = profile.k[0];
    let k1 = profile.k[1];
    let m1 = profile.m1_in();
    let m_fin = profile.m_final();
    let final_len = 1usize << m_fin;
    let q0 = profile.q[0];
    let q1 = profile.q[1];
    let leaf0_elems = 1usize << k0;
    let leaf1_elems = 1usize << k1;
    let depth4 = profile.merkle4_depth();
    let gkr_depth = profile.gkr_depth();
    let gkr_len = gkr_proof_bytes(gkr_depth);

    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
        if *pos + n > proof.len() {
            return Err("proof truncated".into());
        }
        let s = &proof[*pos..*pos + n];
        *pos += n;
        Ok(s)
    };
    let read_f = |pos: &mut usize| -> Result<F, String> {
        F::from_le_bytes_checked(take(pos, 8)?).ok_or_else(|| "non-canonical F >= P".into())
    };
    let read_d = |pos: &mut usize| -> Result<Digest5, String> {
        Ok([read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?])
    };
    let read_ef = |pos: &mut usize| -> Result<EF, String> {
        EF::from_le_bytes_checked(take(pos, 24)?).ok_or_else(|| "non-canonical EF >= P".into())
    };
    let read_u64 = |pos: &mut usize| -> Result<u64, String> {
        Ok(u64::from_le_bytes(take(pos, 8)?.try_into().unwrap()))
    };

    let mut tr = Gl20Transcript::init();
    tr.absorb(&pow_cfg.header_elems(profile));
    tr.absorb(&stmt.transcript_elems());

    let rt0 = read_d(&mut pos)?;
    tr.absorb_digest(&rt0);

    // 1. Verify 1-Phase GKR-LogUp
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let gkr_slice = take(&mut pos, gkr_len)?;
    let gkr_out = verify_gkr_logup(gkr_depth, gkr_slice, &mut tr)?;
    let r_group: [EF; LOG_GROUPS] = gkr_out.r_leaf[0..LOG_GROUPS].try_into().unwrap();
    let r_row_lu = &gkr_out.r_leaf[LOG_GROUPS..];

    // 2. Verify Batched Deg-8 Outer Zerocheck
    let h_zc = read_ef(&mut pos)?;
    tr.absorb_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = vec![EF::ZERO; l];
    for i in 0..l { tau[i] = tr.squeeze_ef(); }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(h_zc));
    let mut r_zc = vec![EF::ZERO; l];
    for round in 0..l {
        let mut send = [EF::ZERO; 8];
        for i in 0..8 { send[i] = read_ef(&mut pos)?; }
        tr.absorb_efs(&send);
        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for i in 1..8 { c1 = c1.sub(send[i]); }
        let full_c = [send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    for c in 0..N_COLS { col_eval[c] = read_ef(&mut pos)?; }
    let mut next_eval = [EF::ZERO; N_NEXT];
    for j in 0..N_NEXT { next_eval[j] = read_ef(&mut pos)?; }
    let v_g_zc = read_ef(&mut pos)?;

    let mut all_out = Vec::with_capacity(N_COLS + N_NEXT + 1);
    all_out.extend_from_slice(&col_eval);
    all_out.extend_from_slice(&next_eval);
    all_out.push(v_g_zc);
    tr.absorb_efs(&all_out);

    let rc = eval_row_coords(&r_zc);
    let pr = eval_pub_row_at_point(stmt, &r_zc, gamma_lu);
    let eq_tau_v = eval_eq(&tau, &r_zc);
    let eq_lu_v = eval_eq(r_row_lu, &r_zc);
    let air_v = eval_rv32im_air(&rc, &col_eval, &next_eval, &pr, stmt.pc_init, stmt.exit_code, alpha_air);
    let leaf_v = eval_rv32im_leaf_combined(&rc, &col_eval, &next_eval, &pr, gamma_lu, beta_lu, &r_group, lambda_lu);
    let expected_zc = eq_tau_v.mul(air_v).add(kappa.mul(eq_lu_v.mul(leaf_v))).add(rho_zc.mul(v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer batched zerocheck terminal check failed".into());
    }

    // 3. Verify Deg-2 Outer Shift Sumcheck
    let h_sh = read_ef(&mut pos)?;
    tr.absorb_ef(h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));
    let mut r_sh = vec![EF::ZERO; l];
    for round in 0..l {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.absorb_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
    }
    let sigma_shift = read_ef(&mut pos)?;
    let v_g_sh = read_ef(&mut pos)?;
    tr.absorb_efs(&[sigma_shift, v_g_sh]);
    let expected_sh = eval_shift_t(&r_zc, &r_sh).mul(sigma_shift).add(rho_sh.mul(v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 4. Initial WHIR claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let mut whir_claim = sigma_loc
        .add(eta.mul(sigma_shift))
        .add(eta2.mul(h_zc))
        .add(eta3.mul(v_g_zc))
        .add(eta4.mul(h_sh))
        .add(eta5.mul(v_g_sh));

    // 5. Parse WHIR head (R0 SC, rt1, ood_y1, q0_pow, R1 SC, a_final, fin SC, q1_pow)
    let mut r0_sc = Vec::with_capacity(k0);
    let mut alphas0 = Vec::with_capacity(k0);
    for s in 0..k0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.absorb_efs(&[c0, c2]);
        if pow_cfg.fold_pow[0] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.check_pow(pow_cfg.fold_pow[0], nonce) {
                return Err(format!("WHIR R0 fold PoW {} failed", s));
            }
        }
        let a = tr.squeeze_ef();
        alphas0.push(a);
        r0_sc.push((c0, c2, a));
    }

    let rt1 = read_d(&mut pos)?;
    tr.absorb_digest(&rt1);
    let ood_z1 = tr.squeeze_ef();
    let ood_y1 = read_ef(&mut pos)?;
    tr.absorb_ef(ood_y1);

    if pow_cfg.query_pow[0] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.check_pow(pow_cfg.query_pow[0], nonce) {
            return Err("WHIR R0 query PoW failed".into());
        }
    }
    let q0_idx = tr.squeeze_indices_raw(q0, profile.tree0_h());
    let gamma0 = tr.squeeze_ef();

    let mut r1_sc = Vec::with_capacity(k1);
    let mut alphas1 = Vec::with_capacity(k1);
    for s in 0..k1 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.absorb_efs(&[c0, c2]);
        if pow_cfg.fold_pow[1] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.check_pow(pow_cfg.fold_pow[1], nonce) {
                return Err(format!("WHIR R1 fold PoW {} failed", s));
            }
        }
        let a = tr.squeeze_ef();
        alphas1.push(a);
        r1_sc.push((c0, c2, a));
    }

    let mut a_final = Vec::with_capacity(final_len);
    for _ in 0..final_len { a_final.push(read_ef(&mut pos)?); }
    tr.absorb_efs(&a_final);

    let mut fin_sc = Vec::with_capacity(m_fin);
    let mut alphas_fin = Vec::with_capacity(m_fin);
    for _ in 0..m_fin {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.absorb_efs(&[c0, c2]);
        let a = tr.squeeze_ef();
        alphas_fin.push(a);
        fin_sc.push((c0, c2, a));
    }

    if pow_cfg.query_pow[1] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.check_pow(pow_cfg.query_pow[1], nonce) {
            return Err("WHIR R1 query PoW failed".into());
        }
    }
    let q1_idx = tr.squeeze_indices_raw(q1, profile.tree1_h());

    // 6. Verify Tree 0 & Tree 1 4-ary DM-GL20 Merkle openings + fold leaves
    let mut folded0 = Vec::with_capacity(q0);
    for &leaf_idx in &q0_idx {
        let mut vals = Vec::with_capacity(leaf0_elems);
        let mut leaf_f = Vec::with_capacity(leaf0_elems + SALT_ELEMS);
        for _ in 0..leaf0_elems {
            let v = read_f(&mut pos)?;
            vals.push(v);
            leaf_f.push(v);
        }
        for _ in 0..SALT_ELEMS {
            leaf_f.push(read_f(&mut pos)?);
        }
        let mut sibs = Vec::with_capacity(depth4);
        for _ in 0..depth4 {
            sibs.push([read_d(&mut pos)?, read_d(&mut pos)?, read_d(&mut pos)?]);
        }
        let leaf_dig = hash_leaf(&leaf_f);
        if !Merkle4Tree::verify_path(rt0, leaf_idx, leaf_dig, &sibs) {
            return Err(format!("Tree 0 4-ary Merkle verify failed at leaf {}", leaf_idx));
        }
        folded0.push(fold_leaf_base(&vals, profile.log_n0(), k0, leaf_idx, &alphas0));
    }

    let w_tree1 = F::two_adic_generator(profile.tree1_h());
    for &leaf_idx in &q1_idx {
        let mut vals = Vec::with_capacity(leaf1_elems);
        let mut leaf_f = Vec::with_capacity(leaf1_elems * 3 + SALT_ELEMS);
        for _ in 0..leaf1_elems {
            let v = read_ef(&mut pos)?;
            vals.push(v);
            leaf_f.extend_from_slice(&v.0);
        }
        for _ in 0..SALT_ELEMS {
            leaf_f.push(read_f(&mut pos)?);
        }
        let mut sibs = Vec::with_capacity(depth4);
        for _ in 0..depth4 {
            sibs.push([read_d(&mut pos)?, read_d(&mut pos)?, read_d(&mut pos)?]);
        }
        let leaf_dig = hash_leaf(&leaf_f);
        if !Merkle4Tree::verify_path(rt1, leaf_idx, leaf_dig, &sibs) {
            return Err(format!("Tree 1 4-ary Merkle verify failed at leaf {}", leaf_idx));
        }
        let fv = fold_leaf_ef(&vals, profile.log_n1(), k1, leaf_idx, &alphas1);
        let u_j = w_tree1.pow(leaf_idx as u64);
        let expected_v = eval_mono_mle(&a_final, &pow_vec_base(u_j, m_fin));
        if fv != expected_v {
            return Err(format!("Tree 1 fold != a_final(u_j) at leaf {}", leaf_idx));
        }
    }

    if pos != proof.len() {
        return Err(format!("trailing bytes in proof: {} != {}", pos, proof.len()));
    }

    // 7. Replay WHIR sumcheck claims R0 -> R1 -> Final and verify terminal identity!
    for &(c0, c2, a) in &r0_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    let mut gpow = gamma0;
    whir_claim = whir_claim.add(gpow.mul(ood_y1));
    gpow = gpow.mul(gamma0);
    for &fv in &folded0 {
        whir_claim = whir_claim.add(gpow.mul(fv));
        gpow = gpow.mul(gamma0);
    }
    for &(c0, c2, a) in &r1_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    for &(c0, c2, a) in &fin_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }

    // Full folded evaluation point z_full = [alphas0, alphas1, alphas_fin]
    let mut z_full = Vec::with_capacity(m0);
    z_full.extend_from_slice(&alphas0);
    z_full.extend_from_slice(&alphas1);
    z_full.extend_from_slice(&alphas_fin);
    let z_r1 = &z_full[k0..m0]; // length m1

    let mut w_fin = eval_w0_rv32im(profile, &z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    let mut gp0 = gamma0;
    w_fin = w_fin.add(gp0.mul(eval_eq(&pow_vec_ef(ood_z1, m1), z_r1)));
    gp0 = gp0.mul(gamma0);
    let w_tree0 = F::two_adic_generator(profile.tree0_h());
    for &leaf_idx in &q0_idx {
        let u_j = w_tree0.pow(leaf_idx as u64);
        w_fin = w_fin.add(gp0.mul(eval_eq(&pow_vec_base(u_j, m1), z_r1)));
        gp0 = gp0.mul(gamma0);
    }

    let f_fin = eval_mono_mle(&a_final, &alphas_fin);
    if whir_claim != f_fin.mul(w_fin) {
        return Err("WHIR terminal equation whir_claim != f_fin * w_fin failed".into());
    }

    Ok(t0.elapsed().as_secs_f64() * 1000.0)
}
