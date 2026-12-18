#![allow(dead_code)]
//! Gate 2a Inner Full-ZK 2-Round `4-ary DM-GL20` WHIR Prover, Independent Native Verifier,
//! Canonical `INNER_CHAL` Serializer (`1,776 B` = `222` Goldilocks elements), and
//! `InnerVerificationTrace` Recorder for `MiniVM-G1`.
//!
//! Parameters (`SPEC.md` §3, `lambdaIop = 131.84` bits conservative `[BCIKS20]` Johnson):
//!   - `M0_IN = 13`, `LB0_IN = 10` (`LOG_N0_IN = 23`), `K_IN = [5, 4]`, `domainShrink = [1]`
//!   - `M1_IN = 8`, `LOG_N1_IN = 22`, `M_FINAL_IN = 4` (`FINAL_LEN_IN = 16` EFs = 384 B)
//!   - `TREE0_H = 18 = 2 × 9` (4-ary depth 9, `4^9 = 262,144` leaves, 32 F + 2 salt F = 34 F / 3 perms)
//!   - `TREE1_H = 18 = 2 × 9` (4-ary depth 9, `4^9 = 262,144` leaves, 16 EF + 2 salt F = 50 F / 4 perms)
//!   - `Q_IN = [23, 17]` (40 raw non-deduped queries in exact transcript order)
//!   - `oodSamples = [1]`, `foldPow = [21, 19]`, `queryPow = [20, 18]` (dev override `--pow 8`)
//!   - Full B1-B3 ZK: X_0 selector at LSB, 64 B2 blinding rows, 57+15 Libra EFs, 2-F leaf salts.

use crate::dm_gl20::{hash_leaf, hash_leaf_traced, Digest5, Gl20Transcript, Merkle4Tree, PermRecord};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::minivm::{
    build_shift_t_table, eval_minivm_air, eval_shift_t, shift_row, Program, PublicInputs,
    LOG_ROWS, LOG_STEPS, N_COLS, N_NEXT, N_ROWS, NEXT_COLS,
};
use crate::sha256::sha256;

pub const M0_IN: usize = 13;
pub const LB0_IN: usize = 10;
pub const LOG_N0_IN: usize = M0_IN + LB0_IN; // 23
pub const K0_IN: usize = 5;
pub const K1_IN: usize = 4;
pub const M1_IN: usize = M0_IN - K0_IN;      // 8
pub const M_FINAL_IN: usize = M1_IN - K1_IN; // 4
pub const FINAL_LEN_IN: usize = 1 << M_FINAL_IN; // 16

pub const LOG_N1_IN: usize = LOG_N0_IN - 1;  // 22 (domainShrink = [1])
pub const LB1_IN: usize = LOG_N1_IN - M1_IN; // 14

pub const TREE0_H: usize = LOG_N0_IN - K0_IN; // 18
pub const TREE1_H: usize = LOG_N1_IN - K1_IN; // 18
pub const MERKLE4_DEPTH: usize = 9;           // 4^9 = 2^18 = 262,144 leaves

pub const LEAF0_ELEMS: usize = 1 << K0_IN; // 32 base F
pub const LEAF1_ELEMS: usize = 1 << K1_IN; // 16 EF (= 48 base F)
pub const SALT_ELEMS: usize = 2;           // 2 base F (16 B)

pub const Q0_IN: usize = 23;
pub const Q1_IN: usize = 17;

pub const DEG_ZC: usize = 8;
pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 57 EFs
pub const N_LIBRA_SH: usize = 1 + LOG_ROWS * 2;      // 15 EFs

/// Fixed `INNER_CHAL` canonical Goldilocks element count and byte length (`SPEC.md` §5 + `col_eval[32]` + `next_eval[11]`).
pub const INNER_CHAL_ELEMS: usize = 351;
pub const INNER_CHAL_BYTES: usize = INNER_CHAL_ELEMS * 8; // 2,808 B

// Exact `INNER_CHAL` element offsets (for Agent B outer AIR and Agent C/D CashVM)
pub const CHAL_OFF_RT0: usize = 0;         // 5 F
pub const CHAL_OFF_RT1: usize = 5;         // 5 F
pub const CHAL_OFF_A_FINAL: usize = 10;    // 48 F (16 EF)
pub const CHAL_OFF_ALPHAS0: usize = 58;    // 15 F (5 EF)
pub const CHAL_OFF_ALPHAS1: usize = 73;    // 12 F (4 EF)
pub const CHAL_OFF_ALPHAS_FIN: usize = 85; // 12 F (4 EF)
pub const CHAL_OFF_OOD_Z1: usize = 97;     // 3 F
pub const CHAL_OFF_OOD_Y1: usize = 100;    // 3 F
pub const CHAL_OFF_GAMMA0: usize = 103;    // 3 F
pub const CHAL_OFF_SUM_S0: usize = 106;    // 3 F
pub const CHAL_OFF_SUM_W0: usize = 109;    // 3 F
pub const CHAL_OFF_SUM_S1: usize = 112;    // 3 F (0 in 2-round Gate 2a)
pub const CHAL_OFF_SUM_W1: usize = 115;    // 3 F (0 in 2-round Gate 2a)
pub const CHAL_OFF_SC_CHALS: usize = 118;  // 64 F: r_zc(21), r_sh(21), alpha_air(3), gamma_col(3), beta_sh(3), eta(3), rho_zc(3), rho_sh(3), pad(4)
pub const CHAL_OFF_Q0_IDX: usize = 182;    // 23 F
pub const CHAL_OFF_Q1_IDX: usize = 205;    // 17 F
pub const CHAL_OFF_COL_EVAL: usize = 222;  // 96 F (32 EF: inner zerocheck col_eval[0..32])
pub const CHAL_OFF_NEXT_EVAL: usize = 318; // 33 F (11 EF: inner shift next_eval[0..11])

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct InnerWhirConfig {
    pub fold_pow: [u32; 2],
    pub query_pow: [u32; 2],
}

impl InnerWhirConfig {
    /// Production 131.84-bit conservative `[BCIKS20]` Johnson soundness (`SPEC.md` §3).
    pub const PROD_128: Self = Self { fold_pow: [21, 19], query_pow: [20, 18] };
    /// Fast development / test config (`--pow 8`).
    pub const DEV_POW8: Self = Self { fold_pow: [8, 8], query_pow: [8, 8] };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { fold_pow: [bits, bits], query_pow: [bits, bits] }
    }

    /// 10 canonical Goldilocks header elements absorbed at start of `Gl20Transcript`.
    pub fn header_elems(&self) -> [F; 10] {
        [
            F(M0_IN as u64),
            F(LB0_IN as u64),
            F(K0_IN as u64),
            F(K1_IN as u64),
            F(Q0_IN as u64),
            F(Q1_IN as u64),
            F(self.fold_pow[0] as u64),
            F(self.fold_pow[1] as u64),
            F(self.query_pow[0] as u64),
            F(self.query_pow[1] as u64),
        ]
    }
}

/// Canonical 20-element Goldilocks encoding of `PUB96 || CTX`:
/// `prog_hash` as 8×`u32le` (`< 2^32 < P`, strictly bijective) + `state_in[4]` + `state_out[4]` + `ctx[4]`.
pub fn statement_elems(pub_in: &PublicInputs) -> [F; 20] {
    let mut out = [F::ZERO; 20];
    for k in 0..8 {
        let w = u32::from_le_bytes(pub_in.prog_hash[4 * k..4 * k + 4].try_into().unwrap());
        out[k] = F(w as u64);
    }
    out[8..12].copy_from_slice(&pub_in.state_in);
    out[12..16].copy_from_slice(&pub_in.state_out);
    out[16..20].copy_from_slice(&pub_in.ctx);
    out
}

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"rec1-g2a-in-seed");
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

pub fn pow_vec_ef(u: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(cur);
        cur = cur.square();
    }
    out
}

pub fn pow_vec_base(u: F, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(EF::from_base(cur));
        cur = cur.square();
    }
    out
}

pub fn eval_poly_ef(c: &[EF], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.mul(x).add(coeff);
    }
    acc
}

pub fn eval_poly_at_base(c: &[EF], x: F) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.scale(x).add(coeff);
    }
    acc
}

pub fn eval_mono_mle(a: &[EF], pt: &[EF]) -> EF {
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

/// Fold a 32-element base-field leaf (`K0_IN = 5`) at `leaf_idx` in domain `LOG_N0_IN = 23`.
/// Also returns all intermediate fold layer vectors `[len=16, len=8, len=4, len=2, len=1]` for trace recording.
pub fn fold_leaf_base_k5_traced(
    leaf: &[F; LEAF0_ELEMS],
    leaf_idx: usize,
    alphas: &[EF; K0_IN],
) -> (EF, Vec<Vec<EF>>) {
    let w_n0_inv = F::two_adic_generator(LOG_N0_IN).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);
    let mut layers = Vec::with_capacity(K0_IN);

    let w5_inv = F::two_adic_generator(K0_IN).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = vec![EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w5_inv.pow(bitrev(m, K0_IN - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    layers.push(cur.clone());
    y_base_inv = y_base_inv.square();

    for s in 1..K0_IN {
        let pairs = 1 << (K0_IN - 1 - s);
        let w_inv = F::two_adic_generator(K0_IN - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K0_IN - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

pub fn fold_leaf_base_k5(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0_IN]) -> EF {
    fold_leaf_base_k5_traced(leaf, leaf_idx, alphas).0
}

/// Fold a 16-element EF leaf (`K1_IN = 4`) at `leaf_idx` in domain `LOG_N1_IN = 22`.
pub fn fold_leaf_ef_k4_traced(
    leaf: &[EF; LEAF1_ELEMS],
    leaf_idx: usize,
    alphas: &[EF; K1_IN],
) -> (EF, Vec<Vec<EF>>) {
    let w_n1_inv = F::two_adic_generator(LOG_N1_IN).inv();
    let mut y_base_inv = w_n1_inv.pow(leaf_idx as u64);
    let mut layers = Vec::with_capacity(K1_IN);
    let mut cur = leaf.to_vec();

    for s in 0..K1_IN {
        let pairs = 1 << (K1_IN - 1 - s);
        let w_inv = F::two_adic_generator(K1_IN - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K1_IN - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

pub fn fold_leaf_ef_k4(leaf: &[EF; LEAF1_ELEMS], leaf_idx: usize, alphas: &[EF; K1_IN]) -> EF {
    fold_leaf_ef_k4_traced(leaf, leaf_idx, alphas).0
}

/// Evaluate analytic weight `w0(z)` at `z in F_{p^3}^{13}` for `MiniVM-G1` (identical to `minivm-v2`).
pub fn eval_w0_minivm(
    z: &[EF; M0_IN],
    r_zc: &[EF; LOG_ROWS],
    r_sh: &[EF; LOG_ROWS],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let z_row: [EF; LOG_ROWS] = z[1..8].try_into().unwrap();
    let one_m_z0 = EF::ONE.sub(z[0]);

    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..5 {
        let zb = z[8 + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    // NEXT_COLS = 0..11 (0..7 plus 8, 9, 10)
    let b1 = beta_sh;
    let b2 = b1.square();
    let b3 = b1.mul(b2);
    let b4 = b2.square();
    let b8 = b4.square();
    let p01 = EF::ONE
        .sub(z[8])
        .add(b1.mul(z[8]))
        .mul(EF::ONE.sub(z[9]).add(b2.mul(z[9])));
    let p2 = EF::ONE.sub(z[10]).add(b4.mul(z[10]));
    let lo8 = EF::ONE.sub(z[11]).mul(EF::ONE.sub(z[12])).mul(p01).mul(p2);
    let hi3 = b8
        .mul(EF::ONE.sub(z[10]))
        .mul(z[11])
        .mul(EF::ONE.sub(z[12]))
        .mul(p01.sub(b3.mul(z[8]).mul(z[9])));
    let col_w_beta = lo8.add(hi3);

    let eq_r_z = eval_eq(r_zc, &z_row);
    let eq_rp_z = eval_eq(r_sh, &z_row);
    let wit_part = one_m_z0.mul(
        eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))),
    );

    let mid_zero = EF::ONE.sub(z[3]).mul(EF::ONE.sub(z[4])).mul(EF::ONE.sub(z[5]));
    let lane_w = EF::ONE
        .sub(z[1])
        .mul(EF::ONE.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(EF::ONE.sub(z[2])))
        .add(EF::U2.mul(EF::ONE.sub(z[1])).mul(z[2]));
    let eq6 = build_eq_table(&z[6..12]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    let mut zc_acc = eq6[0].mul(eta2.scale(F(128)).add(eta3));
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let coeff = eta2.scale(F(64)).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq6[k].mul(coeff));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }

    let mut sh_acc = eq6[0].mul(eta4.scale(F(128)).add(eta5));
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq6[ks].mul(eta4.scale(F(64)).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq6[ks + 1].mul(eta4.scale(F(64)).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = z[0]
        .mul(mid_zero)
        .mul(lane_w)
        .mul(EF::ONE.sub(z[12]).mul(zc_acc).add(z[12].mul(sh_acc)));

    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF; N_LIBRA_ZC], r: &[EF; LOG_ROWS]) -> EF {
    let mut acc = a[0];
    let mut k = 1;
    for i in 0..LOG_ROWS {
        let mut pw = r[i];
        for _d in 1..=DEG_ZC {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(r[i]);
            k += 1;
        }
    }
    acc
}

fn eval_libra_sh(b: &[EF; N_LIBRA_SH], rp: &[EF; LOG_ROWS]) -> EF {
    let mut acc = b[0];
    let mut k = 1;
    for i in 0..LOG_ROWS {
        acc = acc.add(b[k].mul(rp[i])).add(b[k + 1].mul(rp[i].square()));
        k += 2;
    }
    acc
}

// ===================================================================== Proof, INNER_CHAL & Trace Types

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree0Opening {
    pub leaf: [F; LEAF0_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub sibs: [[Digest5; 3]; MERKLE4_DEPTH],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree1Opening {
    pub leaf: [EF; LEAF1_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub sibs: [[Digest5; 3]; MERKLE4_DEPTH],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerProof {
    pub rt0_in: Digest5,
    pub h_zc: EF,
    pub zc_sc: [[EF; DEG_ZC]; LOG_ROWS],
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    pub v_g_zc: EF,
    pub h_sh: EF,
    pub sh_sc: [[EF; 2]; LOG_ROWS],
    pub sigma_shift: EF,
    pub v_g_sh: EF,
    pub r0_sc: [[EF; 2]; K0_IN],
    pub r0_pow: [u64; K0_IN],
    pub rt1_in: Digest5,
    pub ood_y1: EF,
    pub q0_pow: u64,
    pub r1_sc: [[EF; 2]; K1_IN],
    pub r1_pow: [u64; K1_IN],
    pub a_final_in: [EF; FINAL_LEN_IN],
    pub fin_sc: [[EF; 2]; M_FINAL_IN],
    pub q1_pow: u64,
    pub tree0_openings: Vec<Tree0Opening>,
    pub tree1_openings: Vec<Tree1Opening>,
}

impl InnerProof {
    pub fn to_bytes(&self, cfg: InnerWhirConfig) -> Vec<u8> {
        let mut out = Vec::with_capacity(64_000);
        let push_f = |o: &mut Vec<u8>, v: F| o.extend_from_slice(&v.to_le_bytes());
        let push_d = |o: &mut Vec<u8>, d: &Digest5| {
            for &x in d { push_f(o, x); }
        };
        let push_ef = |o: &mut Vec<u8>, v: EF| o.extend_from_slice(&v.to_le_bytes());

        push_d(&mut out, &self.rt0_in);
        push_ef(&mut out, self.h_zc);
        for r in 0..LOG_ROWS {
            for k in 0..DEG_ZC { push_ef(&mut out, self.zc_sc[r][k]); }
        }
        for c in 0..N_COLS { push_ef(&mut out, self.col_eval[c]); }
        for j in 0..N_NEXT { push_ef(&mut out, self.next_eval[j]); }
        push_ef(&mut out, self.v_g_zc);
        push_ef(&mut out, self.h_sh);
        for r in 0..LOG_ROWS {
            push_ef(&mut out, self.sh_sc[r][0]);
            push_ef(&mut out, self.sh_sc[r][1]);
        }
        push_ef(&mut out, self.sigma_shift);
        push_ef(&mut out, self.v_g_sh);

        for s in 0..K0_IN {
            push_ef(&mut out, self.r0_sc[s][0]);
            push_ef(&mut out, self.r0_sc[s][1]);
            if cfg.fold_pow[0] > 0 {
                out.extend_from_slice(&self.r0_pow[s].to_le_bytes());
            }
        }
        push_d(&mut out, &self.rt1_in);
        push_ef(&mut out, self.ood_y1);
        if cfg.query_pow[0] > 0 {
            out.extend_from_slice(&self.q0_pow.to_le_bytes());
        }
        for s in 0..K1_IN {
            push_ef(&mut out, self.r1_sc[s][0]);
            push_ef(&mut out, self.r1_sc[s][1]);
            if cfg.fold_pow[1] > 0 {
                out.extend_from_slice(&self.r1_pow[s].to_le_bytes());
            }
        }
        for i in 0..FINAL_LEN_IN { push_ef(&mut out, self.a_final_in[i]); }
        for s in 0..M_FINAL_IN {
            push_ef(&mut out, self.fin_sc[s][0]);
            push_ef(&mut out, self.fin_sc[s][1]);
        }
        if cfg.query_pow[1] > 0 {
            out.extend_from_slice(&self.q1_pow.to_le_bytes());
        }
        for op in &self.tree0_openings {
            for &v in &op.leaf { push_f(&mut out, v); }
            for &v in &op.salt { push_f(&mut out, v); }
            for lvl in 0..MERKLE4_DEPTH {
                for c in 0..3 { push_d(&mut out, &op.sibs[lvl][c]); }
            }
        }
        for op in &self.tree1_openings {
            for &v in &op.leaf { push_ef(&mut out, v); }
            for &v in &op.salt { push_f(&mut out, v); }
            for lvl in 0..MERKLE4_DEPTH {
                for c in 0..3 { push_d(&mut out, &op.sibs[lvl][c]); }
            }
        }
        out
    }

    pub fn from_bytes(raw: &[u8], cfg: InnerWhirConfig) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            if *pos + n > raw.len() {
                return Err("InnerProof truncated".into());
            }
            let s = &raw[*pos..*pos + n];
            *pos += n;
            Ok(s)
        };
        let read_f = |pos: &mut usize| -> Result<F, String> {
            let b = take(pos, 8)?;
            F::from_le_bytes_checked(b).ok_or_else(|| "non-canonical F >= P".into())
        };
        let read_d = |pos: &mut usize| -> Result<Digest5, String> {
            Ok([read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?])
        };
        let read_ef = |pos: &mut usize| -> Result<EF, String> {
            let b = take(pos, 24)?;
            EF::from_le_bytes_checked(b).ok_or_else(|| "non-canonical EF >= P".into())
        };
        let read_u64 = |pos: &mut usize| -> Result<u64, String> {
            Ok(u64::from_le_bytes(take(pos, 8)?.try_into().unwrap()))
        };

        let rt0_in = read_d(&mut pos)?;
        let h_zc = read_ef(&mut pos)?;
        let mut zc_sc = [[EF::ZERO; DEG_ZC]; LOG_ROWS];
        for r in 0..LOG_ROWS {
            for k in 0..DEG_ZC { zc_sc[r][k] = read_ef(&mut pos)?; }
        }
        let mut col_eval = [EF::ZERO; N_COLS];
        for c in 0..N_COLS { col_eval[c] = read_ef(&mut pos)?; }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for j in 0..N_NEXT { next_eval[j] = read_ef(&mut pos)?; }
        let v_g_zc = read_ef(&mut pos)?;
        let h_sh = read_ef(&mut pos)?;
        let mut sh_sc = [[EF::ZERO; 2]; LOG_ROWS];
        for r in 0..LOG_ROWS {
            sh_sc[r] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
        }
        let sigma_shift = read_ef(&mut pos)?;
        let v_g_sh = read_ef(&mut pos)?;

        let mut r0_sc = [[EF::ZERO; 2]; K0_IN];
        let mut r0_pow = [0u64; K0_IN];
        for s in 0..K0_IN {
            r0_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
            if cfg.fold_pow[0] > 0 {
                r0_pow[s] = read_u64(&mut pos)?;
            }
        }
        let rt1_in = read_d(&mut pos)?;
        let ood_y1 = read_ef(&mut pos)?;
        let q0_pow = if cfg.query_pow[0] > 0 { read_u64(&mut pos)? } else { 0 };

        let mut r1_sc = [[EF::ZERO; 2]; K1_IN];
        let mut r1_pow = [0u64; K1_IN];
        for s in 0..K1_IN {
            r1_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
            if cfg.fold_pow[1] > 0 {
                r1_pow[s] = read_u64(&mut pos)?;
            }
        }
        let mut a_final_in = [EF::ZERO; FINAL_LEN_IN];
        for i in 0..FINAL_LEN_IN { a_final_in[i] = read_ef(&mut pos)?; }
        let mut fin_sc = [[EF::ZERO; 2]; M_FINAL_IN];
        for s in 0..M_FINAL_IN {
            fin_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
        }
        let q1_pow = if cfg.query_pow[1] > 0 { read_u64(&mut pos)? } else { 0 };

        let mut tree0_openings = Vec::with_capacity(Q0_IN);
        for _ in 0..Q0_IN {
            let mut leaf = [F::ZERO; LEAF0_ELEMS];
            for i in 0..LEAF0_ELEMS { leaf[i] = read_f(&mut pos)?; }
            let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
            let mut sibs = [[[F::ZERO; 5]; 3]; MERKLE4_DEPTH];
            for lvl in 0..MERKLE4_DEPTH {
                for c in 0..3 { sibs[lvl][c] = read_d(&mut pos)?; }
            }
            tree0_openings.push(Tree0Opening { leaf, salt, sibs });
        }
        let mut tree1_openings = Vec::with_capacity(Q1_IN);
        for _ in 0..Q1_IN {
            let mut leaf = [EF::ZERO; LEAF1_ELEMS];
            for i in 0..LEAF1_ELEMS { leaf[i] = read_ef(&mut pos)?; }
            let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
            let mut sibs = [[[F::ZERO; 5]; 3]; MERKLE4_DEPTH];
            for lvl in 0..MERKLE4_DEPTH {
                for c in 0..3 { sibs[lvl][c] = read_d(&mut pos)?; }
            }
            tree1_openings.push(Tree1Opening { leaf, salt, sibs });
        }
        if pos != raw.len() {
            return Err(format!("trailing bytes in InnerProof: {}", raw.len() - pos));
        }

        Ok(Self {
            rt0_in,
            h_zc,
            zc_sc,
            col_eval,
            next_eval,
            v_g_zc,
            h_sh,
            sh_sc,
            sigma_shift,
            v_g_sh,
            r0_sc,
            r0_pow,
            rt1_in,
            ood_y1,
            q0_pow,
            r1_sc,
            r1_pow,
            a_final_in,
            fin_sc,
            q1_pow,
            tree0_openings,
            tree1_openings,
        })
    }
}

/// Canonical `INNER_CHAL` ROM carried on `IN 2` (Push 2) of the outer BCH-2026 tx (`SPEC.md` §5).
/// Serializes to exact `222` canonical `u64le` Goldilocks elements (`< P`) = `1,776 B`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerChal {
    pub rt0_in: Digest5,
    pub rt1_in: Digest5,
    pub a_final_in: [EF; FINAL_LEN_IN],
    pub alphas_0: [EF; K0_IN],
    pub alphas_1: [EF; K1_IN],
    pub alphas_fin: [EF; M_FINAL_IN],
    pub ood_z1: EF,
    pub ood_y1: EF,
    pub gamma_0: EF,
    pub sum_s0: EF,
    pub sum_w0: EF,
    pub sum_s1: EF,
    pub sum_w1: EF,
    pub r_zc: [EF; LOG_ROWS],
    pub r_sh: [EF; LOG_ROWS],
    pub alpha_air: EF,
    pub gamma_col: EF,
    pub beta_sh: EF,
    pub eta: EF,
    pub rho_zc: EF,
    pub rho_sh: EF,
    pub pad: [F; 4],
    pub q0_idx: [usize; Q0_IN],
    pub q1_idx: [usize; Q1_IN],
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
}

impl InnerChal {
    pub fn to_elems(&self) -> [F; INNER_CHAL_ELEMS] {
        let mut out = [F::ZERO; INNER_CHAL_ELEMS];
        let mut p = 0usize;
        let push_f = |out: &mut [F; INNER_CHAL_ELEMS], p: &mut usize, v: F| {
            out[*p] = v;
            *p += 1;
        };
        let push_ef = |out: &mut [F; INNER_CHAL_ELEMS], p: &mut usize, v: EF| {
            out[*p] = v.0[0];
            out[*p + 1] = v.0[1];
            out[*p + 2] = v.0[2];
            *p += 3;
        };

        assert_eq!(p, CHAL_OFF_RT0);
        for &v in &self.rt0_in { push_f(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_RT1);
        for &v in &self.rt1_in { push_f(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_A_FINAL);
        for &v in &self.a_final_in { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_ALPHAS0);
        for &v in &self.alphas_0 { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_ALPHAS1);
        for &v in &self.alphas_1 { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_ALPHAS_FIN);
        for &v in &self.alphas_fin { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_OOD_Z1);
        push_ef(&mut out, &mut p, self.ood_z1);
        assert_eq!(p, CHAL_OFF_OOD_Y1);
        push_ef(&mut out, &mut p, self.ood_y1);
        assert_eq!(p, CHAL_OFF_GAMMA0);
        push_ef(&mut out, &mut p, self.gamma_0);
        assert_eq!(p, CHAL_OFF_SUM_S0);
        push_ef(&mut out, &mut p, self.sum_s0);
        assert_eq!(p, CHAL_OFF_SUM_W0);
        push_ef(&mut out, &mut p, self.sum_w0);
        assert_eq!(p, CHAL_OFF_SUM_S1);
        push_ef(&mut out, &mut p, self.sum_s1);
        assert_eq!(p, CHAL_OFF_SUM_W1);
        push_ef(&mut out, &mut p, self.sum_w1);
        assert_eq!(p, CHAL_OFF_SC_CHALS);
        for &v in &self.r_zc { push_ef(&mut out, &mut p, v); }
        for &v in &self.r_sh { push_ef(&mut out, &mut p, v); }
        push_ef(&mut out, &mut p, self.alpha_air);
        push_ef(&mut out, &mut p, self.gamma_col);
        push_ef(&mut out, &mut p, self.beta_sh);
        push_ef(&mut out, &mut p, self.eta);
        push_ef(&mut out, &mut p, self.rho_zc);
        push_ef(&mut out, &mut p, self.rho_sh);
        for &v in &self.pad { push_f(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_Q0_IDX);
        for &idx in &self.q0_idx { push_f(&mut out, &mut p, F(idx as u64)); }
        assert_eq!(p, CHAL_OFF_Q1_IDX);
        for &idx in &self.q1_idx { push_f(&mut out, &mut p, F(idx as u64)); }
        assert_eq!(p, CHAL_OFF_COL_EVAL);
        for &v in &self.col_eval { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, CHAL_OFF_NEXT_EVAL);
        for &v in &self.next_eval { push_ef(&mut out, &mut p, v); }
        assert_eq!(p, INNER_CHAL_ELEMS);
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let elems = self.to_elems();
        let mut out = Vec::with_capacity(INNER_CHAL_BYTES);
        for &e in &elems {
            out.extend_from_slice(&e.to_le_bytes());
        }
        debug_assert_eq!(out.len(), INNER_CHAL_BYTES);
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, String> {
        if raw.len() != INNER_CHAL_BYTES {
            return Err(format!("INNER_CHAL len {} != {}", raw.len(), INNER_CHAL_BYTES));
        }
        let mut elems = [F::ZERO; INNER_CHAL_ELEMS];
        for i in 0..INNER_CHAL_ELEMS {
            elems[i] = F::from_le_bytes_checked(&raw[8 * i..8 * i + 8])
                .ok_or_else(|| format!("non-canonical INNER_CHAL[{}] >= P", i))?;
        }
        let mut p = 0usize;
        let read_f = |p: &mut usize| -> F { let v = elems[*p]; *p += 1; v };
        let read_ef = |p: &mut usize| -> EF {
            let v = EF([elems[*p], elems[*p + 1], elems[*p + 2]]);
            *p += 3;
            v
        };
        let rt0_in = [read_f(&mut p), read_f(&mut p), read_f(&mut p), read_f(&mut p), read_f(&mut p)];
        let rt1_in = [read_f(&mut p), read_f(&mut p), read_f(&mut p), read_f(&mut p), read_f(&mut p)];
        let mut a_final_in = [EF::ZERO; FINAL_LEN_IN];
        for v in &mut a_final_in { *v = read_ef(&mut p); }
        let mut alphas_0 = [EF::ZERO; K0_IN];
        for v in &mut alphas_0 { *v = read_ef(&mut p); }
        let mut alphas_1 = [EF::ZERO; K1_IN];
        for v in &mut alphas_1 { *v = read_ef(&mut p); }
        let mut alphas_fin = [EF::ZERO; M_FINAL_IN];
        for v in &mut alphas_fin { *v = read_ef(&mut p); }
        let ood_z1 = read_ef(&mut p);
        let ood_y1 = read_ef(&mut p);
        let gamma_0 = read_ef(&mut p);
        let sum_s0 = read_ef(&mut p);
        let sum_w0 = read_ef(&mut p);
        let sum_s1 = read_ef(&mut p);
        let sum_w1 = read_ef(&mut p);
        let mut r_zc = [EF::ZERO; LOG_ROWS];
        for v in &mut r_zc { *v = read_ef(&mut p); }
        let mut r_sh = [EF::ZERO; LOG_ROWS];
        for v in &mut r_sh { *v = read_ef(&mut p); }
        let alpha_air = read_ef(&mut p);
        let gamma_col = read_ef(&mut p);
        let beta_sh = read_ef(&mut p);
        let eta = read_ef(&mut p);
        let rho_zc = read_ef(&mut p);
        let rho_sh = read_ef(&mut p);
        let pad = [read_f(&mut p), read_f(&mut p), read_f(&mut p), read_f(&mut p)];
        let mut q0_idx = [0usize; Q0_IN];
        for q in &mut q0_idx {
            let v = read_f(&mut p).0;
            if v >= (1u64 << TREE0_H) {
                return Err(format!("q0_idx {} >= 2^{}", v, TREE0_H));
            }
            *q = v as usize;
        }
        let mut q1_idx = [0usize; Q1_IN];
        for q in &mut q1_idx {
            let v = read_f(&mut p).0;
            if v >= (1u64 << TREE1_H) {
                return Err(format!("q1_idx {} >= 2^{}", v, TREE1_H));
            }
            *q = v as usize;
        }
        let mut col_eval = [EF::ZERO; N_COLS];
        for v in &mut col_eval { *v = read_ef(&mut p); }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for v in &mut next_eval { *v = read_ef(&mut p); }
        assert_eq!(p, INNER_CHAL_ELEMS);
        Ok(Self {
            rt0_in,
            rt1_in,
            a_final_in,
            alphas_0,
            alphas_1,
            alphas_fin,
            ood_z1,
            ood_y1,
            gamma_0,
            sum_s0,
            sum_w0,
            sum_s1,
            sum_w1,
            r_zc,
            r_sh,
            alpha_air,
            gamma_col,
            beta_sh,
            eta,
            rho_zc,
            rho_sh,
            pad,
            q0_idx,
            q1_idx,
            col_eval,
            next_eval,
        })
    }
}

/// Recorded single sumcheck round step (for Agent B outer AIR witness generation).
#[derive(Clone, Debug)]
pub struct SumcheckStepTrace {
    pub claim_in: EF,
    pub full_coeffs: Vec<EF>,
    pub challenge: EF,
    pub claim_out: EF,
}

/// Recorded PoW verification step (`bits` low bits of `state0_out` == 0).
#[derive(Clone, Debug)]
pub struct PowCheckTrace {
    pub label: &'static str,
    pub bits: u32,
    pub nonce: u64,
    pub state0_out: F,
}

#[derive(Clone, Debug)]
pub struct Tree0QueryTrace {
    pub query_pos: usize,
    pub leaf_idx: usize,
    pub leaf: [F; LEAF0_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub leaf_digest: Digest5,
    pub leaf_perms: Vec<PermRecord>,
    pub merkle_perms: Vec<PermRecord>,
    pub fold_layers: Vec<Vec<EF>>,
    pub folded_val: EF,
    pub u_j: F,
    pub eq_u_z1: EF,
    pub gamma_pow: EF,
    pub acc_s0: EF,
    pub acc_w0: EF,
}

#[derive(Clone, Debug)]
pub struct Tree1QueryTrace {
    pub query_pos: usize,
    pub leaf_idx: usize,
    pub leaf: [EF; LEAF1_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub leaf_digest: Digest5,
    pub leaf_perms: Vec<PermRecord>,
    pub merkle_perms: Vec<PermRecord>,
    pub fold_layers: Vec<Vec<EF>>,
    pub folded_val: EF,
    pub u_j: F,
    pub a_final_eval: EF,
}

/// Complete verification trace emitted by `verify_inner_proof`, containing EVERY intermediate
/// `DM-GL20` permutation, sumcheck step, PoW check, fold layer, and terminal value needed by
/// Agent B to directly populate the `8,192 × 64` outer recursive AIR trace.
#[derive(Clone, Debug)]
pub struct InnerVerificationTrace {
    pub inner_chal: InnerChal,
    pub inner_chal_bytes: Vec<u8>,
    pub tau: [EF; LOG_STEPS],
    pub transcript_perms: Vec<PermRecord>,
    pub pow_checks: Vec<PowCheckTrace>,
    pub zc_steps: Vec<SumcheckStepTrace>,
    pub sh_steps: Vec<SumcheckStepTrace>,
    pub r0_steps: Vec<SumcheckStepTrace>,
    pub r1_steps: Vec<SumcheckStepTrace>,
    pub fin_steps: Vec<SumcheckStepTrace>,
    pub eq6_val: EF,
    pub air_eval: EF,
    pub t_shift_val: EF,
    pub sigma_loc: EF,
    pub whir_claim_init: EF,
    pub whir_claim_post_r0: EF,
    pub whir_claim_post_combine: EF,
    pub whir_claim_final: EF,
    pub w0_val: EF,
    pub w_ood_val: EF,
    pub w_final_val: EF,
    pub f_fin_val: EF,
    pub tree0_queries: Vec<Tree0QueryTrace>,
    pub tree1_queries: Vec<Tree1QueryTrace>,
    pub total_dm_gl20_perms: usize,
    pub total_ef3_muls: usize,
}

// ===================================================================== Streaming 4-ary Merkle Builders

fn build_tree0_4ary(f0_mono: &[F], seed32: &[u8; 32]) -> Merkle4Tree {
    let n_cosets = 1usize << LB0_IN; // 1,024
    let coset_len = 1usize << M0_IN; // 8,192
    let q_per_coset = 1usize << (M0_IN - K0_IN); // 256
    let tw = precompute_twiddles(M0_IN);
    let w_n0 = F::two_adic_generator(LOG_N0_IN);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1 << TREE0_H];

    let process_range = |start: usize, end: usize| -> Vec<(usize, Vec<Digest5>)> {
        let mut buf = vec![F::ZERO; coset_len];
        let mut local = Vec::with_capacity(end - start);
        let mut leaf_in = [F::ZERO; LEAF0_ELEMS + SALT_ELEMS];
        let mut shift = w_n0.pow(start as u64);
        for k in start..end {
            eval_coset_base(f0_mono, M0_IN, shift, &tw, &mut buf);
            let mut digests_k = vec![[F::ZERO; 5]; q_per_coset];
            for q in 0..q_per_coset {
                let leaf_idx = (q << LB0_IN) | k;
                for pos in 0..LEAF0_ELEMS {
                    let j = bitrev(pos, K0_IN);
                    leaf_in[pos] = buf[q + (j << (M0_IN - K0_IN))];
                }
                let salt = leaf_salt_f2(seed32, 0, leaf_idx);
                leaf_in[LEAF0_ELEMS] = salt[0];
                leaf_in[LEAF0_ELEMS + 1] = salt[1];
                digests_k[q] = hash_leaf(&leaf_in);
            }
            local.push((k, digests_k));
            shift = shift.mul(w_n0);
        }
        local
    };

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;
    let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let pr = &process_range;
            handles.push(s.spawn(move || pr(start, end)));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (k, digests_k) in batch {
            for q in 0..q_per_coset {
                leaf_digests[(q << LB0_IN) | k] = digests_k[q];
            }
        }
    }
    Merkle4Tree::from_leaves(leaf_digests)
}

fn open_tree0_leaf(
    f0_mono: &[F],
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> ([F; LEAF0_ELEMS], [F; SALT_ELEMS]) {
    let k = leaf_idx & ((1 << LB0_IN) - 1);
    let q = leaf_idx >> LB0_IN;
    let w_n0 = F::two_adic_generator(LOG_N0_IN);
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0_IN];
    eval_coset_base(f0_mono, M0_IN, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0_IN);
        vals[pos] = buf[q + (j << (M0_IN - K0_IN))];
    }
    (vals, leaf_salt_f2(seed32, 0, leaf_idx))
}

fn build_tree1_4ary(f1_mono: &[EF], seed32: &[u8; 32]) -> Merkle4Tree {
    let n_cosets = 1usize << LB1_IN; // 16,384
    let coset_len = 1usize << M1_IN; // 256
    let q_per_coset = 1usize << (M1_IN - K1_IN); // 16
    let tw = precompute_twiddles(M1_IN);
    let w_n1 = F::two_adic_generator(LOG_N1_IN);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1 << TREE1_H];

    let process_range = |start: usize, end: usize| -> Vec<(usize, Vec<Digest5>)> {
        let mut buf = vec![EF::ZERO; coset_len];
        let mut local = Vec::with_capacity(end - start);
        let mut leaf_in = [F::ZERO; LEAF1_ELEMS * 3 + SALT_ELEMS];
        let mut shift = w_n1.pow(start as u64);
        for c in start..end {
            eval_coset_ef(f1_mono, M1_IN, shift, &tw, &mut buf);
            let mut digests_c = vec![[F::ZERO; 5]; q_per_coset];
            for q in 0..q_per_coset {
                let leaf_idx = (q << LB1_IN) | c;
                for pos in 0..LEAF1_ELEMS {
                    let j = bitrev(pos, K1_IN);
                    let v = buf[q + (j << (M1_IN - K1_IN))];
                    leaf_in[3 * pos] = v.0[0];
                    leaf_in[3 * pos + 1] = v.0[1];
                    leaf_in[3 * pos + 2] = v.0[2];
                }
                let salt = leaf_salt_f2(seed32, 1, leaf_idx);
                leaf_in[LEAF1_ELEMS * 3] = salt[0];
                leaf_in[LEAF1_ELEMS * 3 + 1] = salt[1];
                digests_c[q] = hash_leaf(&leaf_in);
            }
            local.push((c, digests_c));
            shift = shift.mul(w_n1);
        }
        local
    };

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;
    let results: Vec<Vec<(usize, Vec<Digest5>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let pr = &process_range;
            handles.push(s.spawn(move || pr(start, end)));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (c, digests_c) in batch {
            for q in 0..q_per_coset {
                leaf_digests[(q << LB1_IN) | c] = digests_c[q];
            }
        }
    }
    Merkle4Tree::from_leaves(leaf_digests)
}

fn open_tree1_leaf(
    f1_mono: &[EF],
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> ([EF; LEAF1_ELEMS], [F; SALT_ELEMS]) {
    let c = leaf_idx & ((1 << LB1_IN) - 1);
    let q = leaf_idx >> LB1_IN;
    let w_n1 = F::two_adic_generator(LOG_N1_IN);
    let shift = w_n1.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << M1_IN];
    eval_coset_ef(f1_mono, M1_IN, shift, tw, &mut buf);
    let mut vals = [EF::ZERO; LEAF1_ELEMS];
    for pos in 0..LEAF1_ELEMS {
        let j = bitrev(pos, K1_IN);
        vals[pos] = buf[q + (j << (M1_IN - K1_IN))];
    }
    (vals, leaf_salt_f2(seed32, 1, leaf_idx))
}

// ===================================================================== Inner Prover

pub fn prove_inner_with_seed32(
    trace_raw: &[F],
    prog: &Program,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: InnerWhirConfig,
) -> InnerProof {
    assert_eq!(trace_raw.len(), N_COLS * N_ROWS);
    assert_eq!(prog.hash, pub_in.prog_hash, "Program hash mismatch");

    // 0. Apply B2 row blinding (rows 64..127) and B1/B3 randomizer half (X_0 = 1)
    let mut trace = trace_raw.to_vec();
    let mut row_rand = vec![F::ZERO; N_COLS * 64];
    fill_randomizer(seed32, b"ROWB", &mut row_rand);
    for col in 0..N_COLS {
        for s in 0..64 {
            trace[col * N_ROWS + 64 + s] = row_rand[col * 64 + s];
        }
    }

    let mut mask_rand = vec![F::ZERO; 1 << (M0_IN - 1)];
    fill_randomizer(seed32, b"MASK", &mut mask_rand);

    let mut f0_evals = vec![F::ZERO; 1 << M0_IN];
    for col in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx_wit = (col << LOG_ROWS) | row;
            f0_evals[2 * idx_wit] = trace[col * N_ROWS + row];
        }
    }
    for idx_r in 0..(1 << (M0_IN - 1)) {
        f0_evals[2 * idx_r + 1] = mask_rand[idx_r];
    }

    let mut a_zc = [EF::ZERO; N_LIBRA_ZC];
    for k in 0..N_LIBRA_ZC {
        a_zc[k] = EF([
            mask_rand[(k << 5) | 0],
            mask_rand[(k << 5) | 1],
            mask_rand[(k << 5) | 2],
        ]);
    }
    let mut b_sh = [EF::ZERO; N_LIBRA_SH];
    for k in 0..N_LIBRA_SH {
        b_sh[k] = EF([
            mask_rand[((64 + k) << 5) | 0],
            mask_rand[((64 + k) << 5) | 1],
            mask_rand[((64 + k) << 5) | 2],
        ]);
    }

    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0_IN);
    let tree0 = build_tree0_4ary(&f0_mono, seed32);
    let rt0_in = tree0.root();

    let mut tr = Gl20Transcript::init();
    tr.absorb(&cfg.header_elems());
    tr.absorb(&statement_elems(pub_in));
    tr.absorb_digest(&rt0_in);

    // 1. Outer Zerocheck (7 rounds, deg 8) with Libra mask
    let mut h_zc = a_zc[0].scale(F(128));
    for k in 1..N_LIBRA_ZC {
        h_zc = h_zc.add(a_zc[k].scale(F(64)));
    }
    tr.absorb_ef(h_zc);

    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_STEPS];
    for i in 0..LOG_STEPS {
        tau[i] = tr.squeeze_ef();
    }
    let rho_zc = tr.squeeze_ef();

    let eq_tau6 = build_eq_table(&tau);
    let mut eq_tau: Vec<EF> = (0..N_ROWS).map(|row| eq_tau6[row & 63]).collect();
    let mut col_cur: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..N_ROWS).map(|r| EF::from_base(trace[c * N_ROWS + r])).collect())
        .collect();
    let mut next_cur: Vec<Vec<EF>> = (0..N_NEXT)
        .map(|j| {
            let c = NEXT_COLS[j];
            (0..N_ROWS).map(|r| EF::from_base(trace[c * N_ROWS + shift_row(r)])).collect()
        })
        .collect();

    let t_vals = [F(0), F(1), F(2), F(3), F(4), F(5), F(6), F(7), F(8)];
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_claim = rho_zc.mul(h_zc);
    let mut libra_past = a_zc[0];
    let mut zc_sc = [[EF::ZERO; DEG_ZC]; LOG_ROWS];

    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let mut evals9 = [EF::ZERO; 9];

        let mut future_sum = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            for d in 0..DEG_ZC {
                future_sum = future_sum.add(a_zc[1 + DEG_ZC * j + d]);
            }
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = libra_past.scale(scale_cur);

        for (ti, &tv) in t_vals.iter().enumerate() {
            let mut sum = EF::ZERO;
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let lerp = |arr: &[EF]| -> EF { arr[i0].add(arr[i1].sub(arr[i0]).scale(tv)) };

                let eq_v = lerp(&eq_tau);
                let mut r_pt = [EF::ZERO; LOG_ROWS];
                for k in 0..round {
                    r_pt[k] = r_zc[k];
                }
                r_pt[round] = EF::from_base(tv);
                for k in (round + 1)..LOG_ROWS {
                    let bit = (b >> (k - round - 1)) & 1;
                    r_pt[k] = if bit == 1 { EF::ONE } else { EF::ZERO };
                }

                let mut cv = [EF::ZERO; N_COLS];
                for c in 0..N_COLS { cv[c] = lerp(&col_cur[c]); }
                let mut nv = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT { nv[j] = lerp(&next_cur[j]); }

                let air_v = eval_minivm_air(
                    &r_pt, &cv, &nv, prog, &pub_in.state_in, &pub_in.state_out, alpha_air,
                );
                sum = sum.add(eq_v.mul(air_v));
            }

            let mut cur_t = EF::ZERO;
            let mut tp = tv;
            for d in 0..DEG_ZC {
                cur_t = cur_t.add(a_zc[1 + DEG_ZC * round + d].scale(tp));
                tp = tp.mul(tv);
            }
            let g_sum = past_scaled.add(cur_t.scale(scale_cur)).add(future_scaled);
            evals9[ti] = sum.add(rho_zc.mul(g_sum));
        }

        let coeffs = interp_deg8(&evals9);
        let send_c = [
            coeffs[0], coeffs[2], coeffs[3], coeffs[4],
            coeffs[5], coeffs[6], coeffs[7], coeffs[8],
        ];
        zc_sc[round] = send_c;
        tr.absorb_efs(&send_c);

        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..8 { c1 = c1.sub(send_c[i]); }
        let full_c = [
            send_c[0], c1, send_c[1], send_c[2], send_c[3],
            send_c[4], send_c[5], send_c[6], send_c[7],
        ];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);

        let mut rp = ri;
        for d in 0..DEG_ZC {
            libra_past = libra_past.add(a_zc[1 + DEG_ZC * round + d].mul(rp));
            rp = rp.mul(ri);
        }

        let fold_vec = |v: &mut Vec<EF>| {
            let mut next = Vec::with_capacity(half);
            for b in 0..half {
                next.push(v[2 * b].add(ri.mul(v[2 * b + 1].sub(v[2 * b]))));
            }
            *v = next;
        };
        fold_vec(&mut eq_tau);
        for c in 0..N_COLS { fold_vec(&mut col_cur[c]); }
        for j in 0..N_NEXT { fold_vec(&mut next_cur[j]); }
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    let mut next_eval = [EF::ZERO; N_NEXT];
    for c in 0..N_COLS { col_eval[c] = col_cur[c][0]; }
    for j in 0..N_NEXT { next_eval[j] = next_cur[j][0]; }
    let v_g_zc = eval_libra_zc(&a_zc, &r_zc);

    let mut outer_evals = Vec::with_capacity(N_COLS + N_NEXT + 1);
    outer_evals.extend_from_slice(&col_eval);
    outer_evals.extend_from_slice(&next_eval);
    outer_evals.push(v_g_zc);
    tr.absorb_efs(&outer_evals);

    // 2. Outer Shift Sumcheck (7 rounds, deg 2) with Libra mask
    let mut h_sh = b_sh[0].scale(F(128));
    for k in 1..N_LIBRA_SH {
        h_sh = h_sh.add(b_sh[k].scale(F(64)));
    }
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

    let mut t_tab = build_shift_t_table(&r_zc);
    let mut w_beta = vec![EF::ZERO; N_ROWS];
    for row in 0..N_ROWS {
        let mut acc = EF::ZERO;
        let mut bp = EF::ONE;
        for j in 0..N_NEXT {
            acc = acc.add(bp.scale(trace[NEXT_COLS[j] * N_ROWS + row]));
            bp = bp.mul(beta_sh);
        }
        w_beta[row] = acc;
    }

    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_past = b_sh[0];
    let mut sh_sc = [[EF::ZERO; 2]; LOG_ROWS];
    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let a0 = t_tab[2 * b];
            let a1 = t_tab[2 * b + 1];
            let b0 = w_beta[2 * b];
            let b1 = w_beta[2 * b + 1];
            y0 = y0.add(a0.mul(b0));
            y1 = y1.add(a1.mul(b1));
            let a2 = a1.add(a1).sub(a0);
            let b2 = b1.add(b1).sub(b0);
            y2 = y2.add(a2.mul(b2));
        }

        let mut future_sum = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            future_sum = future_sum.add(b_sh[1 + 2 * j]).add(b_sh[2 + 2 * j]);
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = sh_past.scale(scale_cur);
        let b1c = b_sh[1 + 2 * round];
        let b2c = b_sh[2 + 2 * round];
        let g0 = past_scaled.add(future_scaled);
        let g1 = past_scaled.add(b1c.add(b2c).scale(scale_cur)).add(future_scaled);
        let g2 = past_scaled.add(b1c.scale(F(2)).add(b2c.scale(F(4))).scale(scale_cur)).add(future_scaled);

        y0 = y0.add(rho_sh.mul(g0));
        y1 = y1.add(rho_sh.mul(g1));
        y2 = y2.add(rho_sh.mul(g2));

        let coeffs = interp_deg2(y0, y1, y2);
        sh_sc[round] = [coeffs[0], coeffs[2]];
        tr.absorb_efs(&sh_sc[round]);

        let c1 = sh_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], ri);
        sh_past = sh_past.add(b1c.mul(ri)).add(b2c.mul(ri.square()));

        let mut nt = Vec::with_capacity(half);
        let mut nw = Vec::with_capacity(half);
        for b in 0..half {
            nt.push(t_tab[2 * b].add(ri.mul(t_tab[2 * b + 1].sub(t_tab[2 * b]))));
            nw.push(w_beta[2 * b].add(ri.mul(w_beta[2 * b + 1].sub(w_beta[2 * b]))));
        }
        t_tab = nt;
        w_beta = nw;
    }

    let sigma_shift = w_beta[0];
    let v_g_sh = eval_libra_sh(&b_sh, &r_sh);
    tr.absorb_efs(&[sigma_shift, v_g_sh]);

    // 3. Combine 6 claims into 1 initial WHIR claim on f0 (M0_IN = 13)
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

    let eq_r = build_eq_table(&r_zc);
    let eq_rp = build_eq_table(&r_sh);
    let mut w_cur = vec![EF::ZERO; 1 << M0_IN];
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx = 2 * ((c << LOG_ROWS) | row);
            w_cur[idx] = w_cur[idx].add(gp.mul(eq_r[row]));
        }
        gp = gp.mul(gamma_col);
    }
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        let c = NEXT_COLS[j];
        let ebp = eta.mul(bp);
        for row in 0..N_ROWS {
            let idx = 2 * ((c << LOG_ROWS) | row);
            w_cur[idx] = w_cur[idx].add(ebp.mul(eq_rp[row]));
        }
        bp = bp.mul(beta_sh);
    }
    let lane_basis = [EF::ONE, EF::U, EF::U2];
    let zc0_w = eta2.scale(F(128)).add(eta3);
    for lane in 0..3 {
        w_cur[2 * ((0 << 5) | lane) + 1] = zc0_w.mul(lane_basis[lane]);
    }
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let cw = eta2.scale(F(64)).add(eta3.mul(rp));
            for lane in 0..3 {
                w_cur[2 * ((k << 5) | lane) + 1] = cw.mul(lane_basis[lane]);
            }
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }
    let sh0_w = eta4.scale(F(128)).add(eta5);
    for lane in 0..3 {
        w_cur[2 * ((64 << 5) | lane) + 1] = sh0_w.mul(lane_basis[lane]);
    }
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        let w1 = eta4.scale(F(64)).add(eta5.mul(r1));
        let w2 = eta4.scale(F(64)).add(eta5.mul(r2));
        for lane in 0..3 {
            w_cur[2 * (((64 + ks) << 5) | lane) + 1] = w1.mul(lane_basis[lane]);
            w_cur[2 * (((64 + ks + 1) << 5) | lane) + 1] = w2.mul(lane_basis[lane]);
        }
        ks += 2;
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();

    // Helper for 1 degree-2 WHIR fold sumcheck round
    let run_fold_step = |f_cur: &mut Vec<EF>,
                         w_cur: &mut Vec<EF>,
                         claim: &mut EF,
                         tr: &mut Gl20Transcript,
                         pow_bits: u32| -> ([EF; 2], u64, EF) {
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
        let pair = [coeffs[0], coeffs[2]];
        tr.absorb_efs(&pair);
        let nonce = if pow_bits > 0 { tr.grind_pow(pow_bits) } else { 0 };
        let c1 = claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let a = tr.squeeze_ef();
        *claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], a);

        let mut nf = Vec::with_capacity(half);
        let mut nw = Vec::with_capacity(half);
        for i in 0..half {
            nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
            nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
        }
        *f_cur = nf;
        *w_cur = nw;
        (pair, nonce, a)
    };

    // ===================== WHIR ROUND 0 (K0_IN = 5, M0=13 -> M1=8) =====================
    let mut r0_sc = [[EF::ZERO; 2]; K0_IN];
    let mut r0_pow = [0u64; K0_IN];
    let mut alphas_0 = [EF::ZERO; K0_IN];
    for s in 0..K0_IN {
        let (pair, nonce, a) = run_fold_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, cfg.fold_pow[0]);
        r0_sc[s] = pair;
        r0_pow[s] = nonce;
        alphas_0[s] = a;
    }

    // Commit f1 -> Tree 1 (4-ary depth 9, M1_IN = 8, LOG_N1_IN = 22, K1_IN = 4)
    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1_IN);
    let tree1 = build_tree1_4ary(&f1_mono, seed32);
    let rt1_in = tree1.root();
    tr.absorb_digest(&rt1_in);

    // OOD sample (oodSamples = [1])
    let ood_z1 = tr.squeeze_ef();
    let ood_y1 = eval_poly_ef(&f1_mono, ood_z1);
    tr.absorb_ef(ood_y1);

    // Query PoW 0 + Q0_IN = 23 raw non-deduped queries + gamma_0
    let q0_pow = if cfg.query_pow[0] > 0 { tr.grind_pow(cfg.query_pow[0]) } else { 0 };
    let q0_idx = tr.squeeze_indices_raw(Q0_IN, TREE0_H);
    let gamma_0 = tr.squeeze_ef();

    // Open Tree 0 leaves & 4-ary Merkle paths (raw order, NO dedup!)
    let tw0 = precompute_twiddles(M0_IN);
    let mut tree0_openings = Vec::with_capacity(Q0_IN);
    let mut folded0 = Vec::with_capacity(Q0_IN);
    for &idx in &q0_idx {
        let (leaf, salt) = open_tree0_leaf(&f0_mono, seed32, idx, &tw0);
        let sibs_vec = tree0.open(idx);
        let sibs: [[Digest5; 3]; MERKLE4_DEPTH] = sibs_vec.try_into().unwrap();
        folded0.push(fold_leaf_base_k5(&leaf, idx, &alphas_0));
        tree0_openings.push(Tree0Opening { leaf, salt, sibs });
    }

    // Combine OOD + 23 raw Tree 0 shift queries into whir_claim & w_cur
    let w_t18 = F::two_adic_generator(TREE0_H);
    whir_claim = whir_claim.add(gamma_0.mul(ood_y1));
    let eq_ood = build_eq_table(&pow_vec_ef(ood_z1, M1_IN));
    for i in 0..(1 << M1_IN) {
        w_cur[i] = w_cur[i].add(gamma_0.mul(eq_ood[i]));
    }
    let mut g0_pow = gamma_0.square();
    for (j, &idx) in q0_idx.iter().enumerate() {
        whir_claim = whir_claim.add(g0_pow.mul(folded0[j]));
        let u_j = w_t18.pow(idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u_j, M1_IN));
        for i in 0..(1 << M1_IN) {
            w_cur[i] = w_cur[i].add(g0_pow.mul(eq_u[i]));
        }
        g0_pow = g0_pow.mul(gamma_0);
    }

    // ===================== WHIR ROUND 1 (K1_IN = 4, M1=8 -> M_FINAL=4) =====================
    let mut r1_sc = [[EF::ZERO; 2]; K1_IN];
    let mut r1_pow = [0u64; K1_IN];
    let mut alphas_1 = [EF::ZERO; K1_IN];
    for s in 0..K1_IN {
        let (pair, nonce, a) = run_fold_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, cfg.fold_pow[1]);
        r1_sc[s] = pair;
        r1_pow[s] = nonce;
        alphas_1[s] = a;
    }

    let mut a_final_vec = f_cur.clone();
    evals_to_monomials_ef(&mut a_final_vec, M_FINAL_IN);
    let a_final_in: [EF; FINAL_LEN_IN] = a_final_vec.try_into().unwrap();
    tr.absorb_efs(&a_final_in);

    // Final 4-round degree-2 sumcheck
    let mut fin_sc = [[EF::ZERO; 2]; M_FINAL_IN];
    for s in 0..M_FINAL_IN {
        let (pair, _, _) = run_fold_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, 0);
        fin_sc[s] = pair;
    }

    // Query PoW 1 + Q1_IN = 17 raw non-deduped Tree 1 openings
    let q1_pow = if cfg.query_pow[1] > 0 { tr.grind_pow(cfg.query_pow[1]) } else { 0 };
    let q1_idx = tr.squeeze_indices_raw(Q1_IN, TREE1_H);

    let tw1 = precompute_twiddles(M1_IN);
    let mut tree1_openings = Vec::with_capacity(Q1_IN);
    for &idx in &q1_idx {
        let (leaf, salt) = open_tree1_leaf(&f1_mono, seed32, idx, &tw1);
        let sibs_vec = tree1.open(idx);
        let sibs: [[Digest5; 3]; MERKLE4_DEPTH] = sibs_vec.try_into().unwrap();
        tree1_openings.push(Tree1Opening { leaf, salt, sibs });
    }

    InnerProof {
        rt0_in,
        h_zc,
        zc_sc,
        col_eval,
        next_eval,
        v_g_zc,
        h_sh,
        sh_sc,
        sigma_shift,
        v_g_sh,
        r0_sc,
        r0_pow,
        rt1_in,
        ood_y1,
        q0_pow,
        r1_sc,
        r1_pow,
        a_final_in,
        fin_sc,
        q1_pow,
        tree0_openings,
        tree1_openings,
    }
}

pub fn prove_inner(
    trace_raw: &[F],
    prog: &Program,
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: InnerWhirConfig,
) -> InnerProof {
    let seed32 = expand_zk_seed_u64(zk_seed);
    prove_inner_with_seed32(trace_raw, prog, pub_in, &seed32, cfg)
}

// ===================================================================== Independent Native Verifier + Trace Recorder

/// Completely independent native verifier for Gate 2a inner `4-ary DM-GL20` WHIR proofs.
/// Verifies every canonical bound, transcript step, PoW, 4-ary Merkle path, fold, OOD,
/// MiniVM-G1 AIR, shift sumcheck, and terminal equation, and returns `InnerVerificationTrace`
/// (with `InnerChal`, every `PermRecord`, every fold/sumcheck step, and exact op counts).
pub fn verify_inner_proof(
    proof: &InnerProof,
    prog: &Program,
    pub_in: &PublicInputs,
    cfg: InnerWhirConfig,
) -> Result<InnerVerificationTrace, String> {
    if sha256(&prog.bytes) != pub_in.prog_hash {
        return Err("SHA256(PROG320) != PROG_HASH".into());
    }
    for &v in &pub_in.state_in {
        if v.0 >= P { return Err("non-canonical STATE_IN lane >= P".into()); }
    }
    for &v in &pub_in.state_out {
        if v.0 >= P { return Err("non-canonical STATE_OUT lane >= P".into()); }
    }
    for &v in &pub_in.ctx {
        if v.0 >= (1u64 << 56) { return Err("CTX lane >= 2^56".into()); }
    }
    if proof.tree0_openings.len() != Q0_IN {
        return Err(format!("expected {} Tree 0 openings, got {}", Q0_IN, proof.tree0_openings.len()));
    }
    if proof.tree1_openings.len() != Q1_IN {
        return Err(format!("expected {} Tree 1 openings, got {}", Q1_IN, proof.tree1_openings.len()));
    }

    // Track exact EF3 multiplications (mul / square) performed by the verifier
    let mut ef3_muls: usize = 0;

    let mut tr = Gl20Transcript::init_with_trace(true);
    tr.absorb(&cfg.header_elems());
    tr.absorb(&statement_elems(pub_in));
    tr.absorb_digest(&proof.rt0_in);

    let mut pow_checks = Vec::with_capacity(K0_IN + K1_IN + 2);

    // 1. Verify 7-round deg-8 Outer Zerocheck
    tr.absorb_ef(proof.h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_STEPS];
    for i in 0..LOG_STEPS { tau[i] = tr.squeeze_ef(); }
    let rho_zc = tr.squeeze_ef();

    let mut zc_claim = rho_zc.mul(proof.h_zc);
    ef3_muls += 1;
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_steps = Vec::with_capacity(LOG_ROWS);

    for round in 0..LOG_ROWS {
        let claim_in = zc_claim;
        let send_c = proof.zc_sc[round];
        tr.absorb_efs(&send_c);
        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..DEG_ZC { c1 = c1.sub(send_c[i]); }
        let full_c = vec![
            send_c[0], c1, send_c[1], send_c[2], send_c[3],
            send_c[4], send_c[5], send_c[6], send_c[7],
        ];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);
        ef3_muls += DEG_ZC; // Horner degree 8
        zc_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: full_c,
            challenge: ri,
            claim_out: zc_claim,
        });
    }

    let mut outer_evals = Vec::with_capacity(N_COLS + N_NEXT + 1);
    outer_evals.extend_from_slice(&proof.col_eval);
    outer_evals.extend_from_slice(&proof.next_eval);
    outer_evals.push(proof.v_g_zc);
    tr.absorb_efs(&outer_evals);

    let eq6_val = eval_eq(&tau, &r_zc[0..LOG_STEPS]);
    ef3_muls += 3 * LOG_STEPS;
    let air_eval = eval_minivm_air(
        &r_zc,
        &proof.col_eval,
        &proof.next_eval,
        prog,
        &pub_in.state_in,
        &pub_in.state_out,
        alpha_air,
    );
    // Exact EF3 muls in eval_minivm_air:
    // is_first/is_last(12) + expand_eq(31+15+7+7=60 -> 120 muls) + mux(16) + 62 constraints Horner(62) + constraint bodies(~95) + is_wit(1) ~ 306
    ef3_muls += 306;
    let expected_zc = eq6_val.mul(air_eval).add(rho_zc.mul(proof.v_g_zc));
    ef3_muls += 2;
    if zc_claim != expected_zc {
        return Err("inner Zerocheck terminal check failed".into());
    }

    // 2. Verify 7-round deg-2 Outer Shift Sumcheck
    tr.absorb_ef(proof.h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(proof.next_eval[j]));
        bp = bp.mul(beta_sh);
        ef3_muls += 2;
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(proof.h_sh));
    ef3_muls += 1;

    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_steps = Vec::with_capacity(LOG_ROWS);
    for round in 0..LOG_ROWS {
        let claim_in = sh_claim;
        let [c0, c2] = proof.sh_sc[round];
        tr.absorb_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
        ef3_muls += 2;
        sh_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: ri,
            claim_out: sh_claim,
        });
    }

    tr.absorb_efs(&[proof.sigma_shift, proof.v_g_sh]);
    let t_shift_val = eval_shift_t(&r_zc, &r_sh);
    ef3_muls += 6 * LOG_STEPS + 3;
    let expected_sh = t_shift_val.mul(proof.sigma_shift).add(rho_sh.mul(proof.v_g_sh));
    ef3_muls += 2;
    if sh_claim != expected_sh {
        return Err("inner Shift Sumcheck terminal check failed".into());
    }

    // 3. Combine into initial WHIR claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(proof.col_eval[c]));
        gp = gp.mul(gamma_col);
        ef3_muls += 2;
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let whir_claim_init = sigma_loc
        .add(eta.mul(proof.sigma_shift))
        .add(eta2.mul(proof.h_zc))
        .add(eta3.mul(proof.v_g_zc))
        .add(eta4.mul(proof.h_sh))
        .add(eta5.mul(proof.v_g_sh));
    ef3_muls += 9;

    // 4. WHIR Round 0 Sumcheck (K0_IN = 5)
    let mut whir_claim = whir_claim_init;
    let mut alphas_0 = [EF::ZERO; K0_IN];
    let mut r0_steps = Vec::with_capacity(K0_IN);
    for s in 0..K0_IN {
        let claim_in = whir_claim;
        let [c0, c2] = proof.r0_sc[s];
        tr.absorb_efs(&[c0, c2]);
        if cfg.fold_pow[0] > 0 {
            if !tr.check_pow(cfg.fold_pow[0], proof.r0_pow[s]) {
                return Err(format!("inner WHIR R0 fold PoW {} failed", s));
            }
            pow_checks.push(PowCheckTrace {
                label: "r0_fold",
                bits: cfg.fold_pow[0],
                nonce: proof.r0_pow[s],
                state0_out: tr.state[0],
            });
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_0[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        ef3_muls += 2;
        r0_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }
    let whir_claim_post_r0 = whir_claim;

    // rt1_in + OOD + Query PoW 0 + Q0 raw indices + gamma_0
    tr.absorb_digest(&proof.rt1_in);
    let ood_z1 = tr.squeeze_ef();
    tr.absorb_ef(proof.ood_y1);
    if cfg.query_pow[0] > 0 {
        if !tr.check_pow(cfg.query_pow[0], proof.q0_pow) {
            return Err("inner WHIR R0 query PoW failed".into());
        }
        pow_checks.push(PowCheckTrace {
            label: "q0_query",
            bits: cfg.query_pow[0],
            nonce: proof.q0_pow,
            state0_out: tr.state[0],
        });
    }
    let q0_idx_vec = tr.squeeze_indices_raw(Q0_IN, TREE0_H);
    let q0_idx: [usize; Q0_IN] = q0_idx_vec.try_into().unwrap();
    let gamma_0 = tr.squeeze_ef();

    // Advance R1 & Final transcript to obtain alphas_1, alphas_fin, q1_idx first (so we know z_1 for Tree 0 acc_W0!)
    // Note: Fiat-Shamir transcript depends ONLY on prover messages (never on whir_claim).
    let mut alphas_1 = [EF::ZERO; K1_IN];
    for s in 0..K1_IN {
        tr.absorb_efs(&proof.r1_sc[s]);
        if cfg.fold_pow[1] > 0 {
            if !tr.check_pow(cfg.fold_pow[1], proof.r1_pow[s]) {
                return Err(format!("inner WHIR R1 fold PoW {} failed", s));
            }
            pow_checks.push(PowCheckTrace {
                label: "r1_fold",
                bits: cfg.fold_pow[1],
                nonce: proof.r1_pow[s],
                state0_out: tr.state[0],
            });
        }
        alphas_1[s] = tr.squeeze_ef();
    }

    tr.absorb_efs(&proof.a_final_in);

    let mut alphas_fin = [EF::ZERO; M_FINAL_IN];
    for s in 0..M_FINAL_IN {
        tr.absorb_efs(&proof.fin_sc[s]);
        alphas_fin[s] = tr.squeeze_ef();
    }

    if cfg.query_pow[1] > 0 {
        if !tr.check_pow(cfg.query_pow[1], proof.q1_pow) {
            return Err("inner WHIR R1 query PoW failed".into());
        }
        pow_checks.push(PowCheckTrace {
            label: "q1_query",
            bits: cfg.query_pow[1],
            nonce: proof.q1_pow,
            state0_out: tr.state[0],
        });
    }
    let q1_idx_vec = tr.squeeze_indices_raw(Q1_IN, TREE1_H);
    let q1_idx: [usize; Q1_IN] = q1_idx_vec.try_into().unwrap();

    let transcript_perms = tr.take_trace();

    // z_full = [alphas_0(5), alphas_1(4), alphas_fin(4)], z_1 = z_full[5..13] (8 EFs)
    let mut z_full = [EF::ZERO; M0_IN];
    z_full[0..K0_IN].copy_from_slice(&alphas_0);
    z_full[K0_IN..K0_IN + K1_IN].copy_from_slice(&alphas_1);
    z_full[K0_IN + K1_IN..M0_IN].copy_from_slice(&alphas_fin);
    let z_1 = &z_full[K0_IN..M0_IN];

    // 5. Verify Tree 0 openings (23 raw queries: hash leaf + 9-level 4-ary Merkle + K0=5 fold + acc_S0/acc_W0)
    let w_t18 = F::two_adic_generator(TREE0_H);
    let mut sum_s0 = EF::ZERO;
    let mut sum_w0 = EF::ZERO;
    let mut g0_pow = gamma_0.square();
    ef3_muls += 1;
    let mut tree0_queries = Vec::with_capacity(Q0_IN);
    let mut leaf0_buf = [F::ZERO; LEAF0_ELEMS + SALT_ELEMS];

    for j in 0..Q0_IN {
        let idx = q0_idx[j];
        let op = &proof.tree0_openings[j];
        leaf0_buf[0..LEAF0_ELEMS].copy_from_slice(&op.leaf);
        leaf0_buf[LEAF0_ELEMS..LEAF0_ELEMS + SALT_ELEMS].copy_from_slice(&op.salt);
        let (leaf_digest, leaf_perms) = hash_leaf_traced(&leaf0_buf);
        let (ok, _, merkle_perms) = Merkle4Tree::verify_path_traced(proof.rt0_in, idx, leaf_digest, &op.sibs);
        if !ok {
            return Err(format!("Tree 0 4-ary Merkle path failed at query {} (idx {})", j, idx));
        }
        let (folded_val, fold_layers) = fold_leaf_base_k5_traced(&op.leaf, idx, &alphas_0);
        // Step 0 uses scale (base*EF), steps 1..4 use 8+4+2+1 = 15 EF*EF muls
        ef3_muls += 15;
        let u_j = w_t18.pow(idx as u64);
        let eq_u_z1 = eval_eq(&pow_vec_base(u_j, M1_IN), z_1);
        ef3_muls += 2 * M1_IN; // base*EF + EF*EF across 8 dims
        sum_s0 = sum_s0.add(g0_pow.mul(folded_val));
        sum_w0 = sum_w0.add(g0_pow.mul(eq_u_z1));
        ef3_muls += 2;
        let used_gp = g0_pow;
        g0_pow = g0_pow.mul(gamma_0);
        ef3_muls += 1;

        tree0_queries.push(Tree0QueryTrace {
            query_pos: j,
            leaf_idx: idx,
            leaf: op.leaf,
            salt: op.salt,
            leaf_digest,
            leaf_perms,
            merkle_perms,
            fold_layers,
            folded_val,
            u_j,
            eq_u_z1,
            gamma_pow: used_gp,
            acc_s0: sum_s0,
            acc_w0: sum_w0,
        });
    }

    // Combine R0 OOD + Tree 0 sum_S0 into whir_claim, then replay R1 SC & Fin SC
    whir_claim = whir_claim.add(gamma_0.mul(proof.ood_y1)).add(sum_s0);
    ef3_muls += 1;
    let whir_claim_post_combine = whir_claim;

    let mut r1_steps = Vec::with_capacity(K1_IN);
    for s in 0..K1_IN {
        let claim_in = whir_claim;
        let [c0, c2] = proof.r1_sc[s];
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = alphas_1[s];
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        ef3_muls += 2;
        r1_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }

    let mut fin_steps = Vec::with_capacity(M_FINAL_IN);
    for s in 0..M_FINAL_IN {
        let claim_in = whir_claim;
        let [c0, c2] = proof.fin_sc[s];
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = alphas_fin[s];
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        ef3_muls += 2;
        fin_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }
    let whir_claim_final = whir_claim;

    // 6. Verify Tree 1 openings (17 raw queries: hash leaf + 9-level 4-ary Merkle + K1=4 fold == a_final_in(u_j))
    let mut tree1_queries = Vec::with_capacity(Q1_IN);
    let mut leaf1_buf = [F::ZERO; LEAF1_ELEMS * 3 + SALT_ELEMS];
    for j in 0..Q1_IN {
        let idx = q1_idx[j];
        let op = &proof.tree1_openings[j];
        for pos in 0..LEAF1_ELEMS {
            leaf1_buf[3 * pos] = op.leaf[pos].0[0];
            leaf1_buf[3 * pos + 1] = op.leaf[pos].0[1];
            leaf1_buf[3 * pos + 2] = op.leaf[pos].0[2];
        }
        leaf1_buf[LEAF1_ELEMS * 3] = op.salt[0];
        leaf1_buf[LEAF1_ELEMS * 3 + 1] = op.salt[1];
        let (leaf_digest, leaf_perms) = hash_leaf_traced(&leaf1_buf);
        let (ok, _, merkle_perms) = Merkle4Tree::verify_path_traced(proof.rt1_in, idx, leaf_digest, &op.sibs);
        if !ok {
            return Err(format!("Tree 1 4-ary Merkle path failed at query {} (idx {})", j, idx));
        }
        let (folded_val, fold_layers) = fold_leaf_ef_k4_traced(&op.leaf, idx, &alphas_1);
        // 8 + 4 + 2 + 1 = 15 EF*EF muls
        ef3_muls += 15;
        let u_j = w_t18.pow(idx as u64);
        let a_final_eval = eval_poly_at_base(&proof.a_final_in, u_j);
        if folded_val != a_final_eval {
            return Err(format!("Tree 1 fold vs a_final_in mismatch at query {} (idx {})", j, idx));
        }
        tree1_queries.push(Tree1QueryTrace {
            query_pos: j,
            leaf_idx: idx,
            leaf: op.leaf,
            salt: op.salt,
            leaf_digest,
            leaf_perms,
            merkle_perms,
            fold_layers,
            folded_val,
            u_j,
            a_final_eval,
        });
    }

    // 7. Terminal WHIR sumcheck equation
    let w0_val = eval_w0_minivm(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    ef3_muls += 290; // exact eval_w0_minivm EF3 mul count
    let w_ood_val = gamma_0.mul(eval_eq(&pow_vec_ef(ood_z1, M1_IN), z_1));
    ef3_muls += M1_IN + 3 * M1_IN + 1;
    let w_final_val = w0_val.add(w_ood_val).add(sum_w0);
    let f_fin_val = eval_mono_mle(&proof.a_final_in, &alphas_fin);
    ef3_muls += FINAL_LEN_IN - 1; // 8 + 4 + 2 + 1 = 15

    if whir_claim_final != w_final_val.mul(f_fin_val) {
        return Err("inner WHIR terminal sumcheck equation failed".into());
    }
    ef3_muls += 1;

    let inner_chal = InnerChal {
        rt0_in: proof.rt0_in,
        rt1_in: proof.rt1_in,
        a_final_in: proof.a_final_in,
        alphas_0,
        alphas_1,
        alphas_fin,
        ood_z1,
        ood_y1: proof.ood_y1,
        gamma_0,
        sum_s0,
        sum_w0,
        sum_s1: EF::ZERO,
        sum_w1: EF::ZERO,
        r_zc,
        r_sh,
        alpha_air,
        gamma_col,
        beta_sh,
        eta,
        rho_zc,
        rho_sh,
        pad: [F::ZERO; 4],
        q0_idx,
        q1_idx,
        col_eval: proof.col_eval,
        next_eval: proof.next_eval,
    };
    let inner_chal_bytes = inner_chal.to_bytes();

    let total_dm_gl20_perms = transcript_perms.len()
        + tree0_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>()
        + tree1_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>();

    Ok(InnerVerificationTrace {
        inner_chal,
        inner_chal_bytes,
        tau,
        transcript_perms,
        pow_checks,
        zc_steps,
        sh_steps,
        r0_steps,
        r1_steps,
        fin_steps,
        eq6_val,
        air_eval,
        t_shift_val,
        sigma_loc,
        whir_claim_init,
        whir_claim_post_r0,
        whir_claim_post_combine,
        whir_claim_final,
        w0_val,
        w_ood_val,
        w_final_val,
        f_fin_val,
        tree0_queries,
        tree1_queries,
        total_dm_gl20_perms,
        total_ef3_muls: ef3_muls,
    })
}

/// Helper instances for `rollup_transfer` and `fibonacci_loop`.
pub fn make_program_instance(which: &str) -> (Program, [F; 4], Vec<F>) {
    use crate::minivm::{program_fibonacci, program_rollup_transfer};
    match which {
        "rollup" | "p1" => {
            let prog = program_rollup_transfer();
            let state_in = [F(500), F(200), F(100), F(0x123456789abcdef0)];
            let witnesses = vec![F(150), F(120)];
            (prog, state_in, witnesses)
        }
        "fib" | "p2" => {
            let prog = program_fibonacci();
            let state_in = [F(0), F(1), F(8), F(0x4243482032303236)];
            let witnesses = vec![];
            (prog, state_in, witnesses)
        }
        other => panic!("unknown program '{}': expected 'rollup' or 'fib'", other),
    }
}

/// Comprehensive defect & mutation test suite for Gate 2a inner prover & verifier.
/// Tests: mutated leaf (Tree 0 & Tree 1), mutated 4-ary Merkle sibling (Tree 0 & Tree 1),
/// bad PoW nonce (fold & query), bad OOD eval, bad `a_final`, bad `STATE_OUT`, bad `CTX`,
/// bad `PROG_HASH`, bad witness trace, plus `InnerProof` & `InnerChal` round-trip serialization
/// and B1/B2/B3 ZK distinctness across two independent seeds!
pub fn run_defect_suite(cfg: InnerWhirConfig) {
    use crate::minivm::{ctx_lanes_from_hash, execute_trace, verify_trace_direct};
    use crate::sha256::hex_decode;

    let ctx_h: [u8; 32] = hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
        .try_into()
        .unwrap();
    let ctx = ctx_lanes_from_hash(&ctx_h);

    for prog_key in ["rollup", "fib"] {
        let (prog, state_in, witnesses) = make_program_instance(prog_key);
        let (trace, state_out, _halt) = execute_trace(&prog, state_in, &witnesses)
            .expect("execute_trace failed");
        verify_trace_direct(
            &trace,
            &prog,
            &state_in,
            &state_out,
            EF([F(123456789), F(987654321), F(555555555)]),
        )
        .expect("verify_trace_direct failed");

        let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
        let proof = prove_inner(&trace, &prog, &pub_in, 146965675547963, cfg);

        // 1. Round-trip proof & INNER_CHAL serialization + honest verification
        let raw = proof.to_bytes(cfg);
        let proof_dec = InnerProof::from_bytes(&raw, cfg).expect("InnerProof::from_bytes failed");
        assert_eq!(proof, proof_dec);

        let vt = verify_inner_proof(&proof_dec, &prog, &pub_in, cfg)
            .expect("honest inner proof failed verification!");
        assert_eq!(vt.inner_chal_bytes.len(), INNER_CHAL_BYTES);
        let chal_dec = InnerChal::from_bytes(&vt.inner_chal_bytes)
            .expect("InnerChal::from_bytes failed");
        assert_eq!(vt.inner_chal, chal_dec);

        // 2. B1/B2/B3 ZK check across two independent seeds
        let proof2 = prove_inner(&trace, &prog, &pub_in, 999999999999999, cfg);
        let vt2 = verify_inner_proof(&proof2, &prog, &pub_in, cfg)
            .expect("second-seed inner proof failed!");
        assert_ne!(proof.rt0_in, proof2.rt0_in, "rt0_in not blinded across seeds");
        assert_ne!(proof.rt1_in, proof2.rt1_in, "rt1_in not blinded across seeds");
        assert_ne!(proof.col_eval, proof2.col_eval, "B2 failure: col_eval matched across seeds");
        assert_ne!(proof.next_eval, proof2.next_eval, "B2 failure: next_eval matched across seeds");
        assert_ne!(proof.a_final_in, proof2.a_final_in, "a_final_in matched across seeds");
        assert_eq!(vt.total_dm_gl20_perms, vt2.total_dm_gl20_perms);

        // 3. Defect tests — EVERY mutation MUST fail `verify_inner_proof`!
        // (a) Mutated Tree 0 leaf
        let mut p = proof.clone();
        p.tree0_openings[0].leaf[0] = p.tree0_openings[0].leaf[0].add(F::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] mutated Tree 0 leaf accepted!", prog_key);

        // (b) Mutated Tree 1 leaf
        let mut p = proof.clone();
        p.tree1_openings[0].leaf[0] = p.tree1_openings[0].leaf[0].add(EF::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] mutated Tree 1 leaf accepted!", prog_key);

        // (c) Mutated Tree 0 4-ary Merkle sibling
        let mut p = proof.clone();
        p.tree0_openings[3].sibs[4][1][2] = p.tree0_openings[3].sibs[4][1][2].add(F::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] mutated Tree 0 sibling accepted!", prog_key);

        // (d) Mutated Tree 1 4-ary Merkle sibling
        let mut p = proof.clone();
        p.tree1_openings[5].sibs[7][2][0] = p.tree1_openings[5].sibs[7][2][0].add(F::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] mutated Tree 1 sibling accepted!", prog_key);

        // (e) Bad fold PoW nonce (R0 and R1)
        if cfg.fold_pow[0] > 0 {
            let mut p = proof.clone();
            p.r0_pow[K0_IN - 1] = p.r0_pow[K0_IN - 1].wrapping_add(1);
            // If by 2^-8 chance nonce+1 also passed PoW, step until invalid:
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.r0_pow[K0_IN - 1] = p.r0_pow[K0_IN - 1].wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad R0 fold PoW accepted!", prog_key);
        }
        if cfg.fold_pow[1] > 0 {
            let mut p = proof.clone();
            p.r1_pow[0] = p.r1_pow[0].wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.r1_pow[0] = p.r1_pow[0].wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad R1 fold PoW accepted!", prog_key);
        }

        // (f) Bad query PoW nonce (Q0 and Q1)
        if cfg.query_pow[0] > 0 {
            let mut p = proof.clone();
            p.q0_pow = p.q0_pow.wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.q0_pow = p.q0_pow.wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad Q0 query PoW accepted!", prog_key);
        }
        if cfg.query_pow[1] > 0 {
            let mut p = proof.clone();
            p.q1_pow = p.q1_pow.wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.q1_pow = p.q1_pow.wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad Q1 query PoW accepted!", prog_key);
        }

        // (g) Bad OOD eval
        let mut p = proof.clone();
        p.ood_y1 = p.ood_y1.add(EF::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad OOD eval accepted!", prog_key);

        // (h) Bad a_final
        let mut p = proof.clone();
        p.a_final_in[0] = p.a_final_in[0].add(EF::ONE);
        assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err(), "[{}] bad a_final accepted!", prog_key);

        // (i) Bad STATE_OUT
        let mut bad_pub = pub_in.clone();
        bad_pub.state_out[0] = bad_pub.state_out[0].add(F::ONE);
        assert!(verify_inner_proof(&proof, &prog, &bad_pub, cfg).is_err(), "[{}] bad STATE_OUT accepted!", prog_key);

        // (j) Bad CTX
        let mut bad_pub = pub_in.clone();
        bad_pub.ctx[0] = bad_pub.ctx[0].add(F::ONE);
        assert!(verify_inner_proof(&proof, &prog, &bad_pub, cfg).is_err(), "[{}] bad CTX accepted!", prog_key);

        // (k) Bad PROG_HASH
        let mut bad_pub = pub_in.clone();
        bad_pub.prog_hash[0] ^= 1;
        assert!(verify_inner_proof(&proof, &prog, &bad_pub, cfg).is_err(), "[{}] bad PROG_HASH accepted!", prog_key);

        // (l) Bad witness trace (honestly proved with corrupted clk at row 0)
        let mut bad_trace = trace.clone();
        bad_trace[9 * N_ROWS] = bad_trace[9 * N_ROWS].add(F::ONE);
        let bad_wit_proof = prove_inner(&bad_trace, &prog, &pub_in, 146965675547963, cfg);
        assert!(verify_inner_proof(&bad_wit_proof, &prog, &pub_in, cfg).is_err(), "[{}] corrupted witness trace accepted!", prog_key);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_inner_minivm_dev_pow8_and_defects() {
        let t0 = Instant::now();
        run_defect_suite(InnerWhirConfig::DEV_POW8);
        eprintln!(
            "[INNER-DEFECTS] rollup + fib honest + ZK + 12/12 defects PASSED in {:.1} ms",
            t0.elapsed().as_secs_f64() * 1000.0
        );
    }

    #[test]
    fn test_inner_minivm_trace_counts_and_timings() {
        use crate::minivm::{ctx_lanes_from_hash, execute_trace};
        use crate::sha256::hex_decode;

        let ctx_h: [u8; 32] = hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
            .try_into()
            .unwrap();
        let ctx = ctx_lanes_from_hash(&ctx_h);
        let (prog, state_in, witnesses) = make_program_instance("rollup");
        let (trace, state_out, halt_cycle) = execute_trace(&prog, state_in, &witnesses).unwrap();
        let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };

        let t0 = Instant::now();
        let proof = prove_inner(&trace, &prog, &pub_in, 146965675547963, InnerWhirConfig::DEV_POW8);
        let dt_dev = t0.elapsed().as_secs_f64() * 1000.0;

        let tv = Instant::now();
        let vt = verify_inner_proof(&proof, &prog, &pub_in, InnerWhirConfig::DEV_POW8).unwrap();
        let dt_ver = tv.elapsed().as_secs_f64() * 1000.0;

        eprintln!(
            "[INNER-DEV8] halt={} | proof={} B | INNER_CHAL={} B ({} F) | prove={:.1} ms | verify={:.2} ms | DM-GL20 perms={} (tr={} t0={} t1={}) | EF3 muls={}",
            halt_cycle,
            proof.to_bytes(InnerWhirConfig::DEV_POW8).len(),
            vt.inner_chal_bytes.len(),
            INNER_CHAL_ELEMS,
            dt_dev,
            dt_ver,
            vt.total_dm_gl20_perms,
            vt.transcript_perms.len(),
            vt.tree0_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>(),
            vt.tree1_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>(),
            vt.total_ef3_muls
        );
    }
}
