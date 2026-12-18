#![allow(dead_code)]
//! Stage 3 (`REC3-RV32IM-v1`) Outer Recursive Verifier AIR (`8,192 × 64`, `M0 = 19, N_NEXT = 32, DEG_ZC = 9`).
//!
//! # Super-Block Schedule (`32 × 256 = 8,192` rows, `blk = row >> 8`, `off = row & 255`, `off7 = row & 127`)
//!
//! Designed for minimal CashVM bytecode (`<= 16.5 KB` total outer AIR blobs) via power-of-2 block
//! alignment, uniform stride-5 `DM-GL16` permutations, uniform stride-8 WHIR fold+PoW slots, and
//! unified linear butterfly folds (`fold_k6` / `fold_k5`) + 2-bit limb `< P` range-check gadget:
//!
//! | Blocks | Rows | Phase | Local Layout | Perms |
//! |---:|---:|---|---|---:|
//! | `0..15` | `0..4095` | `16` paired `(Tree 0 + Tree 1)` | Half 0 (`r7=0`): T0 `j=22-blk` (`off7=0..95`); Half 1 (`r7=1`): T1 `j=blk` (`off7=0..111`) | `16 × (19 + 22) = 656` |
//! | `16..18` | `4096..4863` | `6` Tree 0 queries (`j=6..1`) | Half 0 & Half 1: identical T0 `off7=0..95` | `6 × 19 = 114` |
//! | `19` | `4864..5119` | Final Tree 0 query (`j=0`) | Half 0: T0 `off7=0..95` + `acc_s0*gamma_0^2 == sum_s0`; Half 1: idle | `19` |
//! | `20..25` | `5120..6655` | ELF Stream (`p=0..287`) | `48` stride-5 perms/blk (`off=1+5k..5+5k`); `p=203` checks `pub_elf[0..2]` | `288` |
//! | `26` | `6656..6911` | ELF Stream tail (`p=288..291`) | `4` stride-5 perms (`off=1..20`); `off=20` checks `PROG_HASH_GL16` & `pub_elf[2..6]` | `4` |
//! | `27..29` | `6912..7679` | Transcript `p=0..143` | `48` stride-5 perms/blk (identical to Blocks `20..25`!): Header+PubStmt+rt0, GKR4 L0+L1..L6 (`36` SC + `6` child combines), `h_zc`+`eq_tau`, `9` ZC SC, `col_eval` | `144` |
//! | `30` | `7680..7935` | Transcript `p=144..169` | `off=1..80`: `16` stride-5 perms (`col/next/v_g_zc/h_sh`, ZC terminal, `9` SH SC, SH terminal, WHIR init); `off=128..175`: `6` stride-8 R0 fold+PoW; `off=176..220`: `rt1+ood+q0_pow+23 q0Idx+gamma_0` | `26` |
//! | `31` | `7936..8191` | Transcript `p=170..190` | `off=0..39`: `5` stride-8 R1 fold+PoW; `off=40..115`: `15` stride-5 perms (`a_final+5 fin_sc`+WHIR terminal+`q1_pow`); `off=116..138`: `q1_pow+10 q1Idx`+Perm 190+`6 q1Idx` | `21` |
//! | **Total** | **`8,192`** | | **All `1,272` `DM-GL16` perms verified, zero unconstrained DoF** | **`1,272`** |
//!
//! # Global Column Layout (`N_COLS = 64, N_NEXT = 32`)
//! - `cols[0..16]`: `DM-GL16` state (shifted)
//! - `cols[16..31]`: `15` shifted carry columns (preserved automatically on perm rows `r_p = 0..3`; note `13 F` is the exact algebraic cut across GKR Layer `k` Child Perm A -> Perm B!)
//! - `cols[31]`: shifted/free auxiliary column (holds 3-ary Merkle `trit in {0,1,2}` on perm-exit rows `r_p = 4`)
//! - `cols[32..64]`: `32` unshifted S-box / witness columns:
//!   - Perm rows `0, 1, 3, 4`: `cols[32..48]` (16 S-boxes even FR) + `cols[48..64]` (16 S-boxes odd FR)
//!   - Perm row `2`: `cols[32..54]` (22 partial-round S-boxes)
//!   - `T1_AFIN` row: `cols[32..40]` = `(u1, u2, u3, u4, u8, u12, u16, y5)`
//!   - PoW / qIdx rows: `cols[32..48]` (`16` 2-bit limbs of `top32`), `cols[48..60]` (`12` 2-bit limbs of `mid`), `cols[60]` (`inv_hi` for `< P` wraparound guard)
//!
//! # Degree Bound (`DEG_ZC = 9`)
//! Every individual AIR constraint has degree `<= 8` in every `r_row[b]` (specifically `sel * (y - x^7)`
//! has degree `1 + 7 = 8`, `fold_k6` has degree `1 + 1 + 6 = 8`, all others `<= 6`), so
//! `eq_tau(r_row) * AIR(r_row)` has degree `<= 9 == OUTER_DEG_ZC`.

use crate::dm_gl16::{
    apply_me, apply_mi, sbox7, DIAG_16, DOMAIN_ELF_PROG, DOMAIN_FS_IN, DOMAIN_LEAF, DOMAIN_NODE_3,
    ELF_STREAM_ELEMS, ELF_STREAM_PERMS, MAX_INIT, MAX_ROM, RATE, RC_FINAL, RC_INIT, RC_INT,
    R_P, T, TAG_POW,
};
use crate::fft::bitrev;
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_logup::{build_eq_table, eval_eq, eval_eq_gkr_from_r, GKR4_LAYERS};
use crate::inner_rv32im::{
    eval_mono_mle, eval_w0_rv32im, pow_vec_base, pow_vec_ef, InnerChalRv32, InnerProofRv32,
    InnerVerificationTrace, InnerWhirConfig, PubStmtBytes, K0_IN, K1_IN,
    LEAF0_ELEMS, LEAF1_ELEMS, LOG_N0_IN, LOG_N1_IN, LOG_ROWS as IN_LOG_ROWS, M0_IN, M1_IN,
    MERKLE3_DEPTH, M_FINAL_IN, Q0_IN, Q1_IN, SALT_ELEMS, TREE0_H,
};
use crate::rv32im_air::{
    eval_row_coords, eval_rv32im_air, eval_rv32im_leaf_combined, eval_shift_t,
    pub_row_eval_from_elf_and_io, PublicStatement, LOG_GROUPS, N_COLS as IN_N_COLS,
    N_NEXT as IN_N_NEXT, TAG_ROM,
};

pub const OUTER_LOG_ROWS: usize = 13;
pub const OUTER_N_ROWS: usize = 1 << OUTER_LOG_ROWS; // 8,192
pub const OUTER_LOG_COLS: usize = 6;
pub const OUTER_N_COLS: usize = 1 << OUTER_LOG_COLS; // 64
pub const OUTER_LOG_NEXT: usize = 5;
pub const OUTER_N_NEXT: usize = 1 << OUTER_LOG_NEXT; // 32 (cols 0..32)
pub const OUTER_DEG_ZC: usize = 9;

// Column offsets
const C_SBOX_A: usize = 32; // cols[32..48] (16 S-boxes or 22 partial S-boxes in 32..54)
const C_SBOX_B: usize = 48; // cols[48..64] (16 S-boxes)
const C_TRIT: usize = 31;   // 3-ary Merkle trit on perm-exit rows r_p = 4

// Super-block constants
pub const BLK_T01_START: usize = 0;
pub const BLK_T01_END: usize = 16;   // 16 paired blocks (0..15)
pub const BLK_T00_START: usize = 16;
pub const BLK_T00_END: usize = 20;   // 4 T0-only blocks (16..19; blk 19 half 1 idle)
pub const BLK_ELF_START: usize = 20;
pub const BLK_ELF_END: usize = 27;   // 7 ELF blocks (20..25: 48 perms each, 26: 4 perms)
pub const BLK_TR_START: usize = 27;
pub const BLK_TR_END: usize = 32;    // 5 Transcript blocks (27..31)

pub const ELF_PERMS_PER_BLK: usize = 48;
pub const TR_PERMS_PER_BLK: usize = 48;
pub const TR_TOTAL_PERMS: usize = 191;

/// Full 13-bit cyclic +1 mod 8,192 shift bijection.
#[inline]
pub fn shift_row_outer(row: usize) -> usize {
    (row + 1) & (OUTER_N_ROWS - 1)
}

/// Evaluate MLE of full 13-bit cyclic +1 mod 8,192 shift bijection `T(x, y)`.
pub fn eval_shift_t_13(x: &[EF; OUTER_LOG_ROWS], y: &[EF; OUTER_LOG_ROWS]) -> EF {
    let mut no_carry = EF::ZERO;
    let mut carry = EF::ONE;
    for i in 0..OUTER_LOG_ROWS {
        let xi = x[i];
        let yi = y[i];
        let omx = EF::ONE.sub(xi);
        let omy = EF::ONE.sub(yi);
        let eq1 = xi.mul(yi).add(omx.mul(omy));
        let next_nc = no_carry.mul(eq1).add(carry.mul(omx).mul(yi));
        let next_c = carry.mul(xi).mul(omy);
        no_carry = next_nc;
        carry = next_c;
    }
    no_carry.add(carry)
}

/// Build `T_tab[y] = T(r_zc, y)` for `y in 0..8,192`.
pub fn build_shift_t_table_13(r_zc: &[EF; OUTER_LOG_ROWS]) -> Vec<EF> {
    let eq_r = build_eq_table(r_zc);
    let mut tab = vec![EF::ZERO; OUTER_N_ROWS];
    for x in 0..OUTER_N_ROWS {
        tab[shift_row_outer(x)] = eq_r[x];
    }
    tab
}

/// Column-major `8,192 × 64` outer trace (`cells[col * 8192 + row]`).
#[derive(Clone, Debug)]
pub struct OuterTrace {
    pub cells: Vec<F>,
}

impl OuterTrace {
    pub fn new() -> Self {
        Self { cells: vec![F::ZERO; OUTER_N_COLS * OUTER_N_ROWS] }
    }

    #[inline]
    pub fn get(&self, row: usize, col: usize) -> F {
        self.cells[col * OUTER_N_ROWS + row]
    }

    #[inline]
    pub fn set(&mut self, row: usize, col: usize, v: F) {
        self.cells[col * OUTER_N_ROWS + row] = v;
    }

    #[inline]
    pub fn set_ef(&mut self, row: usize, col: usize, v: EF) {
        self.set(row, col, v.0[0]);
        self.set(row, col + 1, v.0[1]);
        self.set(row, col + 2, v.0[2]);
    }

    #[inline]
    pub fn set_slice(&mut self, row: usize, col: usize, vals: &[F]) {
        for (i, &v) in vals.iter().enumerate() {
            self.set(row, col + i, v);
        }
    }
}

// ===================================================================== Public CashVM-Evaluated Inputs (`InpubRv32`)

/// Public scalars computed deterministically from `(PubStmtBytes, InnerChalRv32, InnerWhirConfig)`
/// (exact mirror of BCH CashVM `IN 2` evaluation — zero ELF bytes on-chain!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InpubRv32 {
    pub air_v_pub: EF,
    pub leaf_v_pub: EF,
    pub eq_lu_pub: EF,
    pub eq_gkr_pub: [EF; GKR4_LAYERS],
    pub t_shift_pub: EF,
    pub sig_col_pub: EF,
    pub sig_next_pub: EF,
    pub w0_pub: EF,
    pub w_ood_pub: EF,
    pub sum_w0_pub: EF,
    pub w_final_pub: EF,
    pub f_fin_pub: EF,
    pub w_final_f_fin_pub: EF,
}

impl InpubRv32 {
    pub fn compute(pub_stmt: &PubStmtBytes, ch: &InnerChalRv32) -> Self {
        let rc = eval_row_coords(&ch.r_zc);
        let pub_row_eval = pub_row_eval_from_elf_and_io(
            &rc,
            &ch.pub_elf,
            pub_stmt.active_pub_in(),
            pub_stmt.active_pub_out(),
            &ch.r_zc,
            ch.gamma_lu,
        );
        let r_group: [EF; LOG_GROUPS] = ch.gkr_r[36..40].try_into().unwrap();
        let r_row_lu = &ch.gkr_r[40..49];

        let air_v_pub = eval_rv32im_air(
            &rc,
            &ch.col_eval,
            &ch.next_eval,
            &pub_row_eval,
            pub_stmt.pc_init,
            pub_stmt.exit_code,
            ch.alpha_air,
        );
        let leaf_v_pub = eval_rv32im_leaf_combined(
            &rc,
            &ch.col_eval,
            &ch.next_eval,
            &pub_row_eval,
            ch.gamma_lu,
            ch.beta_lu,
            &r_group,
            ch.lambda_lu,
        );
        let eq_lu_pub = eval_eq(r_row_lu, &ch.r_zc);
        let eq_gkr_pub = eval_eq_gkr_from_r(&ch.gkr_r);
        let t_shift_pub = eval_shift_t(&ch.r_zc, &ch.r_sh);

        let mut sig_col_pub = EF::ZERO;
        let mut gp = EF::ONE;
        for c in 0..IN_N_COLS {
            sig_col_pub = sig_col_pub.add(gp.mul(ch.col_eval[c]));
            gp = gp.mul(ch.gamma_col);
        }
        let mut sig_next_pub = EF::ZERO;
        let mut bp = EF::ONE;
        for j in 0..IN_N_NEXT {
            sig_next_pub = sig_next_pub.add(bp.mul(ch.next_eval[j]));
            bp = bp.mul(ch.beta_sh);
        }

        let mut z_full = [EF::ZERO; M0_IN];
        z_full[0..K0_IN].copy_from_slice(&ch.alphas_0);
        z_full[K0_IN..K0_IN + K1_IN].copy_from_slice(&ch.alphas_1);
        z_full[K0_IN + K1_IN..M0_IN].copy_from_slice(&ch.alphas_fin);
        let z_1 = &z_full[K0_IN..M0_IN];

        let w0_pub = eval_w0_rv32im(&z_full, &ch.r_zc, &ch.r_sh, ch.gamma_col, ch.beta_sh, ch.eta);
        let w_ood_pub = ch.gamma_0.mul(eval_eq(&pow_vec_ef(ch.ood_z1, M1_IN), z_1));
        let w_t20 = F::two_adic_generator(TREE0_H);
        let mut sum_w0_pub = EF::ZERO;
        let mut g0_pow = ch.gamma_0.square();
        for &idx in &ch.q0_idx {
            let u_j = w_t20.pow(idx as u64);
            let eq_u_z1 = eval_eq(&pow_vec_base(u_j, M1_IN), z_1);
            sum_w0_pub = sum_w0_pub.add(g0_pow.mul(eq_u_z1));
            g0_pow = g0_pow.mul(ch.gamma_0);
        }
        let w_final_pub = w0_pub.add(w_ood_pub).add(sum_w0_pub);
        let f_fin_pub = eval_mono_mle(&ch.a_final_in, &ch.alphas_fin);
        let w_final_f_fin_pub = w_final_pub.mul(f_fin_pub);

        Self {
            air_v_pub,
            leaf_v_pub,
            eq_lu_pub,
            eq_gkr_pub,
            t_shift_pub,
            sig_col_pub,
            sig_next_pub,
            w0_pub,
            w_ood_pub,
            sum_w0_pub,
            w_final_pub,
            f_fin_pub,
            w_final_f_fin_pub,
        }
    }
}

#[derive(Clone, Debug)]
pub struct OuterPubInputs {
    pub pub_stmt: PubStmtBytes,
    pub inner_cfg: InnerWhirConfig,
}

// ===================================================================== `E3`: Inner `F_{p^3}` Over Outer `EF`

/// Inner cubic extension element `[e0, e1, e2]` where each coordinate is an outer `EF`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct E3(pub [EF; 3]);

impl E3 {
    pub const ZERO: Self = Self([EF::ZERO, EF::ZERO, EF::ZERO]);
    pub const ONE: Self = Self([EF::ONE, EF::ZERO, EF::ZERO]);

    #[inline]
    pub fn from_inner_ef(v: EF) -> Self {
        Self([EF::from_base(v.0[0]), EF::from_base(v.0[1]), EF::from_base(v.0[2])])
    }

    #[inline]
    pub fn from_outer_base(v: EF) -> Self {
        Self([v, EF::ZERO, EF::ZERO])
    }

    #[inline]
    pub fn from_slice(s: &[EF]) -> Self {
        Self([s[0], s[1], s[2]])
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self([self.0[0].add(o.0[0]), self.0[1].add(o.0[1]), self.0[2].add(o.0[2])])
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self([self.0[0].sub(o.0[0]), self.0[1].sub(o.0[1]), self.0[2].sub(o.0[2])])
    }

    #[inline]
    pub fn neg(self) -> Self {
        Self([self.0[0].neg(), self.0[1].neg(), self.0[2].neg()])
    }

    #[inline]
    pub fn scale_f(self, s: F) -> Self {
        Self([self.0[0].scale(s), self.0[1].scale(s), self.0[2].scale(s)])
    }

    #[inline]
    pub fn scale_ef(self, s: EF) -> Self {
        Self([self.0[0].mul(s), self.0[1].mul(s), self.0[2].mul(s)])
    }

    /// Multiply `E3` by a public inner `EF` constant `[c0, c1, c2]` using only `EF::scale` (3× faster!).
    #[inline]
    pub fn mul_const(self, c: EF) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = c.0;
        let w = F(7);
        let c0 = a0.scale(b0).add(a1.scale(b2).add(a2.scale(b1)).scale(w));
        let c1 = a0.scale(b1).add(a1.scale(b0)).add(a2.scale(b2).scale(w));
        let c2 = a0.scale(b2).add(a1.scale(b1)).add(a2.scale(b0));
        Self([c0, c1, c2])
    }

    pub fn mul(self, o: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = o.0;
        let w = F(7);
        let c0 = a0.mul(b0).add(a1.mul(b2).add(a2.mul(b1)).scale(w));
        let c1 = a0.mul(b1).add(a1.mul(b0)).add(a2.mul(b2).scale(w));
        let c2 = a0.mul(b2).add(a1.mul(b1)).add(a2.mul(b0));
        Self([c0, c1, c2])
    }
}

/// Outer `EF` versions of `DM-GL16` `sbox7`, `M_E`, and `M_I`.
#[inline]
fn sbox7_ef(x: EF) -> EF {
    let x2 = x.square();
    let x4 = x2.square();
    let x3 = x2.mul(x);
    x4.mul(x3)
}

#[inline]
fn apply_m4_ef(chunk: &mut [EF; 4]) {
    let x0 = chunk[0];
    let x1 = chunk[1];
    let x2 = chunk[2];
    let x3 = chunk[3];
    let t01 = x0.add(x1);
    let t23 = x2.add(x3);
    let t0123 = t01.add(t23);
    let t01123 = t0123.add(x1);
    let t01233 = t0123.add(x3);
    chunk[3] = t01233.add(x0.add(x0));
    chunk[1] = t01123.add(x2.add(x2));
    chunk[0] = t01123.add(t01);
    chunk[2] = t01233.add(t23);
}

fn apply_me_ef(state: &mut [EF; T]) {
    for g in 0..4 {
        let base = 4 * g;
        let mut c = [state[base], state[base + 1], state[base + 2], state[base + 3]];
        apply_m4_ef(&mut c);
        state[base..base + 4].copy_from_slice(&c);
    }
    let mut s = [EF::ZERO; 4];
    for g in 0..4 {
        let base = 4 * g;
        for j in 0..4 {
            s[j] = s[j].add(state[base + j]);
        }
    }
    for g in 0..4 {
        let base = 4 * g;
        for j in 0..4 {
            state[base + j] = state[base + j].add(s[j]);
        }
    }
}

fn apply_mi_ef(state: &mut [EF; T]) {
    let mut sum = state[0];
    for i in 1..T {
        sum = sum.add(state[i]);
    }
    for i in 0..T {
        state[i] = state[i].scale(DIAG_16[i]).add(sum);
    }
}

// ===================================================================== Transcript Perm Schedule Helpers

/// Exact start row (0..8191) of each of the `191` inner transcript `DM-GL16` permutations.
pub const fn tr_perm_start(p: usize) -> usize {
    if p < 48 {
        27 * 256 + 1 + 5 * p
    } else if p < 96 {
        28 * 256 + 1 + 5 * (p - 48)
    } else if p < 144 {
        29 * 256 + 1 + 5 * (p - 96)
    } else if p < 160 {
        30 * 256 + 1 + 5 * (p - 144)
    } else if p < 166 {
        30 * 256 + 129 + 8 * (p - 160)
    } else if p == 166 {
        30 * 256 + 177
    } else if p == 167 {
        30 * 256 + 182
    } else if p == 168 {
        30 * 256 + 198
    } else if p == 169 {
        30 * 256 + 214
    } else if p < 175 {
        31 * 256 + 1 + 8 * (p - 170)
    } else if p < 190 {
        31 * 256 + 41 + 5 * (p - 175)
    } else {
        // p == 190
        31 * 256 + 128
    }
}

/// True iff perm `p`'s absorb row (`tr_perm_start(p) - 1`) reads `cur[0..16]` (from a non-perm / copy row)
/// rather than `out_me[0..16]` (from a fused previous perm exit row `r_p = 4`).
pub const fn tr_abs_uses_cur(p: usize) -> bool {
    p == 0
        || p == 48
        || p == 96
        || p == 144
        || (p >= 160 && p <= 166)
        || p == 168
        || p == 169
        || (p >= 170 && p <= 175)
        || p == 190
}

/// True iff perm `p` exits to a non-perm copy / PoW / qIdx row (so its `r_p = 4` copies `out_me -> nxt[0..16]`).
pub const fn tr_exit_copies_me(p: usize) -> bool {
    p == 47
        || p == 95
        || p == 143
        || p == 159
        || (p >= 160 && p <= 165)
        || p == 167
        || p == 168
        || p == 169
        || (p >= 170 && p <= 174)
        || p == 189
        || p == 190
}

/// Exact perm indices for GKR Layer `k` (`k = 1..=6`):
/// returns `(sc_start_perm, n_sc_rounds, child_perm_a)`.
pub const fn gkr_layer_perms(k: usize) -> (usize, usize, usize) {
    match k {
        1 => (8, 1, 10),
        2 => (13, 3, 19),
        3 => (22, 5, 32),
        4 => (35, 7, 49),
        5 => (52, 9, 70),
        6 => (73, 11, 95),
        _ => panic!("invalid GKR layer"),
    }
}

// ===================================================================== Precomputed Public Tables (`OuterAirPrecomp`)

#[derive(Clone)]
pub struct GkrScMeta {
    pub perm_a: usize,
    pub ri: EF,
    pub c0_w: EF, // 1 - 2*r
    pub c2_w: EF, // r^2 - r
    pub c3_w: EF, // r^3 - r
    pub c4_w: EF, // r^4 - r
    pub c5_w: EF, // r^5 - r
}

#[derive(Clone)]
pub struct GkrChildMeta {
    pub layer_k: usize, // 1..=6
    pub perm_a: usize,
    pub eq_gkr: EF,
    pub s0: EF,
    pub s1: EF,
    pub w: [EF; 4], // [(1-s0)(1-s1), s0(1-s1), (1-s0)s1, s0*s1]
}

#[derive(Clone)]
pub struct ZcScMeta {
    pub perm_a: usize,
    pub ri: EF,
    pub c0_w: EF,
    pub cd_w: [EF; 7], // r^d - r for d = 2..=8
}

#[derive(Clone)]
pub struct Deg2ScMeta {
    pub perm: usize,
    pub ri: EF,
    pub c0_w: EF, // 1 - 2*r
    pub c2_w: EF, // r^2 - r
}

#[derive(Clone)]
pub struct PowRowMeta {
    pub row: usize,
    pub bits: u32,
    pub expected_alpha: Option<EF>, // Some(alpha) on R0/R1 fold PoW rows (checked on cur[1..4])
}

#[derive(Clone)]
pub struct QIdxRowMeta {
    pub row: usize,
    pub lane: usize,
    pub q_idx: usize,
}

#[derive(Clone)]
pub struct OuterAirPrecomp {
    pub pub_stmt: PubStmtBytes,
    pub inner_cfg: InnerWhirConfig,
    pub ch: InnerChalRv32,
    pub inpub: InpubRv32,

    // Tree 0 / Tree 1 3-ary Merkle root-of-unity powers: g[l] = w_inv^(3^l), g2[l] = g[l]^2
    pub pow3_13: [F; MERKLE3_DEPTH],
    pub g_t0: [F; MERKLE3_DEPTH],
    pub g2_t0: [F; MERKLE3_DEPTH],
    pub g_t1: [F; MERKLE3_DEPTH],
    pub g2_t1: [F; MERKLE3_DEPTH],

    // Precomputed ELF per-perm linear weights for the 6 pub_elf MLEs (via 2-level tensor eq_hi * eq_lo)
    pub elf_rom_act_w: Vec<[EF; RATE]>,    // len 204 (perms 0..=203)
    pub elf_rom_fp_w: Vec<[EF; RATE]>,     // len 204
    pub elf_init_act_w: Vec<[EF; RATE]>,   // len 89 (perms 203..=291, indexed by p - 203)
    pub elf_init_addr_w: Vec<[EF; RATE]>,  // len 89
    pub elf_init_val_w: Vec<[EF; RATE]>,   // len 89
    pub elf_init_last_w: Vec<[EF; RATE]>,  // len 89

    // Public transcript chunks (Perms 1..=5, 130..=148, 175..=183)
    pub tr_hdr_chunks: [[F; RATE]; 5], // Perms 1..=5 (Perm 5 has 10 elems, lane 10 = 0)
    pub tr_col_chunks: [[F; RATE]; 19], // Perms 130..=148 (Perm 148 uses lanes 0..6)
    pub tr_afin_chunks: [[F; RATE]; 9], // Perms 175..=183 (Perm 183 uses lanes 0..8)

    // Precomputed GKR / ZC / SH / WHIR metadata
    pub gkr_sc: Vec<GkrScMeta>,
    pub gkr_child: [GkrChildMeta; GKR4_LAYERS],
    pub zc_sc: [ZcScMeta; IN_LOG_ROWS],
    pub sh_sc: [Deg2ScMeta; IN_LOG_ROWS],
    pub r0_sc: [Deg2ScMeta; K0_IN],
    pub r1_sc: [Deg2ScMeta; K1_IN],
    pub fin_sc: [Deg2ScMeta; M_FINAL_IN],

    // PoW and qIdx check rows
    pub pow_rows: Vec<PowRowMeta>,
    pub qidx_rows: Vec<QIdxRowMeta>,

    // Derived public constants
    pub gamma0_sq: EF,
    pub eta2: EF,
    pub eta3: EF,
    pub eta4: EF,
    pub eta5: EF,
    pub zc_term_const: EF, // kappa * eq_lu_pub * leaf_v_pub
    pub r0_combine_add: EF, // gamma_0 * ood_y1 + sum_s0
    pub rot_k6: [[F; 32]; K0_IN],
    pub rot_k5: [[F; 16]; K1_IN],
}

impl OuterAirPrecomp {
    pub fn new(pub_stmt: &PubStmtBytes, ch: &InnerChalRv32, inner_cfg: InnerWhirConfig) -> Self {
        let inpub = InpubRv32::compute(pub_stmt, ch);

        let mut pow3_13 = [F::ONE; MERKLE3_DEPTH];
        for l in 1..MERKLE3_DEPTH {
            pow3_13[l] = pow3_13[l - 1].mul(F(3));
        }

        let w_n0_inv = F::two_adic_generator(LOG_N0_IN).inv();
        let w_n1_inv = F::two_adic_generator(LOG_N1_IN).inv();
        let mut g_t0 = [F::ONE; MERKLE3_DEPTH];
        let mut g2_t0 = [F::ONE; MERKLE3_DEPTH];
        let mut g_t1 = [F::ONE; MERKLE3_DEPTH];
        let mut g2_t1 = [F::ONE; MERKLE3_DEPTH];
        let mut c0 = w_n0_inv;
        let mut c1 = w_n1_inv;
        for l in 0..MERKLE3_DEPTH {
            g_t0[l] = c0;
            g2_t0[l] = c0.square();
            g_t1[l] = c1;
            g2_t1[l] = c1.square();
            c0 = c0.square().mul(c0); // c0^3
            c1 = c1.square().mul(c1); // c1^3
        }

        // 2-level tensor eq_hi (bits 5..9, len 16) x eq_lo (bits 0..5, len 32) for eq_rzc[0..384]
        let eq_lo = build_eq_table(&ch.r_zc[0..5]);
        let eq_hi = build_eq_table(&ch.r_zc[5..9]);
        let eq_at = |idx: usize| eq_hi[idx >> 5].mul(eq_lo[idx & 31]);

        let mut gp = [EF::ONE; 7];
        for i in 1..7 {
            gp[i] = gp[i - 1].mul(ch.gamma_lu);
        }
        let fp_w = [
            EF::from_base(F(TAG_ROM)),
            gp[1],
            gp[2],
            gp[3],
            gp[4],
            gp[5],
            gp[6],
        ];

        let mut elf_rom_act_w = vec![[EF::ZERO; RATE]; 204];
        let mut elf_rom_fp_w = vec![[EF::ZERO; RATE]; 204];
        for i in 0..MAX_ROM {
            let w_i = eq_at(i);
            let base_pos = 2 + 7 * i;
            elf_rom_act_w[base_pos / RATE][base_pos % RATE] = w_i;
            for k in 0..7 {
                let pos = base_pos + k;
                elf_rom_fp_w[pos / RATE][pos % RATE] = w_i.mul(fp_w[k]);
            }
        }

        let mut elf_init_act_w = vec![[EF::ZERO; RATE]; ELF_STREAM_PERMS - 203];
        let mut elf_init_addr_w = vec![[EF::ZERO; RATE]; ELF_STREAM_PERMS - 203];
        let mut elf_init_val_w = vec![[EF::ZERO; RATE]; ELF_STREAM_PERMS - 203];
        let mut elf_init_last_w = vec![[EF::ZERO; RATE]; ELF_STREAM_PERMS - 203];
        for k in 0..MAX_INIT {
            let w_k = eq_at(32 + k);
            let w_last = if k == 0 { w_k } else { w_k.sub(eq_at(32 + k - 1)) };
            let base_pos = 2 + MAX_ROM * 7 + 3 * k;
            let p0 = base_pos / RATE - 203;
            let l0 = base_pos % RATE;
            elf_init_act_w[p0][l0] = w_k;
            elf_init_last_w[p0][l0] = w_last;
            let p1 = (base_pos + 1) / RATE - 203;
            let l1 = (base_pos + 1) % RATE;
            elf_init_addr_w[p1][l1] = w_k;
            let p2 = (base_pos + 2) / RATE - 203;
            let l2 = (base_pos + 2) % RATE;
            elf_init_val_w[p2][l2] = w_k;
        }

        // Public transcript chunks: header[12] || pub_stmt[37] || rt0_in[5] = 54 F -> Perms 1..=5
        let mut hdr_buf = Vec::with_capacity(55);
        hdr_buf.extend_from_slice(&inner_cfg.header_elems());
        hdr_buf.extend_from_slice(&pub_stmt.to_transcript_elems());
        hdr_buf.extend_from_slice(&ch.rt0_in);
        assert_eq!(hdr_buf.len(), 54);
        let mut tr_hdr_chunks = [[F::ZERO; RATE]; 5];
        for (i, &v) in hdr_buf.iter().enumerate() {
            tr_hdr_chunks[i / RATE][i % RATE] = v;
        }

        // col_eval[64 EF = 192 F] || next_eval[4 EF = 12 F] = 204 F -> Perms 130..=148
        let mut col_buf = Vec::with_capacity(204);
        for &e in &ch.col_eval {
            col_buf.extend_from_slice(&e.0);
        }
        for &e in &ch.next_eval {
            col_buf.extend_from_slice(&e.0);
        }
        assert_eq!(col_buf.len(), 204);
        let mut tr_col_chunks = [[F::ZERO; RATE]; 19];
        for (i, &v) in col_buf.iter().enumerate() {
            tr_col_chunks[i / RATE][i % RATE] = v;
        }

        // a_final_in[32 EF = 96 F] -> Perms 175..=183
        let mut afin_buf = Vec::with_capacity(96);
        for &e in &ch.a_final_in {
            afin_buf.extend_from_slice(&e.0);
        }
        assert_eq!(afin_buf.len(), 96);
        let mut tr_afin_chunks = [[F::ZERO; RATE]; 9];
        for (i, &v) in afin_buf.iter().enumerate() {
            tr_afin_chunks[i / RATE][i % RATE] = v;
        }

        // GKR SC & Child metadata
        let mut gkr_sc = Vec::with_capacity(36);
        let mut gkr_child_vec = Vec::with_capacity(GKR4_LAYERS);
        for k in 1..=GKR4_LAYERS {
            let (sc_start, n_rounds, child_a) = gkr_layer_perms(k);
            let r_sc_slice = &ch.gkr_r[k * k + 2..(k + 1) * (k + 1)];
            for rd in 0..n_rounds {
                let r = r_sc_slice[rd];
                let r2 = r.square();
                let r3 = r2.mul(r);
                let r4 = r3.mul(r);
                let r5 = r4.mul(r);
                gkr_sc.push(GkrScMeta {
                    perm_a: sc_start + 2 * rd,
                    ri: r,
                    c0_w: EF::ONE.sub(r.add(r)),
                    c2_w: r2.sub(r),
                    c3_w: r3.sub(r),
                    c4_w: r4.sub(r),
                    c5_w: r5.sub(r),
                });
            }
            let s0 = ch.gkr_r[k * k];
            let s1 = ch.gkr_r[k * k + 1];
            let om0 = EF::ONE.sub(s0);
            let om1 = EF::ONE.sub(s1);
            gkr_child_vec.push(GkrChildMeta {
                layer_k: k,
                perm_a: child_a,
                eq_gkr: inpub.eq_gkr_pub[k - 1],
                s0,
                s1,
                w: [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)],
            });
        }
        let gkr_child: [GkrChildMeta; GKR4_LAYERS] = gkr_child_vec.try_into().ok().unwrap();

        // ZC SC metadata (Perms 103..130, 9 × 3 perms)
        let zc_sc: [ZcScMeta; IN_LOG_ROWS] = std::array::from_fn(|rd| {
            let r = ch.r_zc[rd];
            let mut pw = r.square();
            let mut cd_w = [EF::ZERO; 7];
            for d in 0..7 {
                cd_w[d] = pw.sub(r);
                pw = pw.mul(r);
            }
            ZcScMeta {
                perm_a: 103 + 3 * rd,
                ri: r,
                c0_w: EF::ONE.sub(r.add(r)),
                cd_w,
            }
        });

        // SH SC metadata (Perms 150..159)
        let sh_sc: [Deg2ScMeta; IN_LOG_ROWS] = std::array::from_fn(|rd| {
            let r = ch.r_sh[rd];
            Deg2ScMeta {
                perm: 150 + rd,
                ri: r,
                c0_w: EF::ONE.sub(r.add(r)),
                c2_w: r.square().sub(r),
            }
        });

        // R0, R1, Fin SC metadata
        let r0_sc: [Deg2ScMeta; K0_IN] = std::array::from_fn(|s| {
            let r = ch.alphas_0[s];
            Deg2ScMeta {
                perm: 160 + s,
                ri: r,
                c0_w: EF::ONE.sub(r.add(r)),
                c2_w: r.square().sub(r),
            }
        });
        let r1_sc: [Deg2ScMeta; K1_IN] = std::array::from_fn(|s| {
            let r = ch.alphas_1[s];
            Deg2ScMeta {
                perm: 170 + s,
                ri: r,
                c0_w: EF::ONE.sub(r.add(r)),
                c2_w: r.square().sub(r),
            }
        });
        let fin_sc: [Deg2ScMeta; M_FINAL_IN] = std::array::from_fn(|s| {
            let r = ch.alphas_fin[s];
            Deg2ScMeta {
                perm: 184 + s,
                ri: r,
                c0_w: EF::ONE.sub(r.add(r)),
                c2_w: r.square().sub(r),
            }
        });

        // PoW rows (13 total)
        let mut pow_rows = Vec::with_capacity(K0_IN + K1_IN + 2);
        for s in 0..K0_IN {
            pow_rows.push(PowRowMeta {
                row: 30 * 256 + 134 + 8 * s,
                bits: inner_cfg.fold_pow[0],
                expected_alpha: Some(ch.alphas_0[s]),
            });
        }
        pow_rows.push(PowRowMeta {
            row: 30 * 256 + 187,
            bits: inner_cfg.query_pow[0],
            expected_alpha: None,
        });
        for s in 0..K1_IN {
            pow_rows.push(PowRowMeta {
                row: 31 * 256 + 6 + 8 * s,
                bits: inner_cfg.fold_pow[1],
                expected_alpha: Some(ch.alphas_1[s]),
            });
        }
        pow_rows.push(PowRowMeta {
            row: 31 * 256 + 116,
            bits: inner_cfg.query_pow[1],
            expected_alpha: None,
        });

        // qIdx rows (39 total: 23 q0 + 16 q1)
        let mut qidx_rows = Vec::with_capacity(Q0_IN + Q1_IN);
        for m in 0..10 {
            qidx_rows.push(QIdxRowMeta { row: 30 * 256 + 188 + m, lane: 1 + m, q_idx: ch.q0_idx[m] });
        }
        for m in 0..11 {
            qidx_rows.push(QIdxRowMeta { row: 30 * 256 + 203 + m, lane: m, q_idx: ch.q0_idx[10 + m] });
        }
        for m in 0..2 {
            qidx_rows.push(QIdxRowMeta { row: 30 * 256 + 219 + m, lane: m, q_idx: ch.q0_idx[21 + m] });
        }
        for m in 0..10 {
            qidx_rows.push(QIdxRowMeta { row: 31 * 256 + 117 + m, lane: 1 + m, q_idx: ch.q1_idx[m] });
        }
        for m in 0..6 {
            qidx_rows.push(QIdxRowMeta { row: 31 * 256 + 133 + m, lane: m, q_idx: ch.q1_idx[10 + m] });
        }

        // Precompute butterfly rotations for fold_k6 & fold_k5
        let mut rot_k6 = [[F::ONE; 32]; K0_IN];
        for s in 0..K0_IN {
            let pairs = 1usize << (K0_IN - 1 - s);
            let w_inv = F::two_adic_generator(K0_IN - s).inv();
            for m in 0..pairs {
                rot_k6[s][m] = w_inv.pow(bitrev(m, K0_IN - 1 - s) as u64);
            }
        }
        let mut rot_k5 = [[F::ONE; 16]; K1_IN];
        for s in 0..K1_IN {
            let pairs = 1usize << (K1_IN - 1 - s);
            let w_inv = F::two_adic_generator(K1_IN - s).inv();
            for m in 0..pairs {
                rot_k5[s][m] = w_inv.pow(bitrev(m, K1_IN - 1 - s) as u64);
            }
        }

        let eta2 = ch.eta.square();
        let eta3 = eta2.mul(ch.eta);
        let eta4 = eta3.mul(ch.eta);
        let eta5 = eta4.mul(ch.eta);
        let zc_term_const = ch.kappa.mul(inpub.eq_lu_pub.mul(inpub.leaf_v_pub));
        let r0_combine_add = ch.gamma_0.mul(ch.ood_y1).add(ch.sum_s0);

        Self {
            pub_stmt: pub_stmt.clone(),
            inner_cfg,
            ch: ch.clone(),
            inpub,
            pow3_13,
            g_t0,
            g2_t0,
            g_t1,
            g2_t1,
            elf_rom_act_w,
            elf_rom_fp_w,
            elf_init_act_w,
            elf_init_addr_w,
            elf_init_val_w,
            elf_init_last_w,
            tr_hdr_chunks,
            tr_col_chunks,
            tr_afin_chunks,
            gkr_sc,
            gkr_child,
            zc_sc,
            sh_sc,
            r0_sc,
            r1_sc,
            fin_sc,
            pow_rows,
            qidx_rows,
            gamma0_sq: ch.gamma_0.square(),
            eta2,
            eta3,
            eta4,
            eta5,
            zc_term_const,
            r0_combine_add,
            rot_k6,
            rot_k5,
        }
    }
}

// ===================================================================== Linear Butterfly Folds (`fold_k6` & `fold_k5`)

/// Linear 6-level butterfly fold of 64 base-`F` (as outer `EF`) values using `y[0..6]` and public `alphas_0`.
fn fold_k6_linear(vals: &[EF; LEAF0_ELEMS], y: &[EF; K0_IN], pre: &OuterAirPrecomp) -> E3 {
    let inv2 = F(INV_2);
    // Level 0: base EF pairs -> 32 E3s
    let mut cur = [E3::ZERO; 32];
    let half_a0 = E3::from_inner_ef(pre.ch.alphas_0[0].scale(inv2)).scale_ef(y[0]);
    for m in 0..32 {
        let v0 = vals[2 * m];
        let v1 = vals[2 * m + 1];
        let sum_h = v0.add(v1).scale(inv2);
        let diff_rot = v0.sub(v1).scale(pre.rot_k6[0][m]);
        let t = half_a0.scale_ef(diff_rot);
        cur[m] = E3([t.0[0].add(sum_h), t.0[1], t.0[2]]);
    }
    for s in 1..K0_IN {
        let pairs = 1usize << (K0_IN - 1 - s);
        let a_s_half = pre.ch.alphas_0[s].scale(inv2);
        let ys = y[s];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale_f(inv2);
            let diff_rot = v0.sub(v1).scale_f(pre.rot_k6[s][m]);
            cur[m] = sum_h.add(diff_rot.mul_const(a_s_half).scale_ef(ys));
        }
    }
    cur[0]
}

/// Linear 5-level butterfly fold of 32 `E3` values using `y[0..5]` and public `alphas_1`.
fn fold_k5_linear(vals: &[E3; LEAF1_ELEMS], y: &[EF; K1_IN], pre: &OuterAirPrecomp) -> E3 {
    let inv2 = F(INV_2);
    let mut cur = *vals;
    for s in 0..K1_IN {
        let pairs = 1usize << (K1_IN - 1 - s);
        let a_s_half = pre.ch.alphas_1[s].scale(inv2);
        let ys = y[s];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale_f(inv2);
            let diff_rot = v0.sub(v1).scale_f(pre.rot_k5[s][m]);
            cur[m] = sum_h.add(diff_rot.mul_const(a_s_half).scale_ef(ys));
        }
    }
    cur[0]
}

// ===================================================================== Trace Builder Helpers

/// Write a single 5-row `DM-GL16` permutation starting at `start_row`, returning exact `output`.
/// Preserves `carry[0..15]` (`cols[16..31]`) across rows `start_row..start_row+4`.
fn write_perm_5(tr: &mut OuterTrace, start_row: usize, input: [F; T], carry: [F; 15]) -> [F; T] {
    let mut s = input;

    // Row 0: initial M_E + FR0 + FR1
    tr.set_slice(start_row, 0, &s);
    tr.set_slice(start_row, 16, &carry);
    apply_me(&mut s);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_INIT[0][i]));
        tr.set(start_row, C_SBOX_A + i, s[i]);
    }
    apply_me(&mut s);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_INIT[1][i]));
        tr.set(start_row, C_SBOX_B + i, s[i]);
    }
    apply_me(&mut s);

    // Row 1: FR2 + FR3
    tr.set_slice(start_row + 1, 0, &s);
    tr.set_slice(start_row + 1, 16, &carry);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_INIT[2][i]));
        tr.set(start_row + 1, C_SBOX_A + i, s[i]);
    }
    apply_me(&mut s);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_INIT[3][i]));
        tr.set(start_row + 1, C_SBOX_B + i, s[i]);
    }
    apply_me(&mut s);

    // Row 2: 22 partial rounds
    tr.set_slice(start_row + 2, 0, &s);
    tr.set_slice(start_row + 2, 16, &carry);
    for r in 0..R_P {
        s[0] = sbox7(s[0].add(RC_INT[r]));
        tr.set(start_row + 2, C_SBOX_A + r, s[0]);
        apply_mi(&mut s);
    }

    // Row 3: FR4 + FR5
    tr.set_slice(start_row + 3, 0, &s);
    tr.set_slice(start_row + 3, 16, &carry);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_FINAL[0][i]));
        tr.set(start_row + 3, C_SBOX_A + i, s[i]);
    }
    apply_me(&mut s);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_FINAL[1][i]));
        tr.set(start_row + 3, C_SBOX_B + i, s[i]);
    }
    apply_me(&mut s);

    // Row 4: FR6 + FR7 (perm exit!)
    tr.set_slice(start_row + 4, 0, &s);
    tr.set_slice(start_row + 4, 16, &carry);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_FINAL[2][i]));
        tr.set(start_row + 4, C_SBOX_A + i, s[i]);
    }
    apply_me(&mut s);
    for i in 0..T {
        s[i] = sbox7(s[i].add(RC_FINAL[3][i]));
        tr.set(start_row + 4, C_SBOX_B + i, s[i]);
    }
    apply_me(&mut s);

    s
}

/// Fill unified 2-bit limb `< P` decomposition witness on a PoW or qIdx row (`cols[32..61]`).
fn write_range_check_row(tr: &mut OuterTrace, row: usize, val: F, bits: u32, q_idx: u64) {
    let raw = val.0;
    assert!(raw < P);
    if bits == 20 && q_idx != 0 {
        assert_eq!(raw & ((1u64 << 20) - 1), q_idx);
    } else if q_idx == 0 {
        assert_eq!(raw & ((1u64 << bits) - 1), 0);
    } else {
        assert_eq!(raw & ((1u64 << bits) - 1), q_idx);
    }
    let top32 = raw >> 32;
    let lo32 = raw & 0xFFFF_FFFF;
    let mid = (lo32 - q_idx) >> bits;
    let rem = 32 - bits;
    assert!(rem <= 24, "pow/qidx bits {} < 8 unsupported", bits);

    for k in 0..16 {
        tr.set(row, 32 + k, F((top32 >> (2 * k)) & 3));
    }
    let full_2b = (rem / 2) as usize;
    let has_odd = (rem % 2) == 1;
    for k in 0..12 {
        let limb = if k < full_2b {
            (mid >> (2 * k)) & 3
        } else if k == full_2b && has_odd {
            (mid >> (2 * k)) & 1
        } else {
            0
        };
        tr.set(row, 48 + k, F(limb));
    }
    let diff_hi = F(0xFFFF_FFFFu64).sub(F(top32));
    let inv_hi = if diff_hi == F::ZERO { F::ZERO } else { diff_hi.inv() };
    tr.set(row, 60, inv_hi);
}

fn copy_row_prefix(tr: &mut OuterTrace, src_row: usize, dst_row: usize, n_cols: usize) {
    for c in 0..n_cols {
        let v = tr.get(src_row, c);
        tr.set(dst_row, c, v);
    }
}

/// Helper: exact base-F chunk fold for Tree 0 trace builder (matches `fold_k6_linear` bit-for-bit).
fn fold_t0_chunk_exact(chunk_idx: usize, chunk: &[F; RATE], y: &[F; K0_IN], pre: &OuterAirPrecomp) -> EF {
    let mut vals = [EF::ZERO; LEAF0_ELEMS];
    let base = chunk_idx * RATE;
    for i in 0..RATE {
        if base + i < LEAF0_ELEMS {
            vals[base + i] = EF::from_base(chunk[i]);
        }
    }
    let y_ef: [EF; K0_IN] = std::array::from_fn(|s| EF::from_base(y[s]));
    let e3 = fold_k6_linear(&vals, &y_ef, pre);
    EF([e3.0[0].0[0], e3.0[1].0[0], e3.0[2].0[0]])
}

/// Helper: exact base-F chunk fold for Tree 1 trace builder (matches `fold_k5_linear` bit-for-bit).
fn fold_t1_chunk_exact(chunk_idx: usize, chunk: &[F; RATE], y: &[F; K1_IN], pre: &OuterAirPrecomp) -> EF {
    let mut vals = [E3::ZERO; LEAF1_ELEMS];
    let base = chunk_idx * RATE;
    for i in 0..RATE {
        let pos = base + i;
        if pos < LEAF1_ELEMS * 3 {
            vals[pos / 3].0[pos % 3] = EF::from_base(chunk[i]);
        }
    }
    let y_ef: [EF; K1_IN] = std::array::from_fn(|s| EF::from_base(y[s]));
    let e3 = fold_k5_linear(&vals, &y_ef, pre);
    EF([e3.0[0].0[0], e3.0[1].0[0], e3.0[2].0[0]])
}

// ===================================================================== Complete Outer Trace Builder

pub fn build_outer_trace(
    proof: &InnerProofRv32,
    vt: &InnerVerificationTrace,
    _stmt: &PublicStatement,
    cfg: InnerWhirConfig,
) -> OuterTrace {
    let pre = OuterAirPrecomp::new(&vt.pub_stmt, &vt.inner_chal, cfg);
    let mut tr = OuterTrace::new();

    // ============================================================= Regions A & B: Tree 0 (23) & Tree 1 (16)
    let w_n0_inv = F::two_adic_generator(LOG_N0_IN).inv();
    let w_n1_inv = F::two_adic_generator(LOG_N1_IN).inv();
    let w_t20 = F::two_adic_generator(TREE0_H);

    // Map each of the 23 Tree 0 slots (in reverse order j = 22, 21, ..., 0) to its 128-row half start
    let mut acc_s0 = EF::ZERO;

    for blk in 0..20usize {
        for half in 0..2usize {
            let base_row = blk * 256 + half * 128;

            if blk < 16 && half == 1 {
                // Tree 1 query j = blk (0..15)
                let j = blk;
                let q = &vt.tree1_queries[j];
                let idx = q.leaf_idx;
                let y0 = w_n1_inv.pow(idx as u64);
                let y1 = y0.square();
                let y2 = y1.square();
                let y3 = y2.square();
                let y4 = y3.square();
                let y5 = y4.square();
                let y5_arr = [y0, y1, y2, y3, y4];
                let u1 = w_t20.pow(idx as u64);
                debug_assert_eq!(u1.mul(y5), F::ONE);
                let u2 = u1.square();
                let u3 = u2.mul(u1);
                let u4 = u2.square();
                let u8 = u4.square();
                let u12 = u8.mul(u4);
                let u16 = u8.square();

                // off7 = 0 (T1_AFIN)
                tr.set_ef(base_row, 21, acc_s0);
                tr.set_slice(base_row, 24, &y5_arr);
                tr.set_slice(base_row, 32, &[u1, u2, u3, u4, u8, u12, u16, y5]);

                let mut fold_acc = q.a_final_eval.neg();
                // off7 = 1 (T1_INIT)
                tr.set_ef(base_row + 1, 16, fold_acc);
                tr.set_ef(base_row + 1, 21, acc_s0);
                tr.set_slice(base_row + 1, 24, &y5_arr);

                let mut leaf_buf = [F::ZERO; LEAF1_ELEMS * 3 + SALT_ELEMS];
                for p in 0..LEAF1_ELEMS {
                    leaf_buf[3 * p] = q.leaf[p].0[0];
                    leaf_buf[3 * p + 1] = q.leaf[p].0[1];
                    leaf_buf[3 * p + 2] = q.leaf[p].0[2];
                }
                leaf_buf[LEAF1_ELEMS * 3] = q.salt[0];
                leaf_buf[LEAF1_ELEMS * 3 + 1] = q.salt[1];

                // 9 Leaf Perms (off7 = 2..46)
                for c in 0..9usize {
                    let mut chunk = [F::ZERO; RATE];
                    let st = c * RATE;
                    for i in 0..RATE {
                        if st + i < leaf_buf.len() {
                            chunk[i] = leaf_buf[st + i];
                        }
                    }
                    fold_acc = fold_acc.add(fold_t1_chunk_exact(c, &chunk, &y5_arr, &pre));
                    let mut carry = [F::ZERO; 15];
                    carry[0..3].copy_from_slice(&fold_acc.0);
                    carry[5..8].copy_from_slice(&acc_s0.0);
                    carry[8..13].copy_from_slice(&y5_arr);
                    let out_p = write_perm_5(&mut tr, base_row + 2 + 5 * c, q.leaf_perms[c].input, carry);
                    debug_assert_eq!(out_p, q.leaf_perms[c].output);
                }
                debug_assert_eq!(fold_acc, EF::ZERO, "Tree 1 fold_acc != 0 at j={}", j);

                // Merkle lvl 0 trit on exit of Leaf Perm 8 (off7 = 46)
                let mut y_acc = F::ONE;
                let mut idx_acc = F::ZERO;
                for l in 0..MERKLE3_DEPTH {
                    let trit = q.merkle_trits[l];
                    let load_row = base_row + 46 + 5 * l;
                    tr.set(load_row, C_TRIT, F(trit as u64));
                    let g_fac = match trit {
                        0 => F::ONE,
                        1 => pre.g_t1[l],
                        _ => pre.g2_t1[l],
                    };
                    y_acc = y_acc.mul(g_fac);
                    idx_acc = idx_acc.add(F(trit as u64).mul(pre.pow3_13[l]));
                    let mrec = &q.merkle_perms[l];
                    let mut carry = [F::ZERO; 15];
                    carry[0..5].copy_from_slice(&mrec.input[0..5]);
                    carry[5..8].copy_from_slice(&acc_s0.0);
                    carry[8] = y0;
                    carry[9] = y_acc;
                    carry[10] = idx_acc;
                    let out_m = write_perm_5(&mut tr, base_row + 47 + 5 * l, mrec.input, carry);
                    debug_assert_eq!(out_m, mrec.output);
                }
                debug_assert_eq!(y_acc, y0);
                debug_assert_eq!(idx_acc, F(idx as u64));

                // Idle rows off7 = 112..127 preserve acc_s0
                for off7 in 112..128usize {
                    tr.set_ef(base_row + off7, 21, acc_s0);
                }
            } else if blk == 19 && half == 1 {
                // Idle half (no query); preserve acc_s0
                for off7 in 0..128usize {
                    tr.set_ef(base_row + off7, 21, acc_s0);
                }
            } else {
                // Tree 0 query!
                let slot_order = if blk < 16 {
                    blk // 0..15 -> j = 22..7
                } else {
                    16 + (blk - 16) * 2 + half // 16..22 -> j = 6..0
                };
                let j = Q0_IN - 1 - slot_order;
                let q = &vt.tree0_queries[j];
                let idx = q.leaf_idx;
                let y0 = w_n0_inv.pow(idx as u64);
                let y1 = y0.square();
                let y2 = y1.square();
                let y3 = y2.square();
                let y4 = y3.square();
                let y5 = y4.square();
                let y6_arr = [y0, y1, y2, y3, y4, y5];

                // off7 = 0 (T0_INIT)
                tr.set_ef(base_row, 21, acc_s0);
                tr.set_slice(base_row, 24, &y6_arr);

                let mut leaf_buf = [F::ZERO; LEAF0_ELEMS + SALT_ELEMS];
                leaf_buf[0..LEAF0_ELEMS].copy_from_slice(&q.leaf);
                leaf_buf[LEAF0_ELEMS..LEAF0_ELEMS + SALT_ELEMS].copy_from_slice(&q.salt);

                let mut fold_acc = EF::ZERO;
                // 6 Leaf Perms (off7 = 1..30)
                for c in 0..6usize {
                    let mut chunk = [F::ZERO; RATE];
                    chunk.copy_from_slice(&leaf_buf[c * RATE..(c + 1) * RATE]);
                    fold_acc = fold_acc.add(fold_t0_chunk_exact(c, &chunk, &y6_arr, &pre));
                    let mut carry = [F::ZERO; 15];
                    carry[0..3].copy_from_slice(&fold_acc.0);
                    carry[5..8].copy_from_slice(&acc_s0.0);
                    carry[8..14].copy_from_slice(&y6_arr);
                    let out_p = write_perm_5(&mut tr, base_row + 1 + 5 * c, q.leaf_perms[c].input, carry);
                    debug_assert_eq!(out_p, q.leaf_perms[c].output);
                }
                debug_assert_eq!(fold_acc, q.folded_val);

                // Horner update on exit of Leaf Perm 5 (off7 = 30)
                acc_s0 = acc_s0.mul(vt.inner_chal.gamma_0).add(fold_acc);

                // 13 Merkle Perms (off7 = 31..95)
                let mut y_acc = F::ONE;
                let mut idx_acc = F::ZERO;
                for l in 0..MERKLE3_DEPTH {
                    let trit = q.merkle_trits[l];
                    let load_row = base_row + 30 + 5 * l;
                    tr.set(load_row, C_TRIT, F(trit as u64));
                    let g_fac = match trit {
                        0 => F::ONE,
                        1 => pre.g_t0[l],
                        _ => pre.g2_t0[l],
                    };
                    y_acc = y_acc.mul(g_fac);
                    idx_acc = idx_acc.add(F(trit as u64).mul(pre.pow3_13[l]));
                    let mrec = &q.merkle_perms[l];
                    let mut carry = [F::ZERO; 15];
                    carry[0..5].copy_from_slice(&mrec.input[0..5]);
                    carry[5..8].copy_from_slice(&acc_s0.0);
                    carry[8] = y0;
                    carry[9] = y_acc;
                    carry[10] = idx_acc;
                    let out_m = write_perm_5(&mut tr, base_row + 31 + 5 * l, mrec.input, carry);
                    debug_assert_eq!(out_m, mrec.output);
                }
                debug_assert_eq!(y_acc, y0);
                debug_assert_eq!(idx_acc, F(idx as u64));

                // Idle rows off7 = 96..127 preserve acc_s0
                for off7 in 96..128usize {
                    tr.set_ef(base_row + off7, 21, acc_s0);
                }
            }
        }
    }
    debug_assert_eq!(acc_s0.mul(pre.gamma0_sq), vt.inner_chal.sum_s0);

    // ============================================================= Region C: ELF Stream (Blocks 20..26)
    let mut rom_act_acc = EF::ZERO;
    let mut rom_fp_acc = EF::ZERO;
    let mut init_act_acc = EF::ZERO;
    let mut init_addr_acc = EF::ZERO;
    let mut init_val_acc = EF::ZERO;
    let mut init_last_acc = EF::ZERO;

    for p in 0..ELF_STREAM_PERMS {
        let blk = BLK_ELF_START + p / ELF_PERMS_PER_BLK;
        let k = p % ELF_PERMS_PER_BLK;
        let perm_start = blk * 256 + 1 + 5 * k;

        let mut chunk = [F::ZERO; RATE];
        let base_pos = p * RATE;
        for i in 0..RATE {
            if base_pos + i < ELF_STREAM_ELEMS {
                chunk[i] = vt.elf_stream_elems[base_pos + i];
            }
        }

        let mut carry = [F::ZERO; 15];
        if p < 203 {
            for l in 0..RATE {
                rom_act_acc = rom_act_acc.add(pre.elf_rom_act_w[p][l].scale(chunk[l]));
                rom_fp_acc = rom_fp_acc.add(pre.elf_rom_fp_w[p][l].scale(chunk[l]));
            }
            carry[0..3].copy_from_slice(&rom_act_acc.0);
            carry[3..6].copy_from_slice(&rom_fp_acc.0);
        } else if p == 203 {
            for l in 0..RATE {
                rom_act_acc = rom_act_acc.add(pre.elf_rom_act_w[203][l].scale(chunk[l]));
                rom_fp_acc = rom_fp_acc.add(pre.elf_rom_fp_w[203][l].scale(chunk[l]));
                init_act_acc = init_act_acc.add(pre.elf_init_act_w[0][l].scale(chunk[l]));
                init_addr_acc = init_addr_acc.add(pre.elf_init_addr_w[0][l].scale(chunk[l]));
                init_val_acc = init_val_acc.add(pre.elf_init_val_w[0][l].scale(chunk[l]));
                init_last_acc = init_last_acc.add(pre.elf_init_last_w[0][l].scale(chunk[l]));
            }
            debug_assert_eq!(rom_act_acc, vt.inner_chal.pub_elf[0]);
            debug_assert_eq!(rom_fp_acc, vt.inner_chal.pub_elf[1]);
            carry[0..3].copy_from_slice(&init_act_acc.0);
            carry[3..6].copy_from_slice(&init_addr_acc.0);
            carry[6..9].copy_from_slice(&init_val_acc.0);
            carry[9..12].copy_from_slice(&init_last_acc.0);
        } else {
            let q = p - 203;
            for l in 0..RATE {
                init_act_acc = init_act_acc.add(pre.elf_init_act_w[q][l].scale(chunk[l]));
                init_addr_acc = init_addr_acc.add(pre.elf_init_addr_w[q][l].scale(chunk[l]));
                init_val_acc = init_val_acc.add(pre.elf_init_val_w[q][l].scale(chunk[l]));
                init_last_acc = init_last_acc.add(pre.elf_init_last_w[q][l].scale(chunk[l]));
            }
            carry[0..3].copy_from_slice(&init_act_acc.0);
            carry[3..6].copy_from_slice(&init_addr_acc.0);
            carry[6..9].copy_from_slice(&init_val_acc.0);
            carry[9..12].copy_from_slice(&init_last_acc.0);
        }

        let out_p = write_perm_5(&mut tr, perm_start, vt.elf_stream_perms[p].input, carry);
        debug_assert_eq!(out_p, vt.elf_stream_perms[p].output);

        // Block-end copy (blk 20..25, k = 47 -> off = 241..255 + next blk off = 0)
        if blk < 26 && k == ELF_PERMS_PER_BLK - 1 {
            let next_row = blk * 256 + 241;
            tr.set_slice(next_row, 0, &out_p);
            tr.set_slice(next_row, 16, &carry);
            for off in 242..256usize {
                copy_row_prefix(&mut tr, next_row, blk * 256 + off, 28);
            }
            copy_row_prefix(&mut tr, next_row, (blk + 1) * 256, 28);
        }
    }
    debug_assert_eq!(init_act_acc, vt.inner_chal.pub_elf[2]);
    debug_assert_eq!(init_addr_acc, vt.inner_chal.pub_elf[3]);
    debug_assert_eq!(init_val_acc, vt.inner_chal.pub_elf[4]);
    debug_assert_eq!(init_last_acc, vt.inner_chal.pub_elf[5]);

    // ============================================================= Region D: Inner Transcript (Blocks 27..31)
    assert_eq!(vt.transcript_perms.len(), TR_TOTAL_PERMS);

    // Precompute exact carry[0..15] for EVERY transcript perm p = 0..191!
    let mut tr_carries = vec![[F::ZERO; 15]; TR_TOTAL_PERMS];

    // Perms 0..=5: empty carries except Perm 5 carries inv_den0 in cols[16..19] for Layer 0 absorb at Perm 5 exit!
    tr_carries[5][0..3].copy_from_slice(&proof.gkr4.inv_den0.0);

    // Perms 6..=7: GKR Layer 0
    let s0_0 = vt.inner_chal.gkr_r[0];
    let p_cur_0 = EF::ONE.sub(s0_0).mul(proof.gkr4.pl0).add(s0_0.mul(proof.gkr4.pr0));
    let q_cur_0 = EF::ONE.sub(s0_0).mul(proof.gkr4.ql0).add(s0_0.mul(proof.gkr4.qr0));
    tr_carries[6][0..3].copy_from_slice(&p_cur_0.0);
    tr_carries[6][3..6].copy_from_slice(&q_cur_0.0);
    tr_carries[6][12] = proof.gkr4.qr0.0[2];
    tr_carries[7][0..3].copy_from_slice(&p_cur_0.0);
    tr_carries[7][3..6].copy_from_slice(&q_cur_0.0);

    // GKR Layers 1..=6
    let mut gkr_sc_idx = 0usize;
    for k in 1..=GKR4_LAYERS {
        let lt = &vt.gkr4.layer_traces[k - 1];
        let lam_k = lt.lambda_k;
        let (sc_start, n_rounds, child_a) = gkr_layer_perms(k);
        let mut claim = lt.claim_in;
        for rd in 0..n_rounds {
            let pa = sc_start + 2 * rd;
            let meta = &pre.gkr_sc[gkr_sc_idx];
            gkr_sc_idx += 1;
            let send = proof.gkr4.layers[k - 1].sc_polys[rd];
            let c4_lo = EF([send[3].0[0], send[3].0[1], F::ZERO]);
            let c4_hi = EF([F::ZERO, F::ZERO, send[3].0[2]]);
            let claim_mid = claim
                .mul(meta.ri)
                .add(send[0].mul(meta.c0_w))
                .add(send[1].mul(meta.c2_w))
                .add(send[2].mul(meta.c3_w))
                .add(c4_lo.mul(meta.c4_w));
            let claim_out = claim_mid
                .add(c4_hi.mul(meta.c4_w))
                .add(send[4].mul(meta.c5_w));
            debug_assert_eq!(claim_out, lt.sc_steps[rd].claim_out);
            tr_carries[pa][0..3].copy_from_slice(&claim_mid.0);
            tr_carries[pa][3..6].copy_from_slice(&lam_k.0);
            tr_carries[pa + 1][0..3].copy_from_slice(&claim_out.0);
            tr_carries[pa + 1][3..6].copy_from_slice(&lam_k.0);
            claim = claim_out;
        }
        // Children Perms A, B, C
        let ch_arr = lt.children;
        let p23 = ch_arr[4].mul(ch_arr[7]).add(ch_arr[6].mul(ch_arr[5]));
        let q23 = ch_arr[5].mul(ch_arr[7]);
        let cm = &pre.gkr_child[k - 1];
        let p_next_01 = cm.w[0].mul(ch_arr[0]).add(cm.w[1].mul(ch_arr[2]));
        let q_next_01 = cm.w[0].mul(ch_arr[1]).add(cm.w[1].mul(ch_arr[3]));
        // Perm A carries: p23(0..3), q23(3..6), p_next_01(6..9), q_next_01(9..12), q1[2](12)
        tr_carries[child_a][0..3].copy_from_slice(&p23.0);
        tr_carries[child_a][3..6].copy_from_slice(&q23.0);
        tr_carries[child_a][6..9].copy_from_slice(&p_next_01.0);
        tr_carries[child_a][9..12].copy_from_slice(&q_next_01.0);
        tr_carries[child_a][12] = ch_arr[3].0[2];
        // Perm B carries: p_next(0..3), q_next(3..6), q3[1](6), q3[2](7)
        tr_carries[child_a + 1][0..3].copy_from_slice(&lt.p_next.0);
        tr_carries[child_a + 1][3..6].copy_from_slice(&lt.q_next.0);
        tr_carries[child_a + 1][6] = ch_arr[7].0[1];
        tr_carries[child_a + 1][7] = ch_arr[7].0[2];
        // Perm C carries: p_next(0..3), q_next(3..6)
        tr_carries[child_a + 2][0..3].copy_from_slice(&lt.p_next.0);
        tr_carries[child_a + 2][3..6].copy_from_slice(&lt.q_next.0);
    }

    // Perms 98..=102: h_zc + eq_tau accumulation
    let leaf_target = vt.gkr4.p_leaf.add(vt.inner_chal.lambda_lu.mul(vt.gkr4.q_leaf));
    let mut zc_claim = vt.inner_chal.kappa.mul(leaf_target).add(vt.inner_chal.rho_zc.mul(proof.h_zc));
    let mut whir_acc = pre.inpub.sig_col_pub.add(pre.eta2.mul(proof.h_zc));
    let mut eq_tau_acc = EF::ONE;
    let eq1_ef = |a: EF, b: EF| a.mul(b).add(EF::ONE.sub(a).mul(EF::ONE.sub(b)));

    tr_carries[98][0..3].copy_from_slice(&zc_claim.0);
    tr_carries[98][3..6].copy_from_slice(&whir_acc.0);
    tr_carries[98][6..9].copy_from_slice(&eq_tau_acc.0);

    eq_tau_acc = eq_tau_acc.mul(eq1_ef(vt.tau[0], vt.inner_chal.r_zc[0])).mul(eq1_ef(vt.tau[1], vt.inner_chal.r_zc[1]));
    tr_carries[99][0..3].copy_from_slice(&zc_claim.0);
    tr_carries[99][3..6].copy_from_slice(&whir_acc.0);
    tr_carries[99][6..9].copy_from_slice(&eq_tau_acc.0);

    eq_tau_acc = eq_tau_acc
        .mul(eq1_ef(vt.tau[2], vt.inner_chal.r_zc[2]))
        .mul(eq1_ef(vt.tau[3], vt.inner_chal.r_zc[3]))
        .mul(eq1_ef(vt.tau[4], vt.inner_chal.r_zc[4]));
    tr_carries[100][0..3].copy_from_slice(&zc_claim.0);
    tr_carries[100][3..6].copy_from_slice(&whir_acc.0);
    tr_carries[100][6..9].copy_from_slice(&eq_tau_acc.0);

    eq_tau_acc = eq_tau_acc
        .mul(eq1_ef(vt.tau[5], vt.inner_chal.r_zc[5]))
        .mul(eq1_ef(vt.tau[6], vt.inner_chal.r_zc[6]))
        .mul(eq1_ef(vt.tau[7], vt.inner_chal.r_zc[7]));
    tr_carries[101][0..3].copy_from_slice(&zc_claim.0);
    tr_carries[101][3..6].copy_from_slice(&whir_acc.0);
    tr_carries[101][6..9].copy_from_slice(&eq_tau_acc.0);

    eq_tau_acc = eq_tau_acc.mul(eq1_ef(vt.tau[8], vt.inner_chal.r_zc[8]));
    debug_assert_eq!(eq_tau_acc, vt.eq_tau_val);
    tr_carries[102][0..3].copy_from_slice(&zc_claim.0);
    tr_carries[102][3..6].copy_from_slice(&whir_acc.0);
    tr_carries[102][6..9].copy_from_slice(&eq_tau_acc.0);

    // Perms 103..130: 9 ZC SC rounds (3 perms each)
    for rd in 0..IN_LOG_ROWS {
        let meta = &pre.zc_sc[rd];
        let s = proof.zc_sc[rd];
        let c4_lo = EF([s[3].0[0], s[3].0[1], F::ZERO]);
        let c4_hi = EF([F::ZERO, F::ZERO, s[3].0[2]]);
        let c8_0 = EF([s[7].0[0], F::ZERO, F::ZERO]);
        let c8_12 = EF([F::ZERO, s[7].0[1], s[7].0[2]]);
        let cm1 = zc_claim
            .mul(meta.ri)
            .add(s[0].mul(meta.c0_w))
            .add(s[1].mul(meta.cd_w[0]))
            .add(s[2].mul(meta.cd_w[1]))
            .add(c4_lo.mul(meta.cd_w[2]));
        let cm2 = cm1
            .add(c4_hi.mul(meta.cd_w[2]))
            .add(s[4].mul(meta.cd_w[3]))
            .add(s[5].mul(meta.cd_w[4]))
            .add(s[6].mul(meta.cd_w[5]))
            .add(c8_0.mul(meta.cd_w[6]));
        let cout = cm2.add(c8_12.mul(meta.cd_w[6]));
        debug_assert_eq!(cout, vt.zc_steps[rd].claim_out);
        for (off, cv) in [(0, cm1), (1, cm2), (2, cout)] {
            tr_carries[meta.perm_a + off][0..3].copy_from_slice(&cv.0);
            tr_carries[meta.perm_a + off][3..6].copy_from_slice(&whir_acc.0);
            tr_carries[meta.perm_a + off][6..9].copy_from_slice(&eq_tau_acc.0);
        }
        zc_claim = cout;
    }

    // Perms 130..=147: public col_eval || next_eval[0..2]
    for p in 130..=147usize {
        tr_carries[p][0..3].copy_from_slice(&zc_claim.0);
        tr_carries[p][3..6].copy_from_slice(&whir_acc.0);
        tr_carries[p][6..9].copy_from_slice(&eq_tau_acc.0);
    }

    // Perms 148..=149: next_eval[2..4] || v_g_zc || h_sh
    let h_sh_lo = EF([proof.h_sh.0[0], proof.h_sh.0[1], F::ZERO]);
    let h_sh_hi = EF([F::ZERO, F::ZERO, proof.h_sh.0[2]]);
    let mut sh_claim = pre.inpub.sig_next_pub.add(vt.inner_chal.rho_sh.mul(h_sh_lo));
    whir_acc = whir_acc.add(pre.eta3.mul(proof.v_g_zc)).add(pre.eta4.mul(h_sh_lo));
    tr_carries[148][0..3].copy_from_slice(&sh_claim.0);
    tr_carries[148][3..6].copy_from_slice(&whir_acc.0);

    sh_claim = sh_claim.add(vt.inner_chal.rho_sh.mul(h_sh_hi));
    whir_acc = whir_acc.add(pre.eta4.mul(h_sh_hi));
    tr_carries[149][0..3].copy_from_slice(&sh_claim.0);
    tr_carries[149][3..6].copy_from_slice(&whir_acc.0);

    // Perms 150..=158: 9 SH SC rounds
    for rd in 0..IN_LOG_ROWS {
        let meta = &pre.sh_sc[rd];
        let [c0, c2] = proof.sh_sc[rd];
        sh_claim = sh_claim.mul(meta.ri).add(c0.mul(meta.c0_w)).add(c2.mul(meta.c2_w));
        debug_assert_eq!(sh_claim, vt.sh_steps[rd].claim_out);
        tr_carries[meta.perm][0..3].copy_from_slice(&sh_claim.0);
        tr_carries[meta.perm][3..6].copy_from_slice(&whir_acc.0);
    }

    // Perm 159: sigma_shift || v_g_sh -> whir_claim_init
    let mut whir_claim = whir_acc
        .add(vt.inner_chal.eta.mul(proof.sigma_shift))
        .add(pre.eta5.mul(proof.v_g_sh));
    debug_assert_eq!(whir_claim, vt.whir_claim_init);
    tr_carries[159][0..3].copy_from_slice(&whir_claim.0);

    // Perms 160..=165: R0 WHIR fold steps
    for s in 0..K0_IN {
        let meta = &pre.r0_sc[s];
        let [c0, c2] = proof.r0_sc[s];
        whir_claim = whir_claim.mul(meta.ri).add(c0.mul(meta.c0_w)).add(c2.mul(meta.c2_w));
        debug_assert_eq!(whir_claim, vt.r0_steps[s].claim_out);
        tr_carries[meta.perm][0..3].copy_from_slice(&whir_claim.0);
    }

    // Perm 166: rt1_in + combine (gamma_0 * ood_y1 + sum_s0)
    whir_claim = whir_claim.add(pre.r0_combine_add);
    debug_assert_eq!(whir_claim, vt.whir_claim_post_combine);
    for p in 166..=169usize {
        tr_carries[p][0..3].copy_from_slice(&whir_claim.0);
    }

    // Perms 170..=174: R1 WHIR fold steps
    for s in 0..K1_IN {
        let meta = &pre.r1_sc[s];
        let [c0, c2] = proof.r1_sc[s];
        whir_claim = whir_claim.mul(meta.ri).add(c0.mul(meta.c0_w)).add(c2.mul(meta.c2_w));
        debug_assert_eq!(whir_claim, vt.r1_steps[s].claim_out);
        tr_carries[meta.perm][0..3].copy_from_slice(&whir_claim.0);
    }

    // Perms 175..=182: a_final_in
    for p in 175..=182usize {
        tr_carries[p][0..3].copy_from_slice(&whir_claim.0);
    }
    // Perm 183: a_final_in[88..96] || fin_sc[0][0]
    let f0m = &pre.fin_sc[0];
    let fin0_mid = whir_claim.mul(f0m.ri).add(proof.fin_sc[0][0].mul(f0m.c0_w));
    tr_carries[183][0..3].copy_from_slice(&fin0_mid.0);
    // Perm 184: fin_sc[0][1]
    whir_claim = fin0_mid.add(proof.fin_sc[0][1].mul(f0m.c2_w));
    debug_assert_eq!(whir_claim, vt.fin_steps[0].claim_out);
    tr_carries[184][0..3].copy_from_slice(&whir_claim.0);
    // Perms 185..=188: fin_sc[1..5]
    for s in 1..M_FINAL_IN {
        let meta = &pre.fin_sc[s];
        let [c0, c2] = proof.fin_sc[s];
        whir_claim = whir_claim.mul(meta.ri).add(c0.mul(meta.c0_w)).add(c2.mul(meta.c2_w));
        debug_assert_eq!(whir_claim, vt.fin_steps[s].claim_out);
        tr_carries[meta.perm][0..3].copy_from_slice(&whir_claim.0);
    }
    debug_assert_eq!(whir_claim, pre.inpub.w_final_f_fin_pub);

    // Write ALL 191 transcript perms and their post-exit copy / PoW / qIdx rows!
    for p in 0..TR_TOTAL_PERMS {
        let start = tr_perm_start(p);
        let out_p = write_perm_5(&mut tr, start, vt.transcript_perms[p].input, tr_carries[p]);
        debug_assert_eq!(out_p, vt.transcript_perms[p].output);

        // Fill post-exit rows up to next perm's absorb row
        if p == 47 || p == 95 || p == 143 {
            let blk = 27 + p / 48;
            let next_row = blk * 256 + 241;
            tr.set_slice(next_row, 0, &out_p);
            tr.set_slice(next_row, 16, &tr_carries[p]);
            for off in 242..256usize {
                copy_row_prefix(&mut tr, next_row, blk * 256 + off, 31);
            }
            copy_row_prefix(&mut tr, next_row, (blk + 1) * 256, 31);
        } else if p == 159 {
            let next_row = 30 * 256 + 81;
            tr.set_slice(next_row, 0, &out_p);
            tr.set_slice(next_row, 16, &tr_carries[159]);
            for off in 82..=128usize {
                copy_row_prefix(&mut tr, next_row, 30 * 256 + off, 19);
            }
        } else if (160..=165).contains(&p) {
            let pow_r = start + 5;
            tr.set_slice(pow_r, 0, &out_p);
            tr.set_slice(pow_r, 16, &tr_carries[p]);
            write_range_check_row(&mut tr, pow_r, out_p[0], cfg.fold_pow[0], 0);
            // Copy row pow_r + 1 and next slot's absorb row pow_r + 2
            copy_row_prefix(&mut tr, pow_r, pow_r + 1, 19);
            copy_row_prefix(&mut tr, pow_r, pow_r + 2, 19);
        } else if p == 167 {
            let pow_r = 30 * 256 + 187;
            tr.set_slice(pow_r, 0, &out_p);
            tr.set_slice(pow_r, 16, &tr_carries[p]);
            write_range_check_row(&mut tr, pow_r, out_p[0], cfg.query_pow[0], 0);
            for m in 0..10usize {
                let qr = 30 * 256 + 188 + m;
                copy_row_prefix(&mut tr, pow_r, qr, 19);
                write_range_check_row(&mut tr, qr, out_p[1 + m], 20, vt.inner_chal.q0_idx[m] as u64);
            }
        } else if p == 168 {
            let base = 30 * 256 + 203;
            for m in 0..11usize {
                let qr = base + m;
                tr.set_slice(qr, 0, &out_p);
                tr.set_slice(qr, 16, &tr_carries[p]);
                write_range_check_row(&mut tr, qr, out_p[m], 20, vt.inner_chal.q0_idx[10 + m] as u64);
            }
        } else if p == 169 {
            let base = 30 * 256 + 219;
            for m in 0..2usize {
                let qr = base + m;
                tr.set_slice(qr, 0, &out_p);
                tr.set_slice(qr, 16, &tr_carries[p]);
                write_range_check_row(&mut tr, qr, out_p[m], 20, vt.inner_chal.q0_idx[21 + m] as u64);
            }
            for off in 221..256usize {
                copy_row_prefix(&mut tr, base, 30 * 256 + off, 19);
            }
            copy_row_prefix(&mut tr, base, 31 * 256, 19);
        } else if (170..=174).contains(&p) {
            let pow_r = start + 5;
            tr.set_slice(pow_r, 0, &out_p);
            tr.set_slice(pow_r, 16, &tr_carries[p]);
            write_range_check_row(&mut tr, pow_r, out_p[0], cfg.fold_pow[1], 0);
            copy_row_prefix(&mut tr, pow_r, pow_r + 1, 19);
            copy_row_prefix(&mut tr, pow_r, pow_r + 2, 19);
        } else if p == 189 {
            let pow_r = 31 * 256 + 116;
            tr.set_slice(pow_r, 0, &out_p);
            write_range_check_row(&mut tr, pow_r, out_p[0], cfg.query_pow[1], 0);
            for m in 0..10usize {
                let qr = 31 * 256 + 117 + m;
                copy_row_prefix(&mut tr, pow_r, qr, 16);
                write_range_check_row(&mut tr, qr, out_p[1 + m], 20, vt.inner_chal.q1_idx[m] as u64);
            }
            copy_row_prefix(&mut tr, pow_r, 31 * 256 + 127, 16);
        } else if p == 190 {
            let base = 31 * 256 + 133;
            for m in 0..6usize {
                let qr = base + m;
                tr.set_slice(qr, 0, &out_p);
                write_range_check_row(&mut tr, qr, out_p[m], 20, vt.inner_chal.q1_idx[10 + m] as u64);
            }
        }
    }

    tr
}

// ===================================================================== Constraint Accumulator & Modular Evaluators

struct Acc {
    sum: EF,
    alpha: EF,
    count: usize,
}

impl Acc {
    #[inline]
    fn new(alpha: EF) -> Self {
        Self { sum: EF::ZERO, alpha, count: 0 }
    }

    #[inline]
    fn push(&mut self, c: EF) {
        self.sum = self.sum.mul(self.alpha).add(c);
        self.count += 1;
    }

    #[inline]
    fn push_e3(&mut self, e: E3) {
        self.push(e.0[0]);
        self.push(e.0[1]);
        self.push(e.0[2]);
    }
}

/// Evaluate all 5 `DM-GL16` permutation row selectors `(sel_p[0..5])` using factored `(eq5, eq7, r7)`.
fn eval_perm_selectors(eq5: &[EF; 32], eq7: &[EF; 128], r7: EF, om7: EF) -> [EF; 5] {
    let mut sel = [EF::ZERO; 5];

    // 1. Tree 0 (23 halves): 19 perms at off7 = 1 + 5*k (k = 0..19)
    let mut b_0_15 = EF::ZERO;
    for b in 0..16 {
        b_0_15 = b_0_15.add(eq5[b]);
    }
    let b_16_18 = eq5[16].add(eq5[17]).add(eq5[18]);
    let t0_half = b_0_15.mul(om7).add(b_16_18).add(eq5[19].mul(om7));
    if t0_half != EF::ZERO {
        let mut lo = [EF::ZERO; 5];
        for k in 0..19 {
            let st = 1 + 5 * k;
            for r in 0..5 {
                lo[r] = lo[r].add(eq7[st + r]);
            }
        }
        for r in 0..5 {
            sel[r] = sel[r].add(t0_half.mul(lo[r]));
        }
    }

    // 2. Tree 1 (16 halves): 22 perms at off7 = 2 + 5*k (k = 0..22)
    let t1_half = b_0_15.mul(r7);
    if t1_half != EF::ZERO {
        let mut lo = [EF::ZERO; 5];
        for k in 0..22 {
            let st = 2 + 5 * k;
            for r in 0..5 {
                lo[r] = lo[r].add(eq7[st + r]);
            }
        }
        for r in 0..5 {
            sel[r] = sel[r].add(t1_half.mul(lo[r]));
        }
    }

    // 3. Shared 48-perm stride-5 blocks: ELF (20..25) + Transcript (27..29) = 9 full blocks!
    let mut b_48 = EF::ZERO;
    for b in [20, 21, 22, 23, 24, 25, 27, 28, 29] {
        b_48 = b_48.add(eq5[b]);
    }
    if b_48 != EF::ZERO {
        let mut lo0 = [EF::ZERO; 5]; // off in 0..128
        let mut lo1 = [EF::ZERO; 5]; // off in 128..256
        for k in 0..48 {
            let st = 1 + 5 * k;
            for r in 0..5 {
                let off = st + r;
                if off < 128 {
                    lo0[r] = lo0[r].add(eq7[off]);
                } else {
                    lo1[r] = lo1[r].add(eq7[off - 128]);
                }
            }
        }
        let b48_0 = b_48.mul(om7);
        let b48_1 = b_48.mul(r7);
        for r in 0..5 {
            sel[r] = sel[r].add(b48_0.mul(lo0[r])).add(b48_1.mul(lo1[r]));
        }
    }

    // 4. Block 26 (ELF tail: 4 perms at off = 1 + 5*k, k = 0..4)
    if eq5[26] != EF::ZERO {
        let b26_0 = eq5[26].mul(om7);
        let mut lo = [EF::ZERO; 5];
        for k in 0..4 {
            for r in 0..5 {
                lo[r] = lo[r].add(eq7[1 + 5 * k + r]);
            }
        }
        for r in 0..5 {
            sel[r] = sel[r].add(b26_0.mul(lo[r]));
        }
    }

    // 5. Block 30 (16 perms at 1..80 + 6 R0 perms at 129+8s + 4 tail perms at 177, 182, 198, 214)
    if eq5[30] != EF::ZERO {
        let b30_0 = eq5[30].mul(om7);
        let b30_1 = eq5[30].mul(r7);
        let mut lo0 = [EF::ZERO; 5];
        let mut lo1 = [EF::ZERO; 5];
        for k in 0..16 {
            for r in 0..5 {
                lo0[r] = lo0[r].add(eq7[1 + 5 * k + r]);
            }
        }
        for s in 0..6 {
            for r in 0..5 {
                lo1[r] = lo1[r].add(eq7[1 + 8 * s + r]);
            }
        }
        for st7 in [49usize, 54, 70, 86] {
            for r in 0..5 {
                lo1[r] = lo1[r].add(eq7[st7 + r]);
            }
        }
        for r in 0..5 {
            sel[r] = sel[r].add(b30_0.mul(lo0[r])).add(b30_1.mul(lo1[r]));
        }
    }

    // 6. Block 31 (5 R1 perms at 1+8s + 15 perms at 41+5k + Perm 190 at 128)
    if eq5[31] != EF::ZERO {
        let b31_0 = eq5[31].mul(om7);
        let b31_1 = eq5[31].mul(r7);
        let mut lo0 = [EF::ZERO; 5];
        let mut lo1 = [EF::ZERO; 5];
        for s in 0..5 {
            for r in 0..5 {
                lo0[r] = lo0[r].add(eq7[1 + 8 * s + r]);
            }
        }
        for k in 0..15 {
            for r in 0..5 {
                lo0[r] = lo0[r].add(eq7[41 + 5 * k + r]);
            }
        }
        for r in 0..5 {
            lo1[r] = lo1[r].add(eq7[r]);
        }
        for r in 0..5 {
            sel[r] = sel[r].add(b31_0.mul(lo0[r])).add(b31_1.mul(lo1[r]));
        }
    }

    sel
}

/// Evaluate the unified 5-row `DM-GL16` Poseidon2 engine (197 constraints) and return `out_me = M_E(cols[48..64])`.
fn eval_poseidon2_engine(
    acc: &mut Acc,
    cur: &[EF; OUTER_N_COLS],
    nxt: &[EF; OUTER_N_NEXT],
    sel_p: &[EF; 5],
) -> [EF; T] {
    let mut s_me_cur = [EF::ZERO; T];
    s_me_cur.copy_from_slice(&cur[0..T]);
    apply_me_ef(&mut s_me_cur);

    let mut s_mid = [EF::ZERO; T];
    s_mid.copy_from_slice(&cur[C_SBOX_A..C_SBOX_A + T]);
    apply_me_ef(&mut s_mid);

    let mut out_me = [EF::ZERO; T];
    out_me.copy_from_slice(&cur[C_SBOX_B..C_SBOX_B + T]);
    apply_me_ef(&mut out_me);

    // Row 0: initial M_E + FR0 + FR1
    if sel_p[0] != EF::ZERO {
        let s0 = sel_p[0];
        for i in 0..T {
            acc.push(s0.mul(cur[C_SBOX_A + i].sub(sbox7_ef(s_me_cur[i].add_base(RC_INIT[0][i])))));
            acc.push(s0.mul(cur[C_SBOX_B + i].sub(sbox7_ef(s_mid[i].add_base(RC_INIT[1][i])))));
        }
    } else {
        for _ in 0..(2 * T) {
            acc.push(EF::ZERO);
        }
    }

    // Row 1: FR2 + FR3
    if sel_p[1] != EF::ZERO {
        let s1 = sel_p[1];
        for i in 0..T {
            acc.push(s1.mul(cur[C_SBOX_A + i].sub(sbox7_ef(cur[i].add_base(RC_INIT[2][i])))));
            acc.push(s1.mul(cur[C_SBOX_B + i].sub(sbox7_ef(s_mid[i].add_base(RC_INIT[3][i])))));
        }
    } else {
        for _ in 0..(2 * T) {
            acc.push(EF::ZERO);
        }
    }

    // Row 2: 22 partial rounds + transition to Row 3
    if sel_p[2] != EF::ZERO {
        let s2 = sel_p[2];
        let mut st = [EF::ZERO; T];
        st.copy_from_slice(&cur[0..T]);
        for r in 0..R_P {
            let y = cur[C_SBOX_A + r];
            acc.push(s2.mul(y.sub(sbox7_ef(st[0].add_base(RC_INT[r])))));
            st[0] = y;
            apply_mi_ef(&mut st);
        }
        for i in 0..T {
            acc.push(s2.mul(nxt[i].sub(st[i])));
        }
    } else {
        for _ in 0..(R_P + T) {
            acc.push(EF::ZERO);
        }
    }

    // Row 3: FR4 + FR5
    if sel_p[3] != EF::ZERO {
        let s3 = sel_p[3];
        for i in 0..T {
            acc.push(s3.mul(cur[C_SBOX_A + i].sub(sbox7_ef(cur[i].add_base(RC_FINAL[0][i])))));
            acc.push(s3.mul(cur[C_SBOX_B + i].sub(sbox7_ef(s_mid[i].add_base(RC_FINAL[1][i])))));
        }
    } else {
        for _ in 0..(2 * T) {
            acc.push(EF::ZERO);
        }
    }

    // Row 4: FR6 + FR7 (perm exit; transition handled by phase logic using out_me)
    if sel_p[4] != EF::ZERO {
        let s4 = sel_p[4];
        for i in 0..T {
            acc.push(s4.mul(cur[C_SBOX_A + i].sub(sbox7_ef(cur[i].add_base(RC_FINAL[2][i])))));
            acc.push(s4.mul(cur[C_SBOX_B + i].sub(sbox7_ef(s_mid[i].add_base(RC_FINAL[3][i])))));
        }
    } else {
        for _ in 0..(2 * T) {
            acc.push(EF::ZERO);
        }
    }

    // Shared state transition for rows 0, 1, 3 -> nxt[0..16] == out_me[0..16]
    let sel_p013 = sel_p[0].add(sel_p[1]).add(sel_p[3]);
    for i in 0..T {
        acc.push(sel_p013.mul(nxt[i].sub(out_me[i])));
    }

    // Shared 15-carry preservation for rows 0, 1, 2, 3 -> nxt[16..31] == cur[16..31]
    let sel_p0123 = sel_p013.add(sel_p[2]);
    for j in 0..15 {
        acc.push(sel_p0123.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    out_me
}

/// Evaluate Regions A & B: all 23 Tree 0 queries + all 16 Tree 1 queries + `acc_s0` Horner chain.
fn eval_trees_region(
    acc: &mut Acc,
    cur: &[EF; OUTER_N_COLS],
    nxt: &[EF; OUTER_N_NEXT],
    out_me: &[EF; T],
    eq5: &[EF; 32],
    eq7: &[EF; 128],
    r7: EF,
    om7: EF,
    pre: &OuterAirPrecomp,
) {
    let mut b_0_15 = EF::ZERO;
    for b in 0..16 {
        b_0_15 = b_0_15.add(eq5[b]);
    }
    let b_16_18 = eq5[16].add(eq5[17]).add(eq5[18]);
    let b_0_19 = b_0_15.add(b_16_18).add(eq5[19]);
    let t0_half = b_0_15.mul(om7).add(b_16_18).add(eq5[19].mul(om7));
    let t1_half = b_0_15.mul(r7);

    // --------------------------------------------------------- Tree 0 (23 queries)
    if t0_half != EF::ZERO {
        let sel_init = t0_half.mul(eq7[0]);
        let mut sel_ch = [EF::ZERO; 6];
        sel_ch[0] = sel_init;
        for c in 1..6 {
            sel_ch[c] = t0_half.mul(eq7[5 * c]);
        }
        let sel_ch_rest = sel_ch[1].add(sel_ch[2]).add(sel_ch[3]).add(sel_ch[4]).add(sel_ch[5]);
        let sel_ch_all = sel_init.add(sel_ch_rest);

        // T0_INIT: y1..y5 squares + leaf sponge capacity [DOMAIN_LEAF, 66, 0, 0, 0]
        acc.push(sel_init.mul(cur[25].sub(cur[24].square())));
        acc.push(sel_init.mul(cur[26].sub(cur[25].square())));
        acc.push(sel_init.mul(cur[27].sub(cur[26].square())));
        acc.push(sel_init.mul(cur[28].sub(cur[27].square())));
        acc.push(sel_init.mul(cur[29].sub(cur[28].square())));
        acc.push(sel_init.mul(nxt[11].sub(EF::from_base(DOMAIN_LEAF))));
        acc.push(sel_init.mul(nxt[12].sub(EF::from_base(F((LEAF0_ELEMS + SALT_ELEMS) as u64)))));
        acc.push(sel_init.mul(nxt[13]));
        acc.push(sel_init.mul(nxt[14]));
        acc.push(sel_init.mul(nxt[15]));

        // Leaf chunks 1..5 capacity preservation: nxt[11..16] == out_me[11..16]
        for i in 11..T {
            acc.push(sel_ch_rest.mul(nxt[i].sub(out_me[i])));
        }
        // Preserve y0..y5 on all 6 chunk rows
        for k in 0..6 {
            acc.push(sel_ch_all.mul(nxt[24 + k].sub(cur[24 + k])));
        }

        // Unified linear fold_k6 across all 6 chunks!
        let mut v64 = [EF::ZERO; LEAF0_ELEMS];
        for i in 0..RATE {
            v64[i] = sel_ch[0].mul(nxt[i]);
        }
        let delta_me: [EF; RATE] = std::array::from_fn(|i| nxt[i].sub(out_me[i]));
        for c in 1..6 {
            let base = c * RATE;
            let sc = sel_ch[c];
            for i in 0..RATE {
                if base + i < LEAF0_ELEMS {
                    v64[base + i] = sc.mul(delta_me[i]);
                }
            }
        }
        let y6: [EF; K0_IN] = [cur[24], cur[25], cur[26], cur[27], cur[28], cur[29]];
        let fold_contrib = fold_k6_linear(&v64, &y6, pre);
        let lhs_fold = E3::from_slice(&nxt[16..19])
            .scale_ef(sel_ch_all)
            .sub(E3::from_slice(&cur[16..19]).scale_ef(sel_ch_rest));
        acc.push_e3(lhs_fold.sub(fold_contrib));

        // Tree 0 3-ary Merkle levels l = 0..12 (load rows at off7 = 30 + 5*l)
        let sel_m0 = t0_half.mul(eq7[30]);
        let mut sel_ml = EF::ZERO;
        let mut g_sel = EF::ZERO;
        let mut g2_sel = EF::ZERO;
        let mut p3_sel = EF::ZERO;
        for l in 1..MERKLE3_DEPTH {
            let sl = t0_half.mul(eq7[30 + 5 * l]);
            sel_ml = sel_ml.add(sl);
            g_sel = g_sel.add(sl.scale(pre.g_t0[l]));
            g2_sel = g2_sel.add(sl.scale(pre.g2_t0[l]));
            p3_sel = p3_sel.add(sl.scale(pre.pow3_13[l]));
        }
        let sel_m_all = sel_m0.add(sel_ml);

        let trit = cur[C_TRIT];
        let tm1 = trit.sub(EF::ONE);
        let tm2 = trit.sub(EF::from_base(F(2)));
        acc.push(sel_m_all.mul(trit.mul(tm1).mul(tm2)));

        let is_t0 = tm1.mul(tm2).scale(F(INV_2));
        let is_t1 = trit.mul(tm2.neg());
        let is_t2 = trit.mul(tm1).scale(F(INV_2));

        for k in 0..5 {
            // cur_hash = out_me[k] on m0, out_me[k] + cur[16+k] on m1..m12
            let h_m0 = sel_m0.mul(out_me[k]);
            let h_ml = sel_ml.mul(out_me[k].add(cur[16 + k]));
            let h_w = h_m0.add(h_ml);
            acc.push(is_t0.mul(sel_m_all.mul(nxt[k]).sub(h_w)));
            acc.push(is_t1.mul(sel_m_all.mul(nxt[5 + k]).sub(h_w)));
            acc.push(is_t2.mul(sel_m_all.mul(nxt[10 + k]).sub(h_w)));
            // dm_x carry: nxt[16+k] == nxt[k]
            acc.push(sel_m_all.mul(nxt[16 + k].sub(nxt[k])));
        }
        acc.push(sel_m_all.mul(nxt[15].sub(EF::from_base(DOMAIN_NODE_3))));
        acc.push(sel_m_all.mul(nxt[24].sub(cur[24]))); // preserve y0

        // y_acc & idx_acc updates
        let fac0 = is_t0.add(is_t1.scale(pre.g_t0[0])).add(is_t2.scale(pre.g2_t0[0]));
        acc.push(sel_m0.mul(nxt[25].sub(fac0)));
        acc.push(sel_m0.mul(nxt[26].sub(trit)));
        let fac_l_w = is_t0.mul(sel_ml).add(is_t1.mul(g_sel)).add(is_t2.mul(g2_sel));
        acc.push(sel_ml.mul(nxt[25]).sub(cur[25].mul(fac_l_w)));
        acc.push(sel_ml.mul(nxt[26].sub(cur[26])).sub(p3_sel.mul(trit)));

        // Tree 0 Root Row (off7 = 95): rt0_in, q0_idx_pub, y_acc == y0
        let sel_root = t0_half.mul(eq7[95]);
        for k in 0..5 {
            acc.push(sel_root.mul(out_me[k].add(cur[16 + k]).sub(EF::from_base(pre.ch.rt0_in[k]))));
        }
        // q0_idx_pub across the 23 T0 slots (j = 22..0)
        let mut q0_pub_w = EF::ZERO;
        for b in 0..16 {
            let j = Q0_IN - 1 - b;
            q0_pub_w = q0_pub_w.add(eq5[b].mul(om7).scale(F(pre.ch.q0_idx[j] as u64)));
        }
        for b in 16..19 {
            let j0 = Q0_IN - 1 - (16 + 2 * (b - 16));
            let j1 = j0 - 1;
            q0_pub_w = q0_pub_w
                .add(eq5[b].mul(om7).scale(F(pre.ch.q0_idx[j0] as u64)))
                .add(eq5[b].mul(r7).scale(F(pre.ch.q0_idx[j1] as u64)));
        }
        q0_pub_w = q0_pub_w.add(eq5[19].mul(om7).scale(F(pre.ch.q0_idx[0] as u64)));
        acc.push(sel_root.mul(cur[26]).sub(eq7[95].mul(q0_pub_w)));
        acc.push(sel_root.mul(cur[25].sub(cur[24])));
    } else {
        for _ in 0..58 {
            acc.push(EF::ZERO);
        }
    }

    // --------------------------------------------------------- Tree 1 (16 queries)
    if t1_half != EF::ZERO {
        let sel_afin = t1_half.mul(eq7[0]);
        let sel_init = t1_half.mul(eq7[1]);
        let mut sel_ch = [EF::ZERO; 9];
        sel_ch[0] = sel_init;
        for c in 1..9 {
            sel_ch[c] = t1_half.mul(eq7[1 + 5 * c]);
        }
        let mut sel_ch_rest = EF::ZERO;
        for c in 1..9 {
            sel_ch_rest = sel_ch_rest.add(sel_ch[c]);
        }
        let sel_ch_all = sel_init.add(sel_ch_rest);

        // T1_AFIN (off7 = 0): y1..y5, u1*y5 == 1, u2..u16, nxt[16..19] == -a_final(u_j)
        let u1 = cur[32];
        let u2 = cur[33];
        let u3 = cur[34];
        let u4 = cur[35];
        let u8 = cur[36];
        let u12 = cur[37];
        let u16 = cur[38];
        let y5 = cur[39];
        acc.push(sel_afin.mul(cur[25].sub(cur[24].square())));
        acc.push(sel_afin.mul(cur[26].sub(cur[25].square())));
        acc.push(sel_afin.mul(cur[27].sub(cur[26].square())));
        acc.push(sel_afin.mul(cur[28].sub(cur[27].square())));
        acc.push(sel_afin.mul(y5.sub(cur[28].square())));
        acc.push(sel_afin.mul(u1.mul(y5).sub(EF::ONE)));
        acc.push(sel_afin.mul(u2.sub(u1.square())));
        acc.push(sel_afin.mul(u3.sub(u2.mul(u1))));
        acc.push(sel_afin.mul(u4.sub(u2.square())));
        acc.push(sel_afin.mul(u8.sub(u4.square())));
        acc.push(sel_afin.mul(u12.sub(u8.mul(u4))));
        acc.push(sel_afin.mul(u16.sub(u8.square())));

        let mut blk4 = [E3::ZERO; 8];
        for m in 0..8 {
            let a0 = E3::from_inner_ef(pre.ch.a_final_in[4 * m]);
            let a1 = E3::from_inner_ef(pre.ch.a_final_in[4 * m + 1]).scale_ef(u1);
            let a2 = E3::from_inner_ef(pre.ch.a_final_in[4 * m + 2]).scale_ef(u2);
            let a3 = E3::from_inner_ef(pre.ch.a_final_in[4 * m + 3]).scale_ef(u3);
            blk4[m] = a0.add(a1).add(a2).add(a3);
        }
        let b_lo = blk4[0]
            .add(blk4[1].scale_ef(u4))
            .add(blk4[2].scale_ef(u8))
            .add(blk4[3].scale_ef(u12));
        let b_hi = blk4[4]
            .add(blk4[5].scale_ef(u4))
            .add(blk4[6].scale_ef(u8))
            .add(blk4[7].scale_ef(u12));
        let afin_u = b_lo.add(b_hi.scale_ef(u16));
        acc.push_e3(E3::from_slice(&nxt[16..19]).add(afin_u).scale_ef(sel_afin));

        // T1_INIT (off7 = 1): sponge capacity [DOMAIN_LEAF, 98, 0, 0, 0]
        acc.push(sel_init.mul(nxt[11].sub(EF::from_base(DOMAIN_LEAF))));
        acc.push(sel_init.mul(nxt[12].sub(EF::from_base(F((LEAF1_ELEMS * 3 + SALT_ELEMS) as u64)))));
        acc.push(sel_init.mul(nxt[13]));
        acc.push(sel_init.mul(nxt[14]));
        acc.push(sel_init.mul(nxt[15]));

        // Chunks 1..8 capacity preservation + chunk 8 lane 10 == 0
        let delta_me: [EF; RATE] = std::array::from_fn(|i| nxt[i].sub(out_me[i]));
        for i in 11..T {
            acc.push(sel_ch_rest.mul(nxt[i].sub(out_me[i])));
        }
        acc.push(sel_ch[8].mul(delta_me[10]));
        // Preserve y0..y4 across T1_AFIN + all 9 chunk rows
        let sel_y_keep = sel_afin.add(sel_ch_all);
        for k in 0..5 {
            acc.push(sel_y_keep.mul(nxt[24 + k].sub(cur[24 + k])));
        }

        // Unified linear fold_k5 across all 9 chunks (handles 11-mod-3 straddling automatically!)
        let mut v32 = [E3::ZERO; LEAF1_ELEMS];
        for i in 0..RATE {
            v32[i / 3].0[i % 3] = sel_ch[0].mul(nxt[i]);
        }
        for c in 1..9 {
            let base = c * RATE;
            let sc = sel_ch[c];
            for i in 0..RATE {
                let pos = base + i;
                if pos < LEAF1_ELEMS * 3 {
                    v32[pos / 3].0[pos % 3] = sc.mul(delta_me[i]);
                }
            }
        }
        let y5_arr: [EF; K1_IN] = [cur[24], cur[25], cur[26], cur[27], cur[28]];
        let fold_contrib = fold_k5_linear(&v32, &y5_arr, pre);
        let lhs_fold = E3::from_slice(&nxt[16..19])
            .sub(E3::from_slice(&cur[16..19]))
            .scale_ef(sel_ch_all);
        acc.push_e3(lhs_fold.sub(fold_contrib));

        // Leaf Perm 8 exit (off7 = 46): fold_acc == 0 AND load Merkle lvl 0!
        let sel_m0 = t1_half.mul(eq7[46]);
        acc.push_e3(E3::from_slice(&cur[16..19]).scale_ef(sel_m0));

        // Tree 1 3-ary Merkle levels l = 0..12 (load rows at off7 = 46 + 5*l)
        let mut sel_ml = EF::ZERO;
        let mut g_sel = EF::ZERO;
        let mut g2_sel = EF::ZERO;
        let mut p3_sel = EF::ZERO;
        for l in 1..MERKLE3_DEPTH {
            let sl = t1_half.mul(eq7[46 + 5 * l]);
            sel_ml = sel_ml.add(sl);
            g_sel = g_sel.add(sl.scale(pre.g_t1[l]));
            g2_sel = g2_sel.add(sl.scale(pre.g2_t1[l]));
            p3_sel = p3_sel.add(sl.scale(pre.pow3_13[l]));
        }
        let sel_m_all = sel_m0.add(sel_ml);

        let trit = cur[C_TRIT];
        let tm1 = trit.sub(EF::ONE);
        let tm2 = trit.sub(EF::from_base(F(2)));
        acc.push(sel_m_all.mul(trit.mul(tm1).mul(tm2)));

        let is_t0 = tm1.mul(tm2).scale(F(INV_2));
        let is_t1 = trit.mul(tm2.neg());
        let is_t2 = trit.mul(tm1).scale(F(INV_2));

        for k in 0..5 {
            let h_w = sel_m0.mul(out_me[k]).add(sel_ml.mul(out_me[k].add(cur[16 + k])));
            acc.push(is_t0.mul(sel_m_all.mul(nxt[k]).sub(h_w)));
            acc.push(is_t1.mul(sel_m_all.mul(nxt[5 + k]).sub(h_w)));
            acc.push(is_t2.mul(sel_m_all.mul(nxt[10 + k]).sub(h_w)));
            acc.push(sel_m_all.mul(nxt[16 + k].sub(nxt[k])));
        }
        acc.push(sel_m_all.mul(nxt[15].sub(EF::from_base(DOMAIN_NODE_3))));
        acc.push(sel_m_all.mul(nxt[24].sub(cur[24])));

        let fac0 = is_t0.add(is_t1.scale(pre.g_t1[0])).add(is_t2.scale(pre.g2_t1[0]));
        acc.push(sel_m0.mul(nxt[25].sub(fac0)));
        acc.push(sel_m0.mul(nxt[26].sub(trit)));
        let fac_l_w = is_t0.mul(sel_ml).add(is_t1.mul(g_sel)).add(is_t2.mul(g2_sel));
        acc.push(sel_ml.mul(nxt[25]).sub(cur[25].mul(fac_l_w)));
        acc.push(sel_ml.mul(nxt[26].sub(cur[26])).sub(p3_sel.mul(trit)));

        // Tree 1 Root Row (off7 = 111): rt1_in, q1_idx_pub, y_acc == y0
        let sel_root = t1_half.mul(eq7[111]);
        for k in 0..5 {
            acc.push(sel_root.mul(out_me[k].add(cur[16 + k]).sub(EF::from_base(pre.ch.rt1_in[k]))));
        }
        let mut q1_pub_w = EF::ZERO;
        for j in 0..Q1_IN {
            q1_pub_w = q1_pub_w.add(eq5[j].mul(r7).scale(F(pre.ch.q1_idx[j] as u64)));
        }
        acc.push(sel_root.mul(cur[26]).sub(eq7[111].mul(q1_pub_w)));
        acc.push(sel_root.mul(cur[25].sub(cur[24])));
    } else {
        for _ in 0..71 {
            acc.push(EF::ZERO);
        }
    }

    // --------------------------------------------------------- Global `acc_s0` Chain Across Blocks 0..19
    if b_0_19 != EF::ZERO {
        let sel_start = eq5[0].mul(om7).mul(eq7[0]);
        let sel_t0_upd = t0_half.mul(eq7[30]);
        let sel_t0_end = eq5[19].mul(om7).mul(eq7[95]);
        // Keep acc_s0 on every row in Blocks 0..19 EXCEPT the 23 T0 update rows AND the last row of block 19 (5119 -> 5120)
        let sel_blk19_last = eq5[19].mul(r7).mul(eq7[127]);
        let sel_keep = b_0_19.sub(sel_t0_upd).sub(sel_blk19_last);

        let cur_s0 = E3::from_slice(&cur[21..24]);
        let nxt_s0 = E3::from_slice(&nxt[21..24]);
        acc.push_e3(cur_s0.scale_ef(sel_start));
        acc.push_e3(nxt_s0.sub(cur_s0).scale_ef(sel_keep));
        acc.push_e3(
            nxt_s0
                .sub(cur_s0.mul_const(pre.ch.gamma_0).add(E3::from_slice(&cur[16..19])))
                .scale_ef(sel_t0_upd),
        );
        acc.push_e3(
            cur_s0
                .mul_const(pre.gamma0_sq)
                .sub(E3::from_inner_ef(pre.ch.sum_s0))
                .scale_ef(sel_t0_end),
        );
    } else {
        for _ in 0..12 {
            acc.push(EF::ZERO);
        }
    }
}

/// Evaluate Region C: ELF Stream (Blocks 20..26, `292` perms -> `PROG_HASH_GL16` & `pub_elf[0..6]`).
fn eval_elf_region(
    acc: &mut Acc,
    cur: &[EF; OUTER_N_COLS],
    nxt: &[EF; OUTER_N_NEXT],
    out_me: &[EF; T],
    eq5: &[EF; 32],
    eq7: &[EF; 128],
    r7: EF,
    om7: EF,
    pre: &OuterAirPrecomp,
) {
    let mut b_20_25 = EF::ZERO;
    for b in 20..26 {
        b_20_25 = b_20_25.add(eq5[b]);
    }
    let b_elf = b_20_25.add(eq5[26]);
    if b_elf == EF::ZERO {
        for _ in 0..135 {
            acc.push(EF::ZERO);
        }
        return;
    }

    let eq8_at = |off: usize| -> EF {
        if off < 128 {
            om7.mul(eq7[off])
        } else {
            r7.mul(eq7[off - 128])
        }
    };

    // Initial zero state & header binding at p = 0 (blk=20, off=0)
    let sel_p0 = eq5[20].mul(om7).mul(eq7[0]);
    for i in 0..28 {
        acc.push(sel_p0.mul(cur[i]));
    }
    acc.push(sel_p0.mul(nxt[0].sub(EF::from_base(DOMAIN_ELF_PROG))));
    acc.push(sel_p0.mul(nxt[1].sub(EF::from_base(F(pre.pub_stmt.pc_init as u64)))));

    // Capacity preservation on absorb rows:
    //   k = 0 (off = 0, blks 20..26): nxt[11..16] == cur[11..16]
    //   k = 1..47 (off = 5k, blks 20..25) and k = 1..3 (blk 26): nxt[11..16] == out_me[11..16]
    let sel_abs_cur = b_elf.mul(om7).mul(eq7[0]);
    let mut lo_abs_me_47 = EF::ZERO;
    for k in 1..48 {
        lo_abs_me_47 = lo_abs_me_47.add(eq8_at(5 * k));
    }
    let lo_abs_me_3 = eq8_at(5).add(eq8_at(10)).add(eq8_at(15));
    let sel_abs_me = b_20_25.mul(lo_abs_me_47).add(eq5[26].mul(lo_abs_me_3));
    for i in 11..T {
        acc.push(sel_abs_cur.mul(nxt[i].sub(cur[i])));
        acc.push(sel_abs_me.mul(nxt[i].sub(out_me[i])));
    }

    // Block-end exit & idle copy in Blocks 20..25:
    //   off = 240 (exit of perm 47): nxt[0..16] == out_me[0..16], nxt[16..28] == cur[16..28]
    //   off = 241..255: nxt[0..28] == cur[0..28]
    let sel_blk_exit = b_20_25.mul(eq8_at(240));
    let mut lo_idle = EF::ZERO;
    for off in 241..256 {
        lo_idle = lo_idle.add(eq8_at(off));
    }
    let sel_blk_idle = b_20_25.mul(lo_idle);
    for i in 0..T {
        acc.push(sel_blk_exit.mul(nxt[i].sub(out_me[i])));
        acc.push(sel_blk_idle.mul(nxt[i].sub(cur[i])));
    }
    let sel_copy_carries = sel_blk_exit.add(sel_blk_idle);
    for j in 0..12 {
        acc.push(sel_copy_carries.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    // Final perm 291 padding guard (blk=26, off=15): delta_me[1..11] == 0
    let sel_p291_abs = eq5[26].mul(om7).mul(eq7[15]);
    for l in 1..RATE {
        acc.push(sel_p291_abs.mul(nxt[l].sub(out_me[l])));
    }

    // Final perm 291 exit (blk=26, off=20): PROG_HASH_GL16 & pub_elf[2..6]
    let sel_p291_exit = eq5[26].mul(om7).mul(eq7[20]);
    for k in 0..5 {
        acc.push(
            sel_p291_exit.mul(out_me[k].sub(EF::from_base(pre.pub_stmt.prog_hash_gl16[k]))),
        );
    }
    for m in 0..4 {
        acc.push_e3(
            E3::from_slice(&cur[16 + 3 * m..19 + 3 * m])
                .sub(E3::from_inner_ef(pre.ch.pub_elf[2 + m]))
                .scale_ef(sel_p291_exit),
        );
    }

    // Simultaneous 6-MLE accumulation over all 292 ELF perms!
    let delta_cur: [EF; RATE] = std::array::from_fn(|l| nxt[l].sub(cur[l]));
    let delta_me: [EF; RATE] = std::array::from_fn(|l| nxt[l].sub(out_me[l]));

    // ROM phase: p = 0..202 update nxt[16..22] == cur[16..22] + d_rom; p = 203 checks cur + d_rom == pub_elf[0..2]
    let mut sel_rom_upd = EF::ZERO;
    let mut rom_act_d = E3::ZERO;
    let mut rom_fp_d = E3::ZERO;
    for p in 0..203usize {
        let blk = BLK_ELF_START + p / ELF_PERMS_PER_BLK;
        if eq5[blk] == EF::ZERO {
            continue;
        }
        let k = p % ELF_PERMS_PER_BLK;
        let sp = eq5[blk].mul(eq8_at(5 * k));
        sel_rom_upd = sel_rom_upd.add(sp);
        let d = if k == 0 { &delta_cur } else { &delta_me };
        for l in 0..RATE {
            let dl = sp.mul(d[l]);
            let wa = pre.elf_rom_act_w[p][l];
            if wa != EF::ZERO {
                rom_act_d = rom_act_d.add(E3::from_inner_ef(wa).scale_ef(dl));
            }
            let wf = pre.elf_rom_fp_w[p][l];
            if wf != EF::ZERO {
                rom_fp_d = rom_fp_d.add(E3::from_inner_ef(wf).scale_ef(dl));
            }
        }
    }
    acc.push_e3(
        E3::from_slice(&nxt[16..19])
            .sub(E3::from_slice(&cur[16..19]))
            .scale_ef(sel_rom_upd)
            .sub(rom_act_d),
    );
    acc.push_e3(
        E3::from_slice(&nxt[19..22])
            .sub(E3::from_slice(&cur[19..22]))
            .scale_ef(sel_rom_upd)
            .sub(rom_fp_d),
    );

    // Boundary perm p = 203 (blk=24, k=11, off=55): check pub_elf[0..2] AND init pub_elf[2..6]
    let sel_p203 = eq5[24].mul(om7).mul(eq7[55]);
    let mut r203_act = E3::ZERO;
    let mut r203_fp = E3::ZERO;
    if sel_p203 != EF::ZERO {
        for l in 0..RATE {
            let dl = sel_p203.mul(delta_me[l]);
            if pre.elf_rom_act_w[203][l] != EF::ZERO {
                r203_act = r203_act.add(E3::from_inner_ef(pre.elf_rom_act_w[203][l]).scale_ef(dl));
            }
            if pre.elf_rom_fp_w[203][l] != EF::ZERO {
                r203_fp = r203_fp.add(E3::from_inner_ef(pre.elf_rom_fp_w[203][l]).scale_ef(dl));
            }
        }
    }
    acc.push_e3(
        E3::from_slice(&cur[16..19])
            .sub(E3::from_inner_ef(pre.ch.pub_elf[0]))
            .scale_ef(sel_p203)
            .add(r203_act),
    );
    acc.push_e3(
        E3::from_slice(&cur[19..22])
            .sub(E3::from_inner_ef(pre.ch.pub_elf[1]))
            .scale_ef(sel_p203)
            .add(r203_fp),
    );

    // INIT phase: p = 203 initializes nxt[16..28] == d_init(203); p = 204..291 updates nxt == cur + d_init(p)
    let mut sel_init_upd = EF::ZERO;
    let mut init_d = [E3::ZERO; 4];
    for p in 203..ELF_STREAM_PERMS {
        let blk = BLK_ELF_START + p / ELF_PERMS_PER_BLK;
        if eq5[blk] == EF::ZERO {
            continue;
        }
        let k = p % ELF_PERMS_PER_BLK;
        let sp = eq5[blk].mul(eq8_at(5 * k));
        if p > 203 {
            sel_init_upd = sel_init_upd.add(sp);
        }
        let d = if k == 0 { &delta_cur } else { &delta_me };
        let q = p - 203;
        for l in 0..RATE {
            let dl = sp.mul(d[l]);
            if pre.elf_init_act_w[q][l] != EF::ZERO {
                init_d[0] = init_d[0].add(E3::from_inner_ef(pre.elf_init_act_w[q][l]).scale_ef(dl));
            }
            if pre.elf_init_addr_w[q][l] != EF::ZERO {
                init_d[1] = init_d[1].add(E3::from_inner_ef(pre.elf_init_addr_w[q][l]).scale_ef(dl));
            }
            if pre.elf_init_val_w[q][l] != EF::ZERO {
                init_d[2] = init_d[2].add(E3::from_inner_ef(pre.elf_init_val_w[q][l]).scale_ef(dl));
            }
            if pre.elf_init_last_w[q][l] != EF::ZERO {
                init_d[3] = init_d[3].add(E3::from_inner_ef(pre.elf_init_last_w[q][l]).scale_ef(dl));
            }
        }
    }
    let sel_init_all = sel_p203.add(sel_init_upd);
    for m in 0..4 {
        let lhs = E3::from_slice(&nxt[16 + 3 * m..19 + 3 * m])
            .scale_ef(sel_init_all)
            .sub(E3::from_slice(&cur[16 + 3 * m..19 + 3 * m]).scale_ef(sel_init_upd));
        acc.push_e3(lhs.sub(init_d[m]));
    }
}

/// Evaluate Region D: Inner Transcript (191 perms), 4-ary GKR-LogUp, ZC/SH/WHIR SC, 13 PoWs, 39 qIdx & Terminals!
fn eval_transcript_region(
    acc: &mut Acc,
    cur: &[EF; OUTER_N_COLS],
    nxt: &[EF; OUTER_N_NEXT],
    out_me: &[EF; T],
    eq5: &[EF; 32],
    eq7: &[EF; 128],
    r7: EF,
    om7: EF,
    pre: &OuterAirPrecomp,
) {
    let b_tr = eq5[27].add(eq5[28]).add(eq5[29]).add(eq5[30]).add(eq5[31]);
    if b_tr == EF::ZERO {
        for _ in 0..297 {
            acc.push(EF::ZERO);
        }
        return;
    }

    let eq_row = |row: usize| -> EF {
        let blk = row >> 8;
        let off = row & 255;
        let b = eq5[blk];
        if b == EF::ZERO {
            return EF::ZERO;
        }
        if off < 128 {
            b.mul(om7).mul(eq7[off])
        } else {
            b.mul(r7).mul(eq7[off - 128])
        }
    };
    let eq_abs = |p: usize| eq_row(tr_perm_start(p) - 1);
    let eq_exit = |p: usize| eq_row(tr_perm_start(p) + 4);

    let delta_cur: [EF; RATE] = std::array::from_fn(|l| nxt[l].sub(cur[l]));
    let delta_me: [EF; RATE] = std::array::from_fn(|l| nxt[l].sub(out_me[l]));
    let delta_for = |p: usize| -> &[EF; RATE] {
        if tr_abs_uses_cur(p) {
            &delta_cur
        } else {
            &delta_me
        }
    };

    // --------------------------------------------------------- 1. Capacity Preservation & Copy Rows
    let mut sel_cap_cur = EF::ZERO;
    let mut sel_cap_me = EF::ZERO;
    for p in 0..TR_TOTAL_PERMS {
        if p == 168 || p == 169 || p == 190 {
            continue; // pure 16-col copy from previous qIdx/copy row
        }
        let sa = eq_abs(p);
        if tr_abs_uses_cur(p) {
            sel_cap_cur = sel_cap_cur.add(sa);
        } else {
            sel_cap_me = sel_cap_me.add(sa);
        }
    }
    for i in 11..T {
        acc.push(sel_cap_cur.mul(nxt[i].sub(cur[i])));
        acc.push(sel_cap_me.mul(nxt[i].sub(out_me[i])));
    }

    // Perm exits that copy out_me -> nxt[0..16]
    let mut sel_exit_copy = EF::ZERO;
    let mut sel_exit_c31 = EF::ZERO;
    let mut sel_exit_c19 = EF::ZERO;
    for p in 0..TR_TOTAL_PERMS {
        if tr_exit_copies_me(p) {
            let se = eq_exit(p);
            sel_exit_copy = sel_exit_copy.add(se);
            if p == 47 || p == 95 || p == 143 {
                sel_exit_c31 = sel_exit_c31.add(se);
            } else if p != 189 && p != 190 {
                sel_exit_c19 = sel_exit_c19.add(se);
            }
        }
    }
    for i in 0..T {
        acc.push(sel_exit_copy.mul(nxt[i].sub(out_me[i])));
    }

    // Non-perm rows that preserve state[0..16] and carries
    let mut sel_copy_st16 = EF::ZERO;
    let mut sel_copy_c19 = EF::ZERO;
    let mut sel_copy_c31 = EF::ZERO;
    for blk in [27usize, 28, 29] {
        if eq5[blk] != EF::ZERO {
            for off in 241..256 {
                let s = eq_row(blk * 256 + off);
                sel_copy_st16 = sel_copy_st16.add(s);
                sel_copy_c31 = sel_copy_c31.add(s);
            }
        }
    }
    if eq5[30] != EF::ZERO {
        for off in 81..128 {
            let s = eq_row(30 * 256 + off);
            sel_copy_st16 = sel_copy_st16.add(s);
            sel_copy_c19 = sel_copy_c19.add(s);
        }
        for s_i in 0..K0_IN {
            let s_pow = eq_row(30 * 256 + 134 + 8 * s_i);
            let s_cp = eq_row(30 * 256 + 135 + 8 * s_i);
            let sum = s_pow.add(s_cp);
            sel_copy_st16 = sel_copy_st16.add(sum);
            sel_copy_c19 = sel_copy_c19.add(sum);
        }
        for off in (187..=197).chain(203..=213).chain(219..=255) {
            let s = eq_row(30 * 256 + off);
            sel_copy_st16 = sel_copy_st16.add(s);
            sel_copy_c19 = sel_copy_c19.add(s);
        }
    }
    if eq5[31] != EF::ZERO {
        for s_i in 0..K1_IN {
            let s_pow = eq_row(31 * 256 + 6 + 8 * s_i);
            let s_cp = eq_row(31 * 256 + 7 + 8 * s_i);
            let sum = s_pow.add(s_cp);
            sel_copy_st16 = sel_copy_st16.add(sum);
            sel_copy_c19 = sel_copy_c19.add(sum);
        }
        for off in 116..=127 {
            sel_copy_st16 = sel_copy_st16.add(eq_row(31 * 256 + off));
        }
        for off in 133..=137 {
            sel_copy_st16 = sel_copy_st16.add(eq_row(31 * 256 + off));
        }
    }
    for i in 0..T {
        acc.push(sel_copy_st16.mul(nxt[i].sub(cur[i])));
    }
    let sel_carry_16_19 = sel_exit_c31.add(sel_exit_c19).add(sel_copy_c31).add(sel_copy_c19);
    let sel_carry_19_31 = sel_exit_c31.add(sel_copy_c31);
    for j in 0..3 {
        acc.push(sel_carry_16_19.mul(nxt[16 + j].sub(cur[16 + j])));
    }
    for j in 3..15 {
        acc.push(sel_carry_19_31.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    // --------------------------------------------------------- 2. Init (Perm 0) & Public Absorbs (Perms 1..5, 130..148, 175..183)
    // Perm 0: cur[0..16] == 0, nxt[0..4] == DOMAIN_FS_IN, nxt[4..16] == 0
    let sel_p0 = eq_abs(0);
    for i in 0..T {
        acc.push(sel_p0.mul(cur[i]));
    }
    for i in 0..4 {
        acc.push(sel_p0.mul(nxt[i].sub(EF::from_base(DOMAIN_FS_IN[i]))));
    }
    for i in 4..RATE {
        acc.push(sel_p0.mul(nxt[i]));
    }

    // Batched public chunk absorbs: sum_p sel_p * (delta[l] - pub_val[p][l]) == 0 (only 11 + 11 constraints!)
    let mut pub_cur_s = [EF::ZERO; RATE];
    let mut pub_cur_v = [EF::ZERO; RATE];
    let mut pub_me_s = [EF::ZERO; RATE];
    let mut pub_me_v = [EF::ZERO; RATE];

    let mut add_pub = |p: usize, l: usize, val: F| {
        let sp = eq_abs(p);
        if sp == EF::ZERO {
            return;
        }
        if tr_abs_uses_cur(p) {
            pub_cur_s[l] = pub_cur_s[l].add(sp);
            pub_cur_v[l] = pub_cur_v[l].add(sp.scale(val));
        } else {
            pub_me_s[l] = pub_me_s[l].add(sp);
            pub_me_v[l] = pub_me_v[l].add(sp.scale(val));
        }
    };

    // Perms 1..=5: header[12] || pub_stmt[37] || rt0_in[5] (Perm 5 lane 10 == 0)
    for k in 0..5 {
        for l in 0..RATE {
            add_pub(1 + k, l, pre.tr_hdr_chunks[k][l]);
        }
    }
    // Perms 130..=147: full 11 lanes of col_eval/next_eval; Perm 148: lanes 0..6
    for k in 0..18 {
        for l in 0..RATE {
            add_pub(130 + k, l, pre.tr_col_chunks[k][l]);
        }
    }
    for l in 0..6 {
        add_pub(148, l, pre.tr_col_chunks[18][l]);
    }
    // Perm 166: rt1_in[0..5], lanes 5..11 == 0
    for l in 0..5 {
        add_pub(166, l, pre.ch.rt1_in[l]);
    }
    for l in 5..RATE {
        add_pub(166, l, F::ZERO);
    }
    // Perm 167: ood_y1[0..3], TAG_POW at lane 3, lanes 5..11 == 0 (lane 4 is q0_pow nonce!)
    for l in 0..3 {
        add_pub(167, l, pre.ch.ood_y1.0[l]);
    }
    add_pub(167, 3, TAG_POW);
    for l in 5..RATE {
        add_pub(167, l, F::ZERO);
    }
    // Perms 160..=165 (R0) & 170..=174 (R1): TAG_POW at lane 6, lanes 8..11 == 0
    for p in (160..=165).chain(170..=174) {
        add_pub(p, 6, TAG_POW);
        for l in 8..RATE {
            add_pub(p, l, F::ZERO);
        }
    }
    // Perms 175..=182: full 11 lanes of a_final_in; Perm 183: lanes 0..8
    for k in 0..8 {
        for l in 0..RATE {
            add_pub(175 + k, l, pre.tr_afin_chunks[k][l]);
        }
    }
    for l in 0..8 {
        add_pub(183, l, pre.tr_afin_chunks[8][l]);
    }
    // Zero-padded tails on witness-absorb perms:
    //   Perm 7 (Layer 0 tail): lanes 1..11 == 0
    for l in 1..RATE {
        add_pub(7, l, F::ZERO);
    }
    //   GKR SC Perm B (36 rounds): lanes 4..11 == 0
    for m in &pre.gkr_sc {
        for l in 4..RATE {
            add_pub(m.perm_a + 1, l, F::ZERO);
        }
    }
    //   GKR Child Perm C (6 layers): lanes 2..11 == 0
    for m in &pre.gkr_child {
        for l in 2..RATE {
            add_pub(m.perm_a + 2, l, F::ZERO);
        }
    }
    //   Perm 98 (h_zc): lanes 3..11 == 0; Perms 99..=102 (pure squeeze): lanes 0..11 == 0
    for l in 3..RATE {
        add_pub(98, l, F::ZERO);
    }
    for p in 99..=102 {
        for l in 0..RATE {
            add_pub(p, l, F::ZERO);
        }
    }
    //   ZC SC Perm C (9 rounds): lanes 2..11 == 0
    for m in &pre.zc_sc {
        for l in 2..RATE {
            add_pub(m.perm_a + 2, l, F::ZERO);
        }
    }
    //   Perm 149 (h_sh[2]): lanes 1..11 == 0
    for l in 1..RATE {
        add_pub(149, l, F::ZERO);
    }
    //   SH SC (9 rounds) + Perm 159 (sigma_shift, v_g_sh): lanes 6..11 == 0
    for p in 150..=159 {
        for l in 6..RATE {
            add_pub(p, l, F::ZERO);
        }
    }
    //   Perm 184 (fin_sc[0][1]): lanes 3..11 == 0; Perms 185..=188 (fin_sc[1..4]): lanes 6..11 == 0
    for l in 3..RATE {
        add_pub(184, l, F::ZERO);
    }
    for p in 185..=188 {
        for l in 6..RATE {
            add_pub(p, l, F::ZERO);
        }
    }
    //   Perm 189 (q1_pow): lane 0 == TAG_POW, lanes 2..11 == 0
    add_pub(189, 0, TAG_POW);
    for l in 2..RATE {
        add_pub(189, l, F::ZERO);
    }

    for l in 0..RATE {
        acc.push(pub_cur_s[l].mul(delta_cur[l]).sub(pub_cur_v[l]));
        acc.push(pub_me_s[l].mul(delta_me[l]).sub(pub_me_v[l]));
    }

    // --------------------------------------------------------- 3. Batched Public Squeeze Bindings (`out_me[0..9]`)
    let mut sq_s = [EF::ZERO; 9];
    let mut sq_v = [EF::ZERO; 9];
    let mut add_sq_ef = |p: usize, lane_start: usize, expected: EF| {
        let se = eq_exit(p);
        if se == EF::ZERO {
            return;
        }
        for j in 0..3 {
            sq_s[lane_start + j] = sq_s[lane_start + j].add(se);
            sq_v[lane_start + j] = sq_v[lane_start + j].add(se.scale(expected.0[j]));
        }
    };
    add_sq_ef(5, 0, pre.ch.gamma_lu);
    add_sq_ef(5, 3, pre.ch.beta_lu);
    add_sq_ef(7, 0, pre.ch.gkr_r[0]);
    for m in &pre.gkr_sc {
        add_sq_ef(m.perm_a + 1, 0, m.ri);
    }
    for m in &pre.gkr_child {
        add_sq_ef(m.perm_a + 2, 0, m.s0);
        add_sq_ef(m.perm_a + 2, 3, m.s1);
    }
    add_sq_ef(98, 0, pre.ch.alpha_air);
    add_sq_ef(101, 3, pre.ch.lambda_lu);
    add_sq_ef(101, 6, pre.ch.kappa);
    add_sq_ef(102, 0, pre.ch.rho_zc);
    for m in &pre.zc_sc {
        add_sq_ef(m.perm_a + 2, 0, m.ri);
    }
    add_sq_ef(149, 0, pre.ch.beta_sh);
    add_sq_ef(149, 3, pre.ch.rho_sh);
    for m in &pre.sh_sc {
        add_sq_ef(m.perm, 0, m.ri);
    }
    add_sq_ef(159, 0, pre.ch.gamma_col);
    add_sq_ef(159, 3, pre.ch.eta);
    add_sq_ef(166, 0, pre.ch.ood_z1);
    for m in &pre.fin_sc {
        add_sq_ef(m.perm, 0, m.ri);
    }
    for l in 0..9 {
        acc.push(sq_s[l].mul(out_me[l]).sub(sq_v[l]));
    }
    // gamma_0 checked on row (blk=30, off=220) at cur[2..5]
    let sel_g0_row = eq_row(30 * 256 + 220);
    acc.push_e3(
        E3::from_slice(&cur[2..5])
            .sub(E3::from_inner_ef(pre.ch.gamma_0))
            .scale_ef(sel_g0_row),
    );

    // --------------------------------------------------------- 4. GKR Layer 0 (`inv_den0` guard + `pl0*qr0 + pr0*ql0 == 0`)
    let sel_l0_a = eq_abs(6);
    if sel_l0_a != EF::ZERO {
        let pl0 = E3::from_slice(&delta_me[0..3]);
        let ql0 = E3::from_slice(&delta_me[3..6]);
        let pr0 = E3::from_slice(&delta_me[6..9]);
        let qr0 = E3([delta_me[9], delta_me[10], nxt[28]]);
        let inv_den0 = E3::from_slice(&cur[16..19]);
        let s0_0 = pre.ch.gkr_r[0];
        let om_s0 = EF::ONE.sub(s0_0);

        // pl0*qr0 + pr0*ql0 == 0
        acc.push_e3(pl0.mul(qr0).add(pr0.mul(ql0)).scale_ef(sel_l0_a));
        // (ql0 * qr0) * inv_den0 == 1
        acc.push_e3(ql0.mul(qr0).mul(inv_den0).sub(E3::ONE).scale_ef(sel_l0_a));
        // nxt[16..19] == (1-s0_0)*pl0 + s0_0*pr0
        let p_c0 = pl0.mul_const(om_s0).add(pr0.mul_const(s0_0));
        let q_c0 = ql0.mul_const(om_s0).add(qr0.mul_const(s0_0));
        acc.push_e3(E3::from_slice(&nxt[16..19]).sub(p_c0).scale_ef(sel_l0_a));
        acc.push_e3(E3::from_slice(&nxt[19..22]).sub(q_c0).scale_ef(sel_l0_a));
    } else {
        for _ in 0..12 {
            acc.push(EF::ZERO);
        }
    }
    let sel_l0_b = eq_abs(7);
    acc.push(sel_l0_b.mul(delta_me[0].sub(cur[28])));
    for j in 0..6 {
        acc.push(sel_l0_b.mul(nxt[16 + j].sub(cur[16 + j])));
    }
    // Layer 0 exit (Perm 7 exit -> Layer 1 claim_in = p_c0 + lambda_1 * q_c0, lambda_1 = out_me[3..6])
    let sel_l0_exit = eq_exit(7);
    let lam1 = E3::from_slice(&out_me[3..6]);
    let cl1 = E3::from_slice(&cur[16..19]).add(lam1.mul(E3::from_slice(&cur[19..22])));
    acc.push_e3(E3::from_slice(&nxt[19..22]).sub(lam1).scale_ef(sel_l0_exit));
    // Note: Perm 7 exit IS ALSO Perm 8 absorb (Layer 1 SC round 0 Perm A)!
    // So Layer 1 round 0 uses `cl1` directly as its `claim_in` instead of `cur[16..19]`!

    // --------------------------------------------------------- 5. GKR Layers 1..=6 (36 deg-5 SC rounds + 6 child combines)
    let cur_claim = E3::from_slice(&cur[16..19]);
    let cur_lam = E3::from_slice(&cur[19..22]);
    let nxt_claim = E3::from_slice(&nxt[16..19]);
    let nxt_lam = E3::from_slice(&nxt[19..22]);

    // First-round-of-layer-k absorb IS the exit of previous layer's Perm C (or Perm 7 for k=1),
    // where claim_in = p_next + lambda_k * q_next and lambda_k = out_me[6..9] (or out_me[3..6] for k=1)!
    let mut sel_gkr_sc_lam_keep = EF::ZERO;
    let mut gkr_sc_lhs = E3::ZERO;
    let mut gkr_sc_rhs = E3::ZERO;

    for (idx, m) in pre.gkr_sc.iter().enumerate() {
        let pa = m.perm_a;
        let pb = pa + 1;
        let sa = eq_abs(pa);
        let sb = eq_abs(pb);

        // Perm A
        if sa != EF::ZERO {
            let da = delta_for(pa);
            let c0 = E3::from_slice(&da[0..3]);
            let c2 = E3::from_slice(&da[3..6]);
            let c3 = E3::from_slice(&da[6..9]);
            let c4_lo = E3([da[9], da[10], EF::ZERO]);
            let is_layer_first = idx == 0 || idx == 1 || idx == 4 || idx == 9 || idx == 16 || idx == 25;
            let cin = if idx == 0 {
                cl1
            } else if is_layer_first {
                let lam_new = E3::from_slice(&out_me[6..9]);
                cur_claim.add(lam_new.mul(cur_lam))
            } else {
                sel_gkr_sc_lam_keep = sel_gkr_sc_lam_keep.add(sa);
                cur_claim
            };
            let upd = cin
                .mul_const(m.ri)
                .add(c0.mul_const(m.c0_w))
                .add(c2.mul_const(m.c2_w))
                .add(c3.mul_const(m.c3_w))
                .add(c4_lo.mul_const(m.c4_w));
            gkr_sc_lhs = gkr_sc_lhs.add(nxt_claim.scale_ef(sa));
            gkr_sc_rhs = gkr_sc_rhs.add(upd.scale_ef(sa));
        }

        // Perm B
        if sb != EF::ZERO {
            let db = delta_for(pb);
            let c4_hi = E3([EF::ZERO, EF::ZERO, db[0]]);
            let c5 = E3::from_slice(&db[1..4]);
            let upd = cur_claim.add(c4_hi.mul_const(m.c4_w)).add(c5.mul_const(m.c5_w));
            gkr_sc_lhs = gkr_sc_lhs.add(nxt_claim.scale_ef(sb));
            gkr_sc_rhs = gkr_sc_rhs.add(upd.scale_ef(sb));
            sel_gkr_sc_lam_keep = sel_gkr_sc_lam_keep.add(sb);
        }
    }
    acc.push_e3(gkr_sc_lhs.sub(gkr_sc_rhs));
    acc.push_e3(nxt_lam.sub(cur_lam).scale_ef(sel_gkr_sc_lam_keep));

    // GKR Layers 1..=5 Perm C exit -> nxt_lam == out_me[6..9]
    let mut sel_c_exit_15 = EF::ZERO;
    for k in 1..6 {
        sel_c_exit_15 = sel_c_exit_15.add(eq_exit(pre.gkr_child[k - 1].perm_a + 2));
    }
    acc.push_e3(nxt_lam.sub(E3::from_slice(&out_me[6..9])).scale_ef(sel_c_exit_15));

    // GKR Child Combines (Perm A, Perm B, Perm C for ALL 6 layers!)
    // Perm A: eq_gkr * (p_out + lambda_k * q_out) == claim_end; nxt[22..25] == w0*p0+w1*p1; nxt[25..28] == w0*q0+w1*q1
    let mut sel_ca = EF::ZERO;
    let mut eq_gkr_w = E3::ZERO;
    let mut w0_w = E3::ZERO;
    let mut w1_w = E3::ZERO;
    let mut sel_cb_cur = EF::ZERO;
    let mut sel_cb_me = EF::ZERO;
    let mut w2_cur = E3::ZERO;
    let mut w3_cur = E3::ZERO;
    let mut w2_me = E3::ZERO;
    let mut w3_me = E3::ZERO;
    let mut sel_cc = EF::ZERO;
    for m in &pre.gkr_child {
        let sa = eq_abs(m.perm_a);
        if sa != EF::ZERO {
            // Note: all 6 child Perm A's (10, 19, 32, 49, 70, 95) use delta_me!
            debug_assert!(!tr_abs_uses_cur(m.perm_a));
            sel_ca = sel_ca.add(sa);
            eq_gkr_w = eq_gkr_w.add(E3::from_inner_ef(m.eq_gkr).scale_ef(sa));
            w0_w = w0_w.add(E3::from_inner_ef(m.w[0]).scale_ef(sa));
            w1_w = w1_w.add(E3::from_inner_ef(m.w[1]).scale_ef(sa));
        }
        let sb = eq_abs(m.perm_a + 1);
        if sb != EF::ZERO {
            if tr_abs_uses_cur(m.perm_a + 1) {
                // Layer 6 Perm B = Perm 96 (start of Block 29, uses delta_cur!)
                sel_cb_cur = sel_cb_cur.add(sb);
                w2_cur = w2_cur.add(E3::from_inner_ef(m.w[2]).scale_ef(sb));
                w3_cur = w3_cur.add(E3::from_inner_ef(m.w[3]).scale_ef(sb));
            } else {
                sel_cb_me = sel_cb_me.add(sb);
                w2_me = w2_me.add(E3::from_inner_ef(m.w[2]).scale_ef(sb));
                w3_me = w3_me.add(E3::from_inner_ef(m.w[3]).scale_ef(sb));
            }
        }
        let sc = eq_abs(m.perm_a + 2);
        if sc != EF::ZERO {
            debug_assert!(!tr_abs_uses_cur(m.perm_a + 2));
            sel_cc = sel_cc.add(sc);
        }
    }

    // Perm A constraints (all use delta_me)
    if sel_ca != EF::ZERO {
        let p0 = E3::from_slice(&delta_me[0..3]);
        let q0 = E3::from_slice(&delta_me[3..6]);
        let p1 = E3::from_slice(&delta_me[6..9]);
        let q1 = E3([delta_me[9], delta_me[10], nxt[28]]);
        let p23 = E3::from_slice(&nxt[16..19]);
        let q23 = E3::from_slice(&nxt[19..22]);
        let p01 = p0.mul(q1).add(p1.mul(q0));
        let q01 = q0.mul(q1);
        let p_out = p01.mul(q23).add(p23.mul(q01));
        let q_out = q01.mul(q23);
        let rhs = eq_gkr_w.mul(p_out.add(cur_lam.mul(q_out)));
        acc.push_e3(cur_claim.scale_ef(sel_ca).sub(rhs));
        acc.push_e3(
            E3::from_slice(&nxt[22..25])
                .scale_ef(sel_ca)
                .sub(w0_w.mul(p0).add(w1_w.mul(p1))),
        );
        acc.push_e3(
            E3::from_slice(&nxt[25..28])
                .scale_ef(sel_ca)
                .sub(w0_w.mul(q0).add(w1_w.mul(q1))),
        );
    } else {
        for _ in 0..9 {
            acc.push(EF::ZERO);
        }
    }

    // Perm B constraints (split into delta_me for Layers 1..5 and delta_cur for Layer 6 Perm 96)
    for (sb, d, w2w, w3w) in [
        (sel_cb_me, &delta_me, w2_me, w3_me),
        (sel_cb_cur, &delta_cur, w2_cur, w3_cur),
    ] {
        if sb != EF::ZERO {
            let p2 = E3::from_slice(&d[1..4]);
            let q2 = E3::from_slice(&d[4..7]);
            let p3 = E3::from_slice(&d[7..10]);
            let q3 = E3([d[10], nxt[22], nxt[23]]);
            acc.push(sb.mul(d[0].sub(cur[28])));
            acc.push_e3(E3::from_slice(&cur[16..19]).sub(p2.mul(q3).add(p3.mul(q2))).scale_ef(sb));
            acc.push_e3(E3::from_slice(&cur[19..22]).sub(q2.mul(q3)).scale_ef(sb));
            acc.push_e3(
                E3::from_slice(&nxt[16..19])
                    .sub(E3::from_slice(&cur[22..25]))
                    .scale_ef(sb)
                    .sub(w2w.mul(p2).add(w3w.mul(p3))),
            );
            acc.push_e3(
                E3::from_slice(&nxt[19..22])
                    .sub(E3::from_slice(&cur[25..28]))
                    .scale_ef(sb)
                    .sub(w2w.mul(q2).add(w3w.mul(q3))),
            );
        } else {
            for _ in 0..13 {
                acc.push(EF::ZERO);
            }
        }
    }

    // Perm C constraints (all use delta_me)
    acc.push(sel_cc.mul(delta_me[0].sub(cur[22])));
    acc.push(sel_cc.mul(delta_me[1].sub(cur[23])));
    for j in 0..6 {
        acc.push(sel_cc.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    // --------------------------------------------------------- 6. ZC Init (`h_zc`) + `eq_tau` + 9 ZC SC + ZC Terminal
    // Perm 98 absorb (Layer 6 Perm C exit): h_zc = delta_me[0..3]
    let sel_p98 = eq_abs(98);
    if sel_p98 != EF::ZERO {
        let h_zc = E3::from_slice(&delta_me[0..3]);
        let leaf_t = cur_claim.add(cur_lam.mul_const(pre.ch.lambda_lu));
        let zc_init = leaf_t.mul_const(pre.ch.kappa).add(h_zc.mul_const(pre.ch.rho_zc));
        let wh_init = E3::from_inner_ef(pre.inpub.sig_col_pub).add(h_zc.mul_const(pre.eta2));
        acc.push_e3(nxt_claim.sub(zc_init).scale_ef(sel_p98));
        acc.push_e3(nxt_lam.sub(wh_init).scale_ef(sel_p98));
        acc.push_e3(E3::from_slice(&nxt[22..25]).sub(E3::ONE).scale_ef(sel_p98));
    } else {
        for _ in 0..9 {
            acc.push(EF::ZERO);
        }
    }

    // eq_tau updates on exits of Perms 98, 99, 100, 101 (= absorbs of 99, 100, 101, 102)
    let eq1_e3 = |v: E3, r: EF| {
        let om_r = EF::ONE.sub(r);
        let two_r_m1 = r.add(r).sub(EF::ONE);
        v.mul_const(two_r_m1).add(E3::from_inner_ef(om_r))
    };
    let cur_eqt = E3::from_slice(&cur[22..25]);
    let nxt_eqt = E3::from_slice(&nxt[22..25]);
    let sel_e98 = eq_exit(98);
    let sel_e99 = eq_exit(99);
    let sel_e100 = eq_exit(100);
    let sel_e101 = eq_exit(101);
    let f98 = eq1_e3(E3::from_slice(&out_me[3..6]), pre.ch.r_zc[0])
        .mul(eq1_e3(E3::from_slice(&out_me[6..9]), pre.ch.r_zc[1]));
    let f99 = eq1_e3(E3::from_slice(&out_me[0..3]), pre.ch.r_zc[2])
        .mul(eq1_e3(E3::from_slice(&out_me[3..6]), pre.ch.r_zc[3]))
        .mul(eq1_e3(E3::from_slice(&out_me[6..9]), pre.ch.r_zc[4]));
    let f100 = eq1_e3(E3::from_slice(&out_me[0..3]), pre.ch.r_zc[5])
        .mul(eq1_e3(E3::from_slice(&out_me[3..6]), pre.ch.r_zc[6]))
        .mul(eq1_e3(E3::from_slice(&out_me[6..9]), pre.ch.r_zc[7]));
    let f101 = eq1_e3(E3::from_slice(&out_me[0..3]), pre.ch.r_zc[8]);
    acc.push_e3(nxt_eqt.sub(cur_eqt.mul(f98)).scale_ef(sel_e98));
    acc.push_e3(nxt_eqt.sub(cur_eqt.mul(f99)).scale_ef(sel_e99));
    acc.push_e3(nxt_eqt.sub(cur_eqt.mul(f100)).scale_ef(sel_e100));
    acc.push_e3(nxt_eqt.sub(cur_eqt.mul(f101)).scale_ef(sel_e101));

    // Preserve zc_claim & whir_acc on Perms 99..=102, and zc_claim/whir_acc/eq_tau on Perms 130..=147
    let sel_keep_99_102 = sel_e98.add(sel_e99).add(sel_e100).add(sel_e101);
    let mut sel_keep_col = EF::ZERO;
    for p in 130..=147 {
        sel_keep_col = sel_keep_col.add(eq_abs(p));
    }
    let sel_keep_zc_wh = sel_keep_99_102.add(sel_keep_col);
    for j in 0..6 {
        acc.push(sel_keep_zc_wh.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    // 9 ZC SC rounds (Perms 103..130, 3 perms each)
    let mut zc_lhs = E3::ZERO;
    let mut zc_rhs = E3::ZERO;
    let mut sel_zc_keep_wh_eqt = EF::ZERO;
    for m in &pre.zc_sc {
        let sa = eq_abs(m.perm_a);
        let sb = eq_abs(m.perm_a + 1);
        let sc = eq_abs(m.perm_a + 2);
        sel_zc_keep_wh_eqt = sel_zc_keep_wh_eqt.add(sa).add(sb).add(sc);
        if sa != EF::ZERO {
            let da = delta_for(m.perm_a);
            let upd = cur_claim
                .mul_const(m.ri)
                .add(E3::from_slice(&da[0..3]).mul_const(m.c0_w))
                .add(E3::from_slice(&da[3..6]).mul_const(m.cd_w[0]))
                .add(E3::from_slice(&da[6..9]).mul_const(m.cd_w[1]))
                .add(E3([da[9], da[10], EF::ZERO]).mul_const(m.cd_w[2]));
            zc_lhs = zc_lhs.add(nxt_claim.scale_ef(sa));
            zc_rhs = zc_rhs.add(upd.scale_ef(sa));
        }
        if sb != EF::ZERO {
            let db = delta_for(m.perm_a + 1);
            let upd = cur_claim
                .add(E3([EF::ZERO, EF::ZERO, db[0]]).mul_const(m.cd_w[2]))
                .add(E3::from_slice(&db[1..4]).mul_const(m.cd_w[3]))
                .add(E3::from_slice(&db[4..7]).mul_const(m.cd_w[4]))
                .add(E3::from_slice(&db[7..10]).mul_const(m.cd_w[5]))
                .add(E3([db[10], EF::ZERO, EF::ZERO]).mul_const(m.cd_w[6]));
            zc_lhs = zc_lhs.add(nxt_claim.scale_ef(sb));
            zc_rhs = zc_rhs.add(upd.scale_ef(sb));
        }
        if sc != EF::ZERO {
            let dc = delta_for(m.perm_a + 2);
            let upd = cur_claim.add(E3([EF::ZERO, dc[0], dc[1]]).mul_const(m.cd_w[6]));
            zc_lhs = zc_lhs.add(nxt_claim.scale_ef(sc));
            zc_rhs = zc_rhs.add(upd.scale_ef(sc));
        }
    }
    acc.push_e3(zc_lhs.sub(zc_rhs));
    // Preserve whir_acc (cols 19..22) on ZC SC rows, and eq_tau (cols 22..25) on ZC SC + Perms 130..147
    for j in 3..6 {
        acc.push(sel_zc_keep_wh_eqt.mul(nxt[16 + j].sub(cur[16 + j])));
    }
    let sel_keep_eqt = sel_zc_keep_wh_eqt.add(sel_keep_col);
    for j in 6..9 {
        acc.push(sel_keep_eqt.mul(nxt[16 + j].sub(cur[16 + j])));
    }

    // ZC Terminal + SH Init on Perm 148 & Perm 149 absorbs
    let sel_p148 = eq_abs(148);
    if sel_p148 != EF::ZERO {
        let v_g_zc = E3::from_slice(&delta_me[6..9]);
        let h_sh_lo = E3([delta_me[9], delta_me[10], EF::ZERO]);
        let exp_zc = cur_eqt
            .mul_const(pre.inpub.air_v_pub)
            .add(E3::from_inner_ef(pre.zc_term_const))
            .add(v_g_zc.mul_const(pre.ch.rho_zc));
        acc.push_e3(cur_claim.sub(exp_zc).scale_ef(sel_p148));
        let sh_i = E3::from_inner_ef(pre.inpub.sig_next_pub).add(h_sh_lo.mul_const(pre.ch.rho_sh));
        let wh_u = cur_lam
            .add(v_g_zc.mul_const(pre.eta3))
            .add(h_sh_lo.mul_const(pre.eta4));
        acc.push_e3(nxt_claim.sub(sh_i).scale_ef(sel_p148));
        acc.push_e3(nxt_lam.sub(wh_u).scale_ef(sel_p148));
    } else {
        for _ in 0..9 {
            acc.push(EF::ZERO);
        }
    }
    let sel_p149 = eq_abs(149);
    let h_sh_hi = E3([EF::ZERO, EF::ZERO, delta_me[0]]);
    acc.push_e3(
        nxt_claim
            .sub(cur_claim.add(h_sh_hi.mul_const(pre.ch.rho_sh)))
            .scale_ef(sel_p149),
    );
    acc.push_e3(
        nxt_lam
            .sub(cur_lam.add(h_sh_hi.mul_const(pre.eta4)))
            .scale_ef(sel_p149),
    );

    // --------------------------------------------------------- 7. 9 SH SC + SH Terminal + WHIR Init/R0/R1/Fin + Terminal
    // Unified deg-2 SC update across SH (150..158), R0 (160..165), R1 (170..174), Fin[1..4] (185..188)!
    let mut deg2_lhs = E3::ZERO;
    let mut deg2_rhs = E3::ZERO;
    let mut sel_sh_all = EF::ZERO;
    for m in pre
        .sh_sc
        .iter()
        .chain(pre.r0_sc.iter())
        .chain(pre.r1_sc.iter())
        .chain(pre.fin_sc[1..].iter())
    {
        let sp = eq_abs(m.perm);
        if m.perm >= 150 && m.perm < 159 {
            sel_sh_all = sel_sh_all.add(sp);
        }
        if sp != EF::ZERO {
            let d = delta_for(m.perm);
            let c0 = E3::from_slice(&d[0..3]);
            let c2 = E3::from_slice(&d[3..6]);
            let upd = cur_claim
                .mul_const(m.ri)
                .add(c0.mul_const(m.c0_w))
                .add(c2.mul_const(m.c2_w));
            deg2_lhs = deg2_lhs.add(nxt_claim.scale_ef(sp));
            deg2_rhs = deg2_rhs.add(upd.scale_ef(sp));
        }
    }
    // Fin SC round 0 splits across Perm 183 (lanes 8..11 = c0) and Perm 184 (lanes 0..3 = c2)
    let sel_p183 = eq_abs(183);
    if sel_p183 != EF::ZERO {
        let m = &pre.fin_sc[0];
        let c0 = E3::from_slice(&delta_me[8..11]);
        let upd = cur_claim.mul_const(m.ri).add(c0.mul_const(m.c0_w));
        deg2_lhs = deg2_lhs.add(nxt_claim.scale_ef(sel_p183));
        deg2_rhs = deg2_rhs.add(upd.scale_ef(sel_p183));
    }
    let sel_p184 = eq_abs(184);
    if sel_p184 != EF::ZERO {
        let m = &pre.fin_sc[0];
        let c2 = E3::from_slice(&delta_me[0..3]);
        let upd = cur_claim.add(c2.mul_const(m.c2_w));
        deg2_lhs = deg2_lhs.add(nxt_claim.scale_ef(sel_p184));
        deg2_rhs = deg2_rhs.add(upd.scale_ef(sel_p184));
    }
    acc.push_e3(deg2_lhs.sub(deg2_rhs));
    // Preserve whir_acc across SH SC rows (cols 19..22)
    acc.push_e3(nxt_lam.sub(cur_lam).scale_ef(sel_sh_all));

    // SH Terminal & WHIR Claim Init on Perm 159 absorb
    let sel_p159 = eq_abs(159);
    let sig_sh = E3::from_slice(&delta_me[0..3]);
    let v_g_sh = E3::from_slice(&delta_me[3..6]);
    let exp_sh = sig_sh
        .mul_const(pre.inpub.t_shift_pub)
        .add(v_g_sh.mul_const(pre.ch.rho_sh));
    acc.push_e3(cur_claim.sub(exp_sh).scale_ef(sel_p159));
    let wh_init = cur_lam
        .add(sig_sh.mul_const(pre.ch.eta))
        .add(v_g_sh.mul_const(pre.eta5));
    acc.push_e3(nxt_claim.sub(wh_init).scale_ef(sel_p159));

    // R0 combine on Perm 166 absorb: whir_claim += gamma_0 * ood_y1 + sum_s0
    let sel_p166 = eq_abs(166);
    acc.push_e3(
        nxt_claim
            .sub(cur_claim.add(E3::from_inner_ef(pre.r0_combine_add)))
            .scale_ef(sel_p166),
    );
    // Preserve whir_claim on Perm 167 absorb and Perms 175..=182 absorbs
    let mut sel_keep_wh = eq_abs(167);
    for p in 175..=182 {
        sel_keep_wh = sel_keep_wh.add(eq_abs(p));
    }
    acc.push_e3(nxt_claim.sub(cur_claim).scale_ef(sel_keep_wh));

    // WHIR Terminal Check on Perm 188 exit (= Perm 189 absorb): whir_claim == w_final_pub * f_fin_pub!
    let sel_wh_term = eq_exit(188);
    acc.push_e3(
        cur_claim
            .sub(E3::from_inner_ef(pre.inpub.w_final_f_fin_pub))
            .scale_ef(sel_wh_term),
    );

    // --------------------------------------------------------- 8. Unified 2-bit Limb `< P` Check for ALL 13 PoWs & ALL 39 qIdx!
    let mut sel_rc_all = EF::ZERO;
    let mut sel_mid_2b = [EF::ZERO; 12];
    let mut sel_mid_1b = [EF::ZERO; 12];
    let mut sel_mid_0 = [EF::ZERO; 12];
    let mut target_w = EF::ZERO;
    let mut pow2_bits_w = EF::ZERO;
    let mut qidx_w = EF::ZERO;
    let mut alpha_chk_s = EF::ZERO;
    let mut alpha_chk_v = E3::ZERO;

    for pm in &pre.pow_rows {
        let s = eq_row(pm.row);
        if s == EF::ZERO {
            continue;
        }
        sel_rc_all = sel_rc_all.add(s);
        target_w = target_w.add(s.mul(cur[0]));
        pow2_bits_w = pow2_bits_w.add(s.scale(F(1u64 << pm.bits)));
        let rem = 32 - pm.bits;
        let full_2b = (rem / 2) as usize;
        let has_odd = (rem % 2) == 1;
        for k in 0..12 {
            if k < full_2b {
                sel_mid_2b[k] = sel_mid_2b[k].add(s);
            } else if k == full_2b && has_odd {
                sel_mid_1b[k] = sel_mid_1b[k].add(s);
            } else {
                sel_mid_0[k] = sel_mid_0[k].add(s);
            }
        }
        if let Some(a) = pm.expected_alpha {
            alpha_chk_s = alpha_chk_s.add(s);
            alpha_chk_v = alpha_chk_v.add(E3::from_inner_ef(a).scale_ef(s));
        }
    }
    for qm in &pre.qidx_rows {
        let s = eq_row(qm.row);
        if s == EF::ZERO {
            continue;
        }
        sel_rc_all = sel_rc_all.add(s);
        target_w = target_w.add(s.mul(cur[qm.lane]));
        pow2_bits_w = pow2_bits_w.add(s.scale(F(1u64 << 20)));
        qidx_w = qidx_w.add(s.scale(F(qm.q_idx as u64)));
        for k in 0..6 {
            sel_mid_2b[k] = sel_mid_2b[k].add(s);
        }
        for k in 6..12 {
            sel_mid_0[k] = sel_mid_0[k].add(s);
        }
    }

    // Check R0 & R1 fold alphas on cur[1..4]
    acc.push_e3(E3::from_slice(&cur[1..4]).scale_ef(alpha_chk_s).sub(alpha_chk_v));

    // 16 top32 2-bit limbs (cols 32..48) + 12 mid limbs (cols 48..60) + reconstruction + `< P` guard
    let f2 = EF::from_base(F(2));
    let f3 = EF::from_base(F(3));
    let mut top32_val = EF::ZERO;
    for k in 0..16 {
        let d = cur[32 + k];
        let d_range = d.mul(d.sub(EF::ONE)).mul(d.sub(f2)).mul(d.sub(f3));
        acc.push(sel_rc_all.mul(d_range));
        top32_val = top32_val.add(d.scale(F(1u64 << (2 * k))));
    }
    let mut mid_val = EF::ZERO;
    for k in 0..12 {
        let d = cur[48 + k];
        let d_2b = d.mul(d.sub(EF::ONE)).mul(d.sub(f2)).mul(d.sub(f3));
        let d_1b = d.mul(d.sub(EF::ONE));
        acc.push(
            sel_mid_2b[k]
                .mul(d_2b)
                .add(sel_mid_1b[k].mul(d_1b))
                .add(sel_mid_0[k].mul(d)),
        );
        mid_val = mid_val.add(d.scale(F(1u64 << (2 * k))));
    }
    // Reconstruction: sel * target == sel * top32 * 2^32 + pow2_bits_w * mid + qidx_w
    let lo_part_w = pow2_bits_w.mul(mid_val).add(qidx_w);
    acc.push(target_w.sub(sel_rc_all.mul(top32_val.scale(F(1u64 << 32)))).sub(lo_part_w));
    // `< P` wraparound guard: lo_part_w * (1 - ((2^32 - 1) - top32) * inv_hi) == 0
    let guard = EF::ONE.sub(EF::from_base(F(0xFFFF_FFFFu64)).sub(top32_val).mul(cur[60]));
    acc.push(lo_part_w.mul(guard));
}

// ===================================================================== Top-Level Outer AIR Evaluator

/// Evaluate the complete `REC3-RV32IM-v1` outer recursive verifier AIR at `(cur, nxt, r_row, alpha)`.
pub fn eval_outer_air_precomp(
    cur: &[EF; OUTER_N_COLS],
    nxt: &[EF; OUTER_N_NEXT],
    r_row: &[EF; OUTER_LOG_ROWS],
    pre: &OuterAirPrecomp,
    alpha: EF,
) -> EF {
    let eq5_vec = build_eq_table(&r_row[8..13]);
    let eq5: [EF; 32] = eq5_vec.try_into().unwrap();
    let eq7_vec = build_eq_table(&r_row[0..7]);
    let eq7: [EF; 128] = eq7_vec.try_into().unwrap();
    let r7 = r_row[7];
    let om7 = EF::ONE.sub(r7);

    let sel_p = eval_perm_selectors(&eq5, &eq7, r7, om7);

    let mut acc = Acc::new(alpha);
    let out_me = eval_poseidon2_engine(&mut acc, cur, nxt, &sel_p);
    let c_p2 = acc.count;
    eval_trees_region(&mut acc, cur, nxt, &out_me, &eq5, &eq7, r7, om7, pre);
    let c_tr = acc.count;
    eval_elf_region(&mut acc, cur, nxt, &out_me, &eq5, &eq7, r7, om7, pre);
    let c_el = acc.count;
    eval_transcript_region(&mut acc, cur, nxt, &out_me, &eq5, &eq7, r7, om7, pre);
    let c_tx = acc.count;

    // Runtime invariants guaranteeing exact constraint count parity across all short-circuit branches!
    assert_eq!(c_p2, 197, "poseidon2 constraint count mismatch");
    assert_eq!(c_tr - c_p2, 141, "trees constraint count mismatch");
    assert_eq!(c_el - c_tr, 135, "elf constraint count mismatch");
    assert_eq!(c_tx - c_el, 297, "transcript constraint count mismatch");
    assert_eq!(c_tx, OUTER_AIR_N_CONSTRAINTS);

    acc.sum
}

/// Exact total number of batched constraints in `eval_outer_air_precomp`.
pub const OUTER_AIR_N_CONSTRAINTS: usize = 197 + 141 + 135 + 297; // 770

/// Verify EVERY SINGLE ONE of the 8,192 boolean rows of `OuterTrace` directly against `eval_outer_air_precomp`.
pub fn check_outer_trace_all_rows(tr: &OuterTrace, pre: &OuterAirPrecomp) -> Result<(), String> {
    let alpha = EF([F(0x1234_5678_9abc_def1), F(0xfedc_ba98_7654_3211), F(0x0102_0304_0506_0708)]);
    for row in 0..OUTER_N_ROWS {
        let mut cur = [EF::ZERO; OUTER_N_COLS];
        for c in 0..OUTER_N_COLS {
            cur[c] = EF::from_base(tr.get(row, c));
        }
        let nr = shift_row_outer(row);
        let mut nxt = [EF::ZERO; OUTER_N_NEXT];
        for c in 0..OUTER_N_NEXT {
            nxt[c] = EF::from_base(tr.get(nr, c));
        }
        let r_row: [EF; OUTER_LOG_ROWS] = std::array::from_fn(|b| {
            if ((row >> b) & 1) == 1 { EF::ONE } else { EF::ZERO }
        });
        let v = eval_outer_air_precomp(&cur, &nxt, &r_row, pre, alpha);
        if v != EF::ZERO {
            return Err(format!(
                "Outer AIR non-zero at row {} (blk={}, off={}, off7={})",
                row,
                row >> 8,
                row & 255,
                row & 127
            ));
        }
    }
    Ok(())
}

/// Empirically verify via exact 10th finite difference along EVERY variable `r_row[b]` (`b = 0..13`)
/// that `eq_tau(r_row) * eval_outer_air_precomp(cur(r_row), nxt(r_row), r_row)` has individual degree `<= OUTER_DEG_ZC (9)`.
pub fn verify_outer_air_degree_le_9(pre: &OuterAirPrecomp) -> Result<(), String> {
    let alpha = EF([F(0x9876_5432_10fe_dcba), F(0x1122_3344_5566_7788), F(0xabcd_ef01_2345_6789)]);
    let tau: [EF; OUTER_LOG_ROWS] = std::array::from_fn(|b| {
        EF([F(1000 + b as u64 * 13), F(2000 + b as u64 * 29), F(3000 + b as u64 * 47)])
    });
    let base_r: [EF; OUTER_LOG_ROWS] = std::array::from_fn(|b| {
        EF([F(77 + b as u64 * 19), F(133 + b as u64 * 37), F(511 + b as u64 * 61)])
    });
    let c0: [EF; OUTER_N_COLS] = std::array::from_fn(|c| {
        EF([F(101 + c as u64 * 7), F(202 + c as u64 * 11), F(303 + c as u64 * 17)])
    });
    let cd: [EF; OUTER_N_COLS] = std::array::from_fn(|c| {
        EF([F(19 + c as u64 * 3), F(31 + c as u64 * 5), F(43 + c as u64 * 13)])
    });
    let n0: [EF; OUTER_N_NEXT] = std::array::from_fn(|c| {
        EF([F(501 + c as u64 * 9), F(602 + c as u64 * 15), F(703 + c as u64 * 21)])
    });
    let nd: [EF; OUTER_N_NEXT] = std::array::from_fn(|c| {
        EF([F(23 + c as u64 * 4), F(37 + c as u64 * 6), F(53 + c as u64 * 8)])
    });

    // 10th finite difference of degree <= 9 polynomial MUST be identically 0!
    for bit in 0..OUTER_LOG_ROWS {
        let mut ys = [EF::ZERO; OUTER_DEG_ZC + 2]; // 11 points t = 0..=10
        let mut r = base_r;
        let mut cur = c0;
        let mut nxt = n0;
        for t in 0..=OUTER_DEG_ZC + 1 {
            r[bit] = EF::from_base(F(t as u64));
            let eq_v = eval_eq(&tau, &r);
            let air_v = eval_outer_air_precomp(&cur, &nxt, &r, pre, alpha);
            ys[t] = eq_v.mul(air_v);
            for c in 0..OUTER_N_COLS {
                cur[c] = cur[c].add(cd[c]);
            }
            for c in 0..OUTER_N_NEXT {
                nxt[c] = nxt[c].add(nd[c]);
            }
        }
        // Take 10 successive finite differences
        let mut diff = ys;
        for order in 1..=(OUTER_DEG_ZC + 1) {
            for i in (order..=(OUTER_DEG_ZC + 1)).rev() {
                diff[i] = diff[i].sub(diff[i - 1]);
            }
        }
        if diff[OUTER_DEG_ZC + 1] != EF::ZERO {
            return Err(format!(
                "Outer AIR degree > {} along r_row[{}]! 10th finite diff = {:?}",
                OUTER_DEG_ZC, bit, diff[OUTER_DEG_ZC + 1]
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_rv32im::{load_guest_instance, prove_inner_rv32im, verify_inner_rv32im, ProofDefect};

    #[test]
    fn test_outer_air_degree_and_all_8192_rows_fib_and_rollup() {
        let cfg = InnerWhirConfig::DEV_POW8;
        for prog in ["fib", "rollup"] {
            let (_elf, _exec, stmt, trace) = load_guest_instance(prog);
            let inner_proof = prove_inner_rv32im(&trace, &stmt, 146965675547963, cfg, ProofDefect::None);
            let vt = verify_inner_rv32im(&inner_proof, &stmt, cfg).expect("inner verify failed");
            let pre = OuterAirPrecomp::new(&vt.pub_stmt, &vt.inner_chal, cfg);

            if prog == "fib" {
                verify_outer_air_degree_le_9(&pre).expect("outer AIR degree check failed!");
            }

            let outer_tr = build_outer_trace(&inner_proof, &vt, &stmt, cfg);
            check_outer_trace_all_rows(&outer_tr, &pre)
                .unwrap_or_else(|e| panic!("[{}] {}", prog, e));
            eprintln!(
                "[OUTER-AIR {}] ALL 8,192 rows PASS ({} constraints, DEG_ZC <= {})!",
                prog, OUTER_AIR_N_CONSTRAINTS, OUTER_DEG_ZC
            );
        }
    }
}
