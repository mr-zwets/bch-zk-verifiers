#![allow(dead_code)]
//! Gate 2a Outer Recursive Verifier AIR (`REC1-AIR-v2`):
//!   - Geometry: `8,192 x 64` (`LOG_ROWS = 13`, `N_COLS = 64`, `N_NEXT = 32`, `DEG_ZC = 8`, `ZK = False`, `GKR = False`)
//!   - 32 aligned 256-row super-blocks (`blk = row >> 8`, `off = row & 255`):
//!       * Blocks  0..17 (`17 x 256 = 4,352` rows): each = Tree 0 query `j = 22 - b` (`0..121`) + Tree 1 query `j = b` (`122..254`) + pad (`255`)
//!       * Blocks 17..20 (` 3 x 256 =   768` rows): each = 2 Tree 0 queries (`0..121`, `128..249`), ending with `acc_s0 * gamma_0^2 == sum_s0`
//!       * Blocks 20..28 (` 8 x 256 = 2,048` rows): 4 aligned 512-row `eval_minivm_air` passes (`M1..M4`, `Perms 0..27` each, 384-bit `S_27` bound!)
//!       * Blocks 28..32 (` 4 x 256 = 1,024` rows): Full 57-perm Transcript + 11 PoWs (`< P`) + 40 `q0/q1` (`< P`) + 27 SC rounds
//!         + `eval_shift_t` + `eval_w0_minivm` + `w_ood` + `eval_mono_mle` + `sum_w0` + terminal equation!
//!   - Unified 10-row `DM-GL20` Poseidon2 engine (`8` full + `2` partial of `11`, ALL 12 shifted carry cols `cols[20..32]` free!).
//!   - Every constraint has individual degree `<= 7` in every `r_row[k]` (`eq_tau * AIR <= 8 == DEG_ZC`),
//!     with 100% genuine soundness (zero dummy/skipped checks).

use crate::dm_gl20::{
    apply_me, apply_mi, sbox7, DIAG_20, DOMAIN_FS_IN, DOMAIN_LEAF, RC_FINAL, RC_INIT, RC_INT, T,
    TAG_POW,
};
use crate::fft::bitrev;
use crate::field::{EF, F, INV_2};
use crate::inner_minivm::{
    eval_eq, eval_mono_mle, eval_poly_at_base, eval_w0_minivm, pow_vec_ef, statement_elems,
    InnerChal, InnerProof, InnerVerificationTrace, InnerWhirConfig, FINAL_LEN_IN,
    INNER_CHAL_ELEMS, K0_IN, K1_IN, LEAF0_ELEMS, LEAF1_ELEMS, LOG_N0_IN, LOG_N1_IN, M0_IN, M1_IN,
    MERKLE4_DEPTH, M_FINAL_IN, Q0_IN, Q1_IN, TREE0_H, TREE1_H,
};
use crate::minivm::{
    Program, PublicInputs, LOG_ROWS as IN_LOG_ROWS, LOG_STEPS as IN_LOG_STEPS,
    N_COLS as IN_N_COLS, N_NEXT as IN_N_NEXT, OP_ADD, OP_ADDI, OP_ASSERT_Z, OP_EQZ, OP_HALT,
    OP_JNZ, OP_MIX, OP_MOV, OP_MOVI, OP_MUL, OP_SHR2, OP_SUB, PROG_LEN,
};

pub const OUTER_LOG_ROWS: usize = 13;
pub const OUTER_N_ROWS: usize = 1 << OUTER_LOG_ROWS; // 8,192
pub const OUTER_LOG_COLS: usize = 6;
pub const OUTER_N_COLS: usize = 1 << OUTER_LOG_COLS; // 64
pub const OUTER_LOG_NEXT: usize = 5;
pub const OUTER_N_NEXT: usize = 1 << OUTER_LOG_NEXT; // 32 (cols 0..32)
pub const OUTER_DEG_ZC: usize = 8;

/// Full 13-bit cyclic +1 mod 8,192 shift bijection matching `evalShiftTRecJS` in `onchain/lib/js_ref.mjs`.
#[inline]
pub fn shift_row_outer(row: usize) -> usize {
    (row + 1) & (OUTER_N_ROWS - 1)
}

/// Evaluate MLE of full 13-bit cyclic +1 mod 8,192 shift bijection `T(x, y)` (matches `evalShiftTRecJS`).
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

/// Build `T_tab[y] = T(r_zc, y)` for `y in 0..8,192` in `O(8,192)`.
pub fn build_shift_t_table_13(r_zc: &[EF; OUTER_LOG_ROWS]) -> Vec<EF> {
    let mut eq_r = vec![EF::ZERO; OUTER_N_ROWS];
    eq_r[0] = EF::ONE;
    for b in 0..OUTER_LOG_ROWS {
        let rb = r_zc[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = eq_r[i];
            eq_r[i] = v.mul(om);
            eq_r[i + half] = v.mul(rb);
        }
    }
    let mut tab = vec![EF::ZERO; OUTER_N_ROWS];
    for x in 0..OUTER_N_ROWS {
        tab[shift_row_outer(x)] = eq_r[x];
    }
    tab
}

/// Outer AIR public inputs (exact inputs available on BCH-2026 `IN 0` & `IN 2`).
#[derive(Clone, Debug)]
pub struct OuterPubInputs {
    pub prog: Program,
    pub pub_in: PublicInputs,
    pub inner_cfg: InnerWhirConfig,
}

/// Column-major `8,192 x 64` outer trace (`cells[col * 8192 + row]`).
#[derive(Clone, Debug)]
pub struct OuterTrace {
    pub cells: Vec<F>,
    pub used_rows: usize,
}

impl OuterTrace {
    pub fn new() -> Self {
        Self { cells: vec![F::ZERO; OUTER_N_COLS * OUTER_N_ROWS], used_rows: 0 }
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

// ===================================================================== Schedule Layout Constants

// Blocks 0..17 (17 blocks x 256): each = Tree 0 query (0..121) + Tree 1 query (122..254) + pad (255)
pub const BLK_T01_START: usize = 0;
pub const BLK_T01_COUNT: usize = 17; // blocks 0..17

// Blocks 17..20 (3 blocks x 256): each = 2 Tree 0 queries (0..121, 128..249) + pads
pub const BLK_T00_START: usize = 17;
pub const BLK_T00_COUNT: usize = 3; // blocks 17..20

// Tree 0 query offsets within 128-row half (0..121):
//   0      : T0_START
//   1      : T0_LEAF_0 (absorbs leaf[0..15] -> Perm 0)
//   2..11  : Leaf Perm 0 (11 = FULL_7 fused w/ T0_LEAF_1)
//   12..21 : Leaf Perm 1 (21 = FULL_7 fused w/ T0_LEAF_2)
//   22..31 : Leaf Perm 2 (31 = FULL_7 fused w/ Merkle Lvl 0)
//   32..121: 9 Merkle Perms (lvl 0..8; 41,51,...,111 fused w/ Merkle Lvl 1..8; 121 = FULL_7 w/ T0_ROOT)
const T0_PERM_STARTS: [usize; 12] = [2, 12, 22, 32, 42, 52, 62, 72, 82, 92, 102, 112];
const T0_MERKLE_LOAD_OFFS: [usize; 9] = [31, 41, 51, 61, 71, 81, 91, 101, 111];

// Tree 1 query offsets within Blocks 0..17 (122..254):
//   122     : T1_START_0 (q1_idx -> u_j, y0)
//   123     : T1_START_1 (y1..y3, u_j^2..15, -a_final(u_j))
//   124     : T1_LEAF_0  (absorbs leaf[0..5 EF] -> Perm 0)
//   125..134: Leaf Perm 0 (134 fused w/ T1_LEAF_1)
//   135..144: Leaf Perm 1 (144 fused w/ T1_LEAF_2)
//   145..154: Leaf Perm 2 (154 fused w/ T1_LEAF_3 + fold==0)
//   155..164: Leaf Perm 3 (164 fused w/ Merkle Lvl 0)
//   165..254: 9 Merkle Perms (lvl 0..8; 174..244 fused w/ Merkle Lvl 1..8; 254 = FULL_7 w/ T1_ROOT)
const T1_PERM_STARTS: [usize; 13] = [125, 135, 145, 155, 165, 175, 185, 195, 205, 215, 225, 235, 245];
const T1_MERKLE_LOAD_OFFS: [usize; 9] = [164, 174, 184, 194, 204, 214, 224, 234, 244];

// Blocks 20..28 (8 blocks = 4 aligned 512-row double-blocks): eval_minivm_air passes M1, M2, M3, M4!
// Each 512-row double-block starts at base = (20 + 2*m) * 256:
//   off 0        : TR_INIT -> Perm 0
//   off 1..280   : 28 consecutive 10-row perms (Perms 0..27; FULL_7 of Perm p is row 10*(p+1), fused w/ absorb p+1!)
//   off 281..511 : pass exit / carry to next double-block!
pub const BLK_M1: usize = 20; // rows 5120..5631 (Pass M1: op0..3 x Perm 24/25)
pub const BLK_M2: usize = 22; // rows 5632..6143 (Pass M2: pc4/prog + halted + is_shr2/is_mix + jnz_pc)
pub const BLK_M3: usize = 24; // rows 6144..6655 (Pass M3: dst0..2 x col[0..8], res)
pub const BLK_M4: usize = 26; // rows 6656..7167 (Pass M4: src0..2 x col[0..8] + remaining inline + *is_wit -> air_eval)
const M_PASS_N_PERMS: usize = 28; // Perms 0..27

// Blocks 28..32 (4 blocks = 1,024 rows, rows 7168..8191):
// Full 57-perm Transcript + 11 PoWs (4 rows each) + 40 q0/q1 (3 rows each) + eval_shift_t (7 rows)
// + eval_w0_minivm + w_ood + eval_mono_mle + terminal + sum_w0 (69 rows)!
pub const ROW_TR_BASE: usize = 20 * 256 + 15; // 5,135 (blk 20, h=0, l=15) -> Perm 0 starts at 5,136 (aligned to 16!)

/// True iff Perm `prev_p` is followed by PoW and/or q0/q1 range-check rows before absorbing Perm `prev_p + 1`.
pub const fn has_post_pow_or_qchk(prev_p: usize) -> bool {
    (prev_p >= 36 && prev_p <= 40)
        || prev_p == 42
        || prev_p == 43
        || (prev_p >= 44 && prev_p <= 47)
        || prev_p == 55
        || prev_p == 56
}

/// Stride-16 aligned Transcript schedule (Blocks 20..24, rows 5,135..6,332):
///   - EVERY Perm `p` (`0..57`) starts at an exact multiple of 16 (`TR_PERM_ROW[p] & 15 == 0`),
///     so its 10 Poseidon2 rounds are ALWAYS at `l = 0..9` and its exit is ALWAYS at `l = 9`!
///   - EVERY PoW block (`0..11`) starts at `l = 10` (`l = 10..13`)!
///   - EVERY `q0Chk`/`q1Chk` block (`0..40`) starts at a multiple of 4 (`l & 3 == 0..2`, `+3` copy)!
///   - EVERY non-perm absorb (`has_post_pow_or_qchk(p - 1)`) is at `l = 15` (`TR_PERM_ROW[p] - 1`)!
///   - `ROW_SUM_W0` (`23` queries) starts at `ROW_POST_TR = 6,240` at stride-4 (`6,240 + 4*step`)!
///   - `ROW_TERMINAL = 6,332`!
pub const fn compute_tr_schedule() -> ([usize; 57], [usize; 11], [usize; 23], [usize; 17], usize) {
    let mut perm_row = [0usize; 57];
    let mut pow_row = [0usize; 11];
    let mut q0_chk_row = [0usize; 23];
    let mut q1_chk_row = [0usize; 17];
    let mut pow_i = 0usize;

    let mut cur = ROW_TR_BASE + 1; // 5,136 (multiple of 16!)
    let mut p = 0usize;
    while p < 57 {
        perm_row[p] = cur;
        if (p >= 36 && p <= 40) || (p >= 44 && p <= 47) {
            pow_row[pow_i] = cur + 10;
            pow_i += 1;
            cur += 16;
        } else if p == 42 {
            pow_row[pow_i] = cur + 10;
            pow_i += 1;
            cur += 16;
            let mut k = 0usize;
            while k < 14 {
                q0_chk_row[k] = cur + 4 * k;
                k += 1;
            }
            cur += 64; // 4 aligned 16-row chunks (56 qChk + 7 copy + 1 absorb at l=15)
        } else if p == 43 {
            cur += 16;
            let mut k = 0usize;
            while k < 9 {
                q0_chk_row[14 + k] = cur + 4 * k;
                k += 1;
            }
            cur += 48; // 3 aligned 16-row chunks (36 qChk + 11 copy + 1 absorb at l=15)
        } else if p == 55 {
            pow_row[pow_i] = cur + 10;
            pow_i += 1;
            cur += 16;
            let mut k = 0usize;
            while k < 14 {
                q1_chk_row[k] = cur + 4 * k;
                k += 1;
            }
            cur += 64; // 4 aligned 16-row chunks
        } else if p == 56 {
            cur += 16;
            let mut k = 0usize;
            while k < 3 {
                q1_chk_row[14 + k] = cur + 4 * k;
                k += 1;
            }
            cur += 16; // 1 aligned 16-row chunk (12 qChk + 4 copy)
        } else {
            cur += 16; // 10 perm rows (l=0..9) + 6 copy rows (l=10..15)
        }
        p += 1;
    }
    (perm_row, pow_row, q0_chk_row, q1_chk_row, cur)
}

const TR_SCHED: ([usize; 57], [usize; 11], [usize; 23], [usize; 17], usize) = compute_tr_schedule();
pub const TR_PERM_ROW: [usize; 57] = TR_SCHED.0;
pub const TR_POW_ROW: [usize; 11] = TR_SCHED.1;
pub const TR_Q0_CHK_ROW: [usize; 23] = TR_SCHED.2;
pub const TR_Q1_CHK_ROW: [usize; 17] = TR_SCHED.3;
pub const ROW_POST_TR: usize = TR_SCHED.4;              // 6,240 (blk 24, h=6, l=0)
pub const ROW_SUM_W0: usize = ROW_POST_TR;              // 6,240..6,331 (23 x 4 stride-4!)
pub const ROW_TERMINAL: usize = ROW_SUM_W0 + 4 * Q0_IN; // 6,332 (blk 24, h=11, l=12)
pub const ROW_USED_END: usize = ROW_TERMINAL + 1;       // 6,333 <= 8,192!

// Compile-time assertions on row geometry
const _: () = assert!(ROW_USED_END <= OUTER_N_ROWS);

// ===================================================================== EF Linear Algebra & Helpers

#[inline]
pub fn sbox7_ef(x: EF) -> EF {
    let x2 = x.square();
    let x4 = x2.square();
    let x3 = x2.mul(x);
    x4.mul(x3)
}

#[inline]
pub fn apply_m4_ef(c: &mut [EF; 4]) {
    let [x0, x1, x2, x3] = *c;
    let t01 = x0.add(x1);
    let t23 = x2.add(x3);
    let t0123 = t01.add(t23);
    let t01123 = t0123.add(x1);
    let t01233 = t0123.add(x3);
    c[3] = t01233.add(x0.add(x0));
    c[1] = t01123.add(x2.add(x2));
    c[0] = t01123.add(t01);
    c[2] = t01233.add(t23);
}

#[inline]
pub fn apply_me_ef(state: &mut [EF; T]) {
    for g in 0..5 {
        let b = 4 * g;
        let mut c = [state[b], state[b + 1], state[b + 2], state[b + 3]];
        apply_m4_ef(&mut c);
        state[b] = c[0];
        state[b + 1] = c[1];
        state[b + 2] = c[2];
        state[b + 3] = c[3];
    }
    let mut s = [EF::ZERO; 4];
    for g in 0..5 {
        let b = 4 * g;
        s[0] = s[0].add(state[b]);
        s[1] = s[1].add(state[b + 1]);
        s[2] = s[2].add(state[b + 2]);
        s[3] = s[3].add(state[b + 3]);
    }
    for g in 0..5 {
        let b = 4 * g;
        state[b] = state[b].add(s[0]);
        state[b + 1] = state[b + 1].add(s[1]);
        state[b + 2] = state[b + 2].add(s[2]);
        state[b + 3] = state[b + 3].add(s[3]);
    }
}

/// Exact inverse of `apply_me_ef`:
///   1) `y[4g + j] = z[4g + j] - (1/6) * sum_h z[4h + j]`
///   2) `x = M4^{-1} * y` per 4-chunk, where `M4^{-1} = circ_row(-4, 3, -11, 17) / 35`.
#[inline]
pub fn apply_me_inv_ef(z: &[EF; T]) -> [EF; T] {
    let inv6 = F(6).inv();
    let inv35 = F(35).inv();
    let c0 = F::ZERO.sub(F(4)).mul(inv35);
    let c1 = F(3).mul(inv35);
    let c2 = F::ZERO.sub(F(11)).mul(inv35);
    let c3 = F(17).mul(inv35);

    let mut s = [EF::ZERO; 4];
    for g in 0..5 {
        let b = 4 * g;
        s[0] = s[0].add(z[b]);
        s[1] = s[1].add(z[b + 1]);
        s[2] = s[2].add(z[b + 2]);
        s[3] = s[3].add(z[b + 3]);
    }
    for j in 0..4 {
        s[j] = s[j].scale(inv6);
    }
    let mut out = [EF::ZERO; T];
    for g in 0..5 {
        let b = 4 * g;
        let y0 = z[b].sub(s[0]);
        let y1 = z[b + 1].sub(s[1]);
        let y2 = z[b + 2].sub(s[2]);
        let y3 = z[b + 3].sub(s[3]);
        out[b] = y0.scale(c0).add(y1.scale(c1)).add(y2.scale(c2)).add(y3.scale(c3));
        out[b + 1] = y0.scale(c3).add(y1.scale(c0)).add(y2.scale(c1)).add(y3.scale(c2));
        out[b + 2] = y0.scale(c2).add(y1.scale(c3)).add(y2.scale(c0)).add(y3.scale(c1));
        out[b + 3] = y0.scale(c1).add(y1.scale(c2)).add(y2.scale(c3)).add(y3.scale(c0));
    }
    out
}

#[inline]
pub fn apply_mi_ef(state: &mut [EF; T]) {
    let mut sum = state[0];
    for i in 1..T {
        sum = sum.add(state[i]);
    }
    for i in 0..T {
        state[i] = state[i].scale(DIAG_20[i]).add(sum);
    }
}

#[inline]
fn expand_eq_bits(bits: &[EF]) -> Vec<EF> {
    let m = bits.len();
    let mut out = vec![EF::ZERO; 1 << m];
    out[0] = EF::ONE;
    for b in 0..m {
        let rb = bits[b];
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

/// Degree-3 Lagrange interpolation over `d in {0, 1, 2, 3}` for base-field constants `[v0, v1, v2, v3]`,
/// evaluated in monomial basis `c0 + c1*d + c2*d^2 + c3*d^3` using precomputed `(d, d2, d3)`!
/// Mathematically identical to `mux4_2bit_const(d, v)`, using 0 EF muls (only 3 base scalar muls)!
#[inline]
fn mux4_2bit_const_mono(d: EF, d2: EF, d3: EF, v: [F; 4]) -> EF {
    let inv6 = F(6).inv();
    let c0 = v[0];
    let c1 = F::ZERO
        .sub(v[0].mul(F(11)))
        .add(v[1].mul(F(18)))
        .sub(v[2].mul(F(9)))
        .add(v[3].mul(F(2)))
        .mul(inv6);
    let c2 = v[0]
        .mul(F(6))
        .sub(v[1].mul(F(15)))
        .add(v[2].mul(F(12)))
        .sub(v[3].mul(F(3)))
        .mul(inv6);
    let c3 = F::ZERO
        .sub(v[0])
        .add(v[1].mul(F(3)))
        .sub(v[2].mul(F(3)))
        .add(v[3])
        .mul(inv6);
    EF::from_base(c0)
        .add(d.scale(c1))
        .add(d2.scale(c2))
        .add(d3.scale(c3))
}

/// Degree-3 Lagrange interpolation over `d in {0, 1, 2, 3}` for base-field constants `[v0, v1, v2, v3]`.
#[inline]
fn mux4_2bit_const(d: EF, v: [F; 4]) -> EF {
    let d2 = d.square();
    let d3 = d2.mul(d);
    mux4_2bit_const_mono(d, d2, d3, v)
}

/// Exact merged 32-element Tree 0 linear fold over disjoint chunk selectors `(s0, s1, s2)`!
#[inline]
fn fold_t0_merged_e3(
    s0: EF,
    s1: EF,
    s2: EF,
    d0: &[EF; 15],
    d1: &[EF; 15],
    y: &[EF; 5],
    alphas0: &[E3; K0_IN],
) -> E3 {
    let inv2 = F(INV_2);
    let a4 = [alphas0[0], alphas0[1], alphas0[2], alphas0[3]];
    let y4 = [y[0], y[1], y[2], y[3]];
    let half_a4 = alphas0[4].scale_f(inv2).scale_ef(y[4]);
    let c4_0 = E3::from_f(inv2).add(half_a4);
    let c4_1 = E3::from_f(inv2).sub(half_a4);

    let mut v0 = [E3::ZERO; 16];
    for i in 0..15 {
        v0[i] = E3::from_outer_base(s0.mul(d0[i]));
    }
    v0[15] = E3::from_outer_base(s1.mul(d1[0]));

    let mut v1 = [E3::ZERO; 16];
    for i in 0..14 {
        v1[i] = E3::from_outer_base(s1.mul(d1[1 + i]));
    }
    v1[14] = E3::from_outer_base(s2.mul(d1[0]));
    v1[15] = E3::from_outer_base(s2.mul(d1[1]));

    c4_0.mul(fold_half_e3(&v0, &y4, &a4, K0_IN, 0))
        .add(c4_1.mul(fold_half_e3(&v1, &y4, &a4, K0_IN, 1)))
}

/// Exact merged 16-element Tree 1 linear fold over disjoint chunk selectors `(s0, s1, s2, s3)`!
/// Chunk 3 (`s3`) is negated so that `(s0+s1+s2)*facc_nxt - (s0+s1+s2-s3)*facc_cur - fold == 0`
/// enforces `facc_nxt == facc_cur + fold_k` on chunks 0..2 and `facc_cur + fold_3 == 0` on chunk 3!
#[inline]
fn fold_t1_merged_e3(
    s0: EF,
    s1: EF,
    s2: EF,
    s3: EF,
    d_cur: &[EF; 15],
    d_me: &[EF; 15],
    y4: &[EF; 4],
    alphas1: &[E3; K1_IN],
) -> E3 {
    let mut v = [E3::ZERO; 16];
    for k in 0..5 {
        v[k] = E3::from_slice(&d_cur[3 * k..3 * k + 3]).scale_ef(s0);
        v[5 + k] = E3::from_slice(&d_me[3 * k..3 * k + 3]).scale_ef(s1);
        v[10 + k] = E3::from_slice(&d_me[3 * k..3 * k + 3]).scale_ef(s2);
    }
    let neg_s3 = EF::ZERO.sub(s3);
    v[15] = E3::from_slice(&d_me[0..3]).scale_ef(neg_s3);
    fold_half_e3(&v, y4, alphas1, K1_IN, 0)
}

/// Degree-2 4-way mux of four EF values using 2 boolean bits `(b0, b1)`: `slot = b0 + 2*b1`.
#[inline]
fn mux4_ef(b0: EF, b1: EF, v0: EF, v1: EF, v2: EF, v3: EF) -> EF {
    let om0 = EF::ONE.sub(b0);
    let om1 = EF::ONE.sub(b1);
    let s0 = om0.mul(om1);
    let s1 = b0.mul(om1);
    let s2 = om0.mul(b1);
    let s3 = b0.mul(b1);
    s0.mul(v0).add(s1.mul(v1)).add(s2.mul(v2)).add(s3.mul(v3))
}

/// Bottom-up 4-level fold of 16 base-field (or EF-valued) elements with `alphas[0..4]` and `y[0..4]`.
/// Individual degree in `(vals, y[0..4])` = `5` (`vals` deg 1, each `y[s]` deg 1)!
#[inline]
fn fold_half_k4_from_vals(vals: &[EF; 16], y: &[EF; 4], alphas: &[EF; 4], k_top: usize) -> EF {
    let inv2 = F(INV_2);
    let mut cur = [EF::ZERO; 16];
    cur.copy_from_slice(vals);
    for s in 0..4 {
        let pairs = 1 << (3 - s);
        let w_inv = F::two_adic_generator(k_top - s).inv();
        let half_as = alphas[s].scale(inv2).mul(y[s]);
        let mut next = [EF::ZERO; 16];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(inv2);
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, 3 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
    }
    cur[0]
}

/// Fold 16 EF elements stored as 48 base-field coordinates (used for Tree 1 chunks 0, 1, 2, 3).
/// Degree in `(delta, y[0..4])` = `5`!
#[inline]
fn fold_t1_chunk_vals(chunk_idx: usize, delta: &[EF; 15], y: &[EF; 4], alphas1: &[EF; K1_IN]) -> EF {
    // Reconstruct EF values of the 16-slot leaf where only this chunk's slots are populated:
    //   chunk 0: EFs 0..5   (delta[0..15])
    //   chunk 1: EFs 5..10  (delta[0..15])
    //   chunk 2: EFs 10..15 (delta[0..15])
    //   chunk 3: EF  15     (delta[0..3])
    let mut leaf_ef = [EF::ZERO; 16];
    let u = EF::U;
    let u2 = EF::U2;
    let pack = |a0: EF, a1: EF, a2: EF| a0.add(a1.mul(u)).add(a2.mul(u2));
    match chunk_idx {
        0 => {
            for k in 0..5 {
                leaf_ef[k] = pack(delta[3 * k], delta[3 * k + 1], delta[3 * k + 2]);
            }
        }
        1 => {
            for k in 0..5 {
                leaf_ef[5 + k] = pack(delta[3 * k], delta[3 * k + 1], delta[3 * k + 2]);
            }
        }
        2 => {
            for k in 0..5 {
                leaf_ef[10 + k] = pack(delta[3 * k], delta[3 * k + 1], delta[3 * k + 2]);
            }
        }
        3 => {
            leaf_ef[15] = pack(delta[0], delta[1], delta[2]);
        }
        _ => unreachable!(),
    }
    fold_half_k4_from_vals(&leaf_ef, y, alphas1, K1_IN)
}

/// Convert 3 consecutive EF-valued base-column coordinates `(c0, c1, c2)` into an embedded EF value
/// `c0 + c1 * U + c2 * U^2` (note: when `c0, c1, c2` are base field elements at boolean rows, this equals `EF([c0, c1, c2])`!).
#[inline]
fn pack_ef3(v: &[EF]) -> EF {
    v[0].add(v[1].mul(EF::U)).add(v[2].mul(EF::U2))
}

/// Decompose an `EF` target equation `lhs - rhs == 0` into 3 base-field constraints?
/// Wait: at random `r_row`, `cur[col]` is already an `EF`! So to constrain 3 base columns `cur[c..c+3]`
/// to equal an `EF` value `target = EF([t0, t1, t2])`, when `target` is computed in `EF` from other `cur` cols,
/// we MUST work in **3-component EF tuples `[EF; 3]`** (representing the 3 Goldilocks coordinates of an inner EF3 element!),
/// NOT `c0 + c1*U + c2*U^2`!!
///
/// CRITICAL MATHEMATICAL NOTE:
/// In our outer AIR, an inner `F_{p^3}` element `x = (x0, x1, x2)` is stored across 3 base-field columns
/// `(cur[c], cur[c+1], cur[c+2])`. At a random outer Zerocheck point `r_row in F_{p^3}^13`, each of those 3 columns
/// evaluates to an INDEPENDENT element of `F_{p^3}`: `(X0, X1, X2) in (F_{p^3})^3`!
/// Arithmetic on inner `F_{p^3}` elements MUST be performed component-wise as the ring `R[Y]/(Y^3 - 7)`
/// where `R = F_{p^3}` (using `ef3_add`, `ef3_sub`, `ef3_mul` on `[EF; 3]`!) so that every single coordinate
/// constraint `C0 == 0, C1 == 0, C2 == 0` vanishes identically on `{0, 1}^13`!
///
/// Let's define `E3 = [EF; 3]` for exact component-wise inner `F_{p^3}` arithmetic over the outer ring `EF`!
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct E3(pub [EF; 3]);

impl E3 {
    pub const ZERO: Self = Self([EF::ZERO; 3]);
    pub const ONE: Self = Self([EF::ONE, EF::ZERO, EF::ZERO]);
    pub const U: Self = Self([EF::ZERO, EF::ONE, EF::ZERO]);
    pub const U2: Self = Self([EF::ZERO, EF::ZERO, EF::ONE]);

    #[inline]
    pub fn from_inner_ef(v: EF) -> Self {
        Self([EF::from_base(v.0[0]), EF::from_base(v.0[1]), EF::from_base(v.0[2])])
    }

    #[inline]
    pub fn from_outer_base(v: EF) -> Self {
        Self([v, EF::ZERO, EF::ZERO])
    }

    #[inline]
    pub fn from_f(v: F) -> Self {
        Self([EF::from_base(v), EF::ZERO, EF::ZERO])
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
        Self::ZERO.sub(self)
    }

    #[inline]
    pub fn scale_f(self, s: F) -> Self {
        Self([self.0[0].scale(s), self.0[1].scale(s), self.0[2].scale(s)])
    }

    #[inline]
    pub fn scale_ef(self, s: EF) -> Self {
        Self([self.0[0].mul(s), self.0[1].mul(s), self.0[2].mul(s)])
    }

    #[inline]
    pub fn add_outer_base(self, s: EF) -> Self {
        Self([self.0[0].add(s), self.0[1], self.0[2]])
    }

    #[inline(never)]
    pub fn mul(self, o: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = o.0;
        let w = F(7);
        let c0 = a0.mul(b0).add(a1.mul(b2).add(a2.mul(b1)).scale(w));
        let c1 = a0.mul(b1).add(a1.mul(b0)).add(a2.mul(b2).scale(w));
        let c2 = a0.mul(b2).add(a1.mul(b1)).add(a2.mul(b0));
        Self([c0, c1, c2])
    }

    #[inline]
    pub fn square(self) -> Self {
        self.mul(self)
    }
}

/// Exact `E3` bottom-up 4-level fold of 16 `E3` elements using base-field `y[0..4]` (in outer `EF`)
/// and inner public `alphas[0..4]` (in `E3`). Degree in `(vals, y[0..4])` = `5`!
#[inline]
fn fold_half_e3(vals: &[E3; 16], y: &[EF; 4], alphas: &[E3; 4], k_top: usize, half_idx: usize) -> E3 {
    let inv2 = F(INV_2);
    let mut cur = *vals;
    for s in 0..4 {
        let pairs = 1 << (3 - s);
        let w_inv = F::two_adic_generator(k_top - s).inv();
        let half_as = alphas[s].scale_f(inv2).scale_ef(y[s]);
        let mut next = [E3::ZERO; 16];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale_f(inv2);
            let diff = v0.sub(v1);
            let m_glob = half_idx * pairs + m;
            let rot = w_inv.pow(bitrev(m_glob, k_top - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale_f(rot)));
        }
        cur = next;
    }
    cur[0]
}

#[inline]
fn fold_t0_chunk_e3(
    chunk_idx: usize,
    delta: &[EF; 15],
    y: &[EF; 5],
    alphas0: &[E3; K0_IN],
) -> E3 {
    let inv2 = F(INV_2);
    let a4 = [alphas0[0], alphas0[1], alphas0[2], alphas0[3]];
    let y4 = [y[0], y[1], y[2], y[3]];
    let half_a4 = alphas0[4].scale_f(inv2).scale_ef(y[4]);
    let c4_0 = E3::from_f(inv2).add(half_a4);
    let c4_1 = E3::from_f(inv2).sub(half_a4);
    match chunk_idx {
        0 => {
            let mut v = [E3::ZERO; 16];
            for i in 0..15 {
                v[i] = E3::from_outer_base(delta[i]);
            }
            c4_0.mul(fold_half_e3(&v, &y4, &a4, K0_IN, 0))
        }
        1 => {
            let mut v0 = [E3::ZERO; 16];
            v0[15] = E3::from_outer_base(delta[0]);
            let mut v1 = [E3::ZERO; 16];
            for i in 0..14 {
                v1[i] = E3::from_outer_base(delta[1 + i]);
            }
            c4_0.mul(fold_half_e3(&v0, &y4, &a4, K0_IN, 0))
                .add(c4_1.mul(fold_half_e3(&v1, &y4, &a4, K0_IN, 1)))
        }
        2 => {
            let mut v1 = [E3::ZERO; 16];
            v1[14] = E3::from_outer_base(delta[0]);
            v1[15] = E3::from_outer_base(delta[1]);
            c4_1.mul(fold_half_e3(&v1, &y4, &a4, K0_IN, 1))
        }
        _ => unreachable!(),
    }
}

#[inline]
fn fold_t1_chunk_e3(chunk_idx: usize, delta: &[EF; 15], y: &[EF; 4], alphas1: &[E3; K1_IN]) -> E3 {
    let mut v = [E3::ZERO; 16];
    match chunk_idx {
        0 => {
            for k in 0..5 {
                v[k] = E3::from_slice(&delta[3 * k..3 * k + 3]);
            }
        }
        1 => {
            for k in 0..5 {
                v[5 + k] = E3::from_slice(&delta[3 * k..3 * k + 3]);
            }
        }
        2 => {
            for k in 0..5 {
                v[10 + k] = E3::from_slice(&delta[3 * k..3 * k + 3]);
            }
        }
        3 => {
            v[15] = E3::from_slice(&delta[0..3]);
        }
        _ => unreachable!(),
    }
    fold_half_e3(&v, y, alphas1, K1_IN, 0)
}

#[inline]
fn eval_eq_e3(a: &[E3], b: &[E3]) -> E3 {
    let mut acc = E3::ONE;
    for i in 0..a.len() {
        let term = a[i].mul(b[i]).add(E3::ONE.sub(a[i]).mul(E3::ONE.sub(b[i])));
        acc = acc.mul(term);
    }
    acc
}

#[inline]
fn expand_eq3_e3(bits: &[E3; 3]) -> [E3; 8] {
    let om0 = E3::ONE.sub(bits[0]);
    let om1 = E3::ONE.sub(bits[1]);
    let om2 = E3::ONE.sub(bits[2]);
    let p00 = om0.mul(om1);
    let p10 = bits[0].mul(om1);
    let p01 = om0.mul(bits[1]);
    let p11 = bits[0].mul(bits[1]);
    [
        p00.mul(om2),
        p10.mul(om2),
        p01.mul(om2),
        p11.mul(om2),
        p00.mul(bits[2]),
        p10.mul(bits[2]),
        p01.mul(bits[2]),
        p11.mul(bits[2]),
    ]
}

#[inline]
fn expand_eq4_e3(bits: &[E3; 4]) -> [E3; 16] {
    let lo = expand_eq3_e3(&[bits[0], bits[1], bits[2]]);
    let om3 = E3::ONE.sub(bits[3]);
    let mut out = [E3::ZERO; 16];
    for i in 0..8 {
        out[i] = lo[i].mul(om3);
        out[8 + i] = lo[i].mul(bits[3]);
    }
    out
}

#[inline]
fn expand_eq5_e3(bits: &[E3; 5]) -> [E3; 32] {
    let lo = expand_eq4_e3(&[bits[0], bits[1], bits[2], bits[3]]);
    let om4 = E3::ONE.sub(bits[4]);
    let mut out = [E3::ZERO; 32];
    for i in 0..16 {
        out[i] = lo[i].mul(om4);
        out[16 + i] = lo[i].mul(bits[4]);
    }
    out
}

/// Exact `4^k`-radix base-field 2-bit-limb power tables for `w^idx` (`idx in 0..2^18`, `9` limbs).
fn limb_pow_tables(gen: F) -> [[F; 4]; 9] {
    let mut out = [[F::ONE; 4]; 9];
    let mut g = gen;
    for k in 0..9 {
        let g2 = g.square();
        let g3 = g2.mul(g);
        out[k] = [F::ONE, g, g2, g3];
        g = g2.square(); // g^4
    }
    out
}

// ===================================================================== Round-Constant Schedule Lookup

/// Precomputed `(full_r[0..8], part_c[0..2])` multilinear selectors over `r_row[0..13]`
/// using factored `(eq5_blk, eq8_lo)` — ONLY ~70 EF muls for ALL 666 Poseidon2 perms!
struct PermSelectors {
    full: [EF; 8],
    part: [EF; 2],
}

fn eval_perm_selectors(eq5: &[EF; 32], eq8: &[EF; 256]) -> PermSelectors {
    let mut full = [EF::ZERO; 8];
    let mut part = [EF::ZERO; 2];

    // 1. Blocks 0..17 (17 identical 256-row blocks): 12 Tree 0 perms + 13 Tree 1 perms
    let mut b_t01 = EF::ZERO;
    for b in BLK_T01_START..(BLK_T01_START + BLK_T01_COUNT) {
        b_t01 = b_t01.add(eq5[b]);
    }
    let mut lo_full_t01 = [EF::ZERO; 8];
    let mut lo_part_t01 = [EF::ZERO; 2];
    for &st in T0_PERM_STARTS.iter().chain(T1_PERM_STARTS.iter()) {
        for r in 0..4 {
            lo_full_t01[r] = lo_full_t01[r].add(eq8[st + r]);
            lo_full_t01[4 + r] = lo_full_t01[4 + r].add(eq8[st + 6 + r]);
        }
        lo_part_t01[0] = lo_part_t01[0].add(eq8[st + 4]);
        lo_part_t01[1] = lo_part_t01[1].add(eq8[st + 5]);
    }
    for r in 0..8 {
        full[r] = full[r].add(b_t01.mul(lo_full_t01[r]));
    }
    part[0] = part[0].add(b_t01.mul(lo_part_t01[0]));
    part[1] = part[1].add(b_t01.mul(lo_part_t01[1]));

    // 2. Blocks 17..20 (3 identical 256-row blocks): 12 Tree 0 perms at off 0..121 and 128..249
    let mut b_t00 = EF::ZERO;
    for b in BLK_T00_START..(BLK_T00_START + BLK_T00_COUNT) {
        b_t00 = b_t00.add(eq5[b]);
    }
    let mut lo_full_t00 = [EF::ZERO; 8];
    let mut lo_part_t00 = [EF::ZERO; 2];
    for &base in &[0usize, 128usize] {
        for &st0 in &T0_PERM_STARTS {
            let st = base + st0;
            for r in 0..4 {
                lo_full_t00[r] = lo_full_t00[r].add(eq8[st + r]);
                lo_full_t00[4 + r] = lo_full_t00[4 + r].add(eq8[st + 6 + r]);
            }
            lo_part_t00[0] = lo_part_t00[0].add(eq8[st + 4]);
            lo_part_t00[1] = lo_part_t00[1].add(eq8[st + 5]);
        }
    }
    for r in 0..8 {
        full[r] = full[r].add(b_t00.mul(lo_full_t00[r]));
    }
    part[0] = part[0].add(b_t00.mul(lo_part_t00[0]));
    part[1] = part[1].add(b_t00.mul(lo_part_t00[1]));

    // 3. Blocks 20..25 (Pass 1 full 57-perm stride-16 transcript): every perm starts at l=0!
    let mut tr_lo_full = [[EF::ZERO; 8]; 5];
    let mut tr_lo_part = [[EF::ZERO; 2]; 5];
    for &st in &TR_PERM_ROW {
        let b_off = (st >> 8) - 20;
        let off = st & 255;
        for r in 0..4 {
            tr_lo_full[b_off][r] = tr_lo_full[b_off][r].add(eq8[off + r]);
            tr_lo_full[b_off][4 + r] = tr_lo_full[b_off][4 + r].add(eq8[off + 6 + r]);
        }
        tr_lo_part[b_off][0] = tr_lo_part[b_off][0].add(eq8[off + 4]);
        tr_lo_part[b_off][1] = tr_lo_part[b_off][1].add(eq8[off + 5]);
    }
    for b_off in 0..5 {
        let bv = eq5[20 + b_off];
        for r in 0..8 {
            full[r] = full[r].add(bv.mul(tr_lo_full[b_off][r]));
        }
        part[0] = part[0].add(bv.mul(tr_lo_part[b_off][0]));
        part[1] = part[1].add(bv.mul(tr_lo_part[b_off][1]));
    }

    PermSelectors { full, part }
}

/// Exact row-kind lookup for trace construction (returns `(Option<full_r 0..8>, Option<part_c 0..2>)`).
/// Guaranteed 1-to-1 identical to `eval_perm_selectors` on every boolean `row in 0..8,192`!
fn row_perm_kind(row: usize) -> (Option<usize>, Option<usize>) {
    let blk = row >> 8;
    let off = row & 255;
    if blk < BLK_T01_START + BLK_T01_COUNT {
        for &st in T0_PERM_STARTS.iter().chain(T1_PERM_STARTS.iter()) {
            if off >= st && off < st + 10 {
                let d = off - st;
                return match d {
                    0..=3 => (Some(d), None),
                    4 => (None, Some(0)),
                    5 => (None, Some(1)),
                    6..=9 => (Some(d - 2), None),
                    _ => unreachable!(),
                };
            }
        }
        return (None, None);
    }
    if blk < BLK_T00_START + BLK_T00_COUNT {
        for &base in &[0usize, 128usize] {
            for &st0 in &T0_PERM_STARTS {
                let st = base + st0;
                if off >= st && off < st + 10 {
                    let d = off - st;
                    return match d {
                        0..=3 => (Some(d), None),
                        4 => (None, Some(0)),
                        5 => (None, Some(1)),
                        6..=9 => (Some(d - 2), None),
                        _ => unreachable!(),
                    };
                }
            }
        }
        return (None, None);
    }
    for &st in &TR_PERM_ROW {
        if row >= st && row < st + 10 {
            let d = row - st;
            return match d {
                0..=3 => (Some(d), None),
                4 => (None, Some(0)),
                5 => (None, Some(1)),
                6..=9 => (Some(d - 2), None),
                _ => unreachable!(),
            };
        }
    }
    (None, None)
}

#[inline]
fn rc_full_table(r: usize) -> &'static [F; T] {
    if r < 4 { &RC_INIT[r] } else { &RC_FINAL[r - 4] }
}

/// Fill a single 10-row Poseidon2 permutation starting at `start_row`, given raw `input` (pre-initial-`M_E`)
/// and 12 carried columns `carry[0..12]` (written into `cols[20..32]` on all 10 rows).
/// Returns the final permutation output `P_20(input)`.
fn write_perm_10(
    tr: &mut OuterTrace,
    start_row: usize,
    raw_input: [F; T],
    carry: [F; 12],
) -> [F; T] {
    let mut s = raw_input;
    apply_me(&mut s);

    // Rows 0..3: Initial Full Rounds 0..3
    for r in 0..4 {
        let row = start_row + r;
        tr.set_slice(row, 0, &s);
        tr.set_slice(row, 20, &carry);
        let mut y = [F::ZERO; T];
        for i in 0..T {
            y[i] = sbox7(s[i].add(RC_INIT[r][i]));
        }
        tr.set_slice(row, 32, &y);
        s = y;
        apply_me(&mut s);
    }

    // Row 4: Partial Rounds 0..10
    {
        let row = start_row + 4;
        tr.set_slice(row, 0, &s);
        tr.set_slice(row, 20, &carry);
        for k in 0..11 {
            let yk = sbox7(s[0].add(RC_INT[k]));
            tr.set(row, 52 + k, yk);
            s[0] = yk;
            apply_mi(&mut s);
        }
    }

    // Row 5: Partial Rounds 11..21
    {
        let row = start_row + 5;
        tr.set_slice(row, 0, &s);
        tr.set_slice(row, 20, &carry);
        for k in 0..11 {
            let yk = sbox7(s[0].add(RC_INT[11 + k]));
            tr.set(row, 52 + k, yk);
            s[0] = yk;
            apply_mi(&mut s);
        }
    }

    // Rows 6..9: Final Full Rounds 0..3
    for r in 0..4 {
        let row = start_row + 6 + r;
        tr.set_slice(row, 0, &s);
        tr.set_slice(row, 20, &carry);
        let mut y = [F::ZERO; T];
        for i in 0..T {
            y[i] = sbox7(s[i].add(RC_FINAL[r][i]));
        }
        tr.set_slice(row, 32, &y);
        s = y;
        apply_me(&mut s);
    }
    s
}

/// Fill deterministic un-gated S-box columns (`cols[32..52]` and `cols[52..63]`) on ALL 8,192 rows
/// so every un-gated degree-7 S-box constraint vanishes identically on every row!
fn fill_all_ungated_sboxes(tr: &mut OuterTrace) {
    for row in 0..OUTER_N_ROWS {
        let (full_opt, part_opt) = row_perm_kind(row);
        let mut cur_s = [F::ZERO; T];
        for i in 0..T {
            cur_s[i] = tr.get(row, i);
        }

        // Full S-boxes cols[32..52]: rc_full[i] = RC_FULL[r][i] if full_opt == Some(r), else 0!
        if let Some(r) = full_opt {
            let rc = rc_full_table(r);
            for i in 0..T {
                let expected = sbox7(cur_s[i].add(rc[i]));
                debug_assert_eq!(tr.get(row, 32 + i), expected, "full sbox mismatch row={} i={}", row, i);
            }
        } else {
            for i in 0..T {
                tr.set(row, 32 + i, sbox7(cur_s[i]));
            }
        }

        // Partial S-boxes cols[52..63]: rc_part[k] = RC_INT[11*c + k] if part_opt == Some(c), else 0!
        let mut st = cur_s;
        if let Some(c) = part_opt {
            for k in 0..11 {
                let expected = sbox7(st[0].add(RC_INT[11 * c + k]));
                debug_assert_eq!(tr.get(row, 52 + k), expected, "part sbox mismatch row={} k={}", row, k);
                st[0] = expected;
                apply_mi(&mut st);
            }
        } else {
            for k in 0..11 {
                let yk = sbox7(st[0]);
                tr.set(row, 52 + k, yk);
                st[0] = yk;
                apply_mi(&mut st);
            }
        }
    }
}

/// Write a 4-row canonical PoW check (`< P`, zero wraparound) for `state[0]` at `start_row..start_row+4`,
/// keeping `state[0..20]` intact in `cols[0..20]` and `claim` intact in `cols[29..32]`!
/// Uses `cols[20..29]` (`9` cols = `8` two-bit limbs + `1` running accumulator):
///   - Row 0: `q_hi` low 16 bits (`8` limbs = `cols[20..28]`), `cols[28]` = `all1_hi0` (1 iff all 8 limbs == 3)
///   - Row 1: `q_hi` high 16 bits (`8` limbs = `cols[20..28]`), `cols[28]` = `q_hi_lo16` (carry from Row 0)
///   - Row 2: `q_lo` low 16 bits (`8` limbs = `cols[20..28]`), `cols[28]` = `q_hi` (full 32-bit `q_hi`)
///   - Row 3: `q_lo` high 8 bits (`4` limbs = `cols[20..24]`), `cols[24]` = `all1_hi` (`1` iff `q_hi == 2^32 - 1`),
///            `cols[25]` = `q_lo_lo16`, `cols[26]` = `q_hi`, `cols[27]` = `q_lo_full`, `cols[28]` = `0`!
fn write_pow_4rows(
    tr: &mut OuterTrace,
    start_row: usize,
    state: [F; T],
    bits: u32,
    claim_carry: EF,
) {
    assert!(bits >= 8 && bits <= 24, "PoW bits must be in 8..=24, got {}", bits);
    let val = state[0].0;
    assert_eq!(val & ((1u64 << bits) - 1), 0, "write_pow_4rows: PoW predicate failed!");
    let q_hi = val >> 32;
    let q_lo = (val & 0xFFFF_FFFF) >> bits;
    let q_hi_lo16 = q_hi & 0xFFFF;
    let q_hi_hi16 = q_hi >> 16;
    let q_lo_lo16 = q_lo & 0xFFFF;
    let q_lo_hi8 = q_lo >> 16;

    // Row 0: q_hi_lo16
    let r0 = start_row;
    tr.set_slice(r0, 0, &state);
    for k in 0..8 {
        tr.set(r0, 20 + k, F((q_hi_lo16 >> (2 * k)) & 3));
    }
    let all1_hi0 = if q_hi_lo16 == 0xFFFF { F::ONE } else { F::ZERO };
    tr.set(r0, 28, all1_hi0);
    tr.set_ef(r0, 29, claim_carry);

    // Row 1: q_hi_hi16
    let r1 = start_row + 1;
    tr.set_slice(r1, 0, &state);
    for k in 0..8 {
        tr.set(r1, 20 + k, F((q_hi_hi16 >> (2 * k)) & 3));
    }
    let all1_hi1 = if q_hi_hi16 == 0xFFFF { F::ONE } else { F::ZERO };
    // Store q_hi_lo16 in col 28? Wait: we also need all1_hi0!
    // Even simpler: compute `is_not_max_hi = (2^32 - 1 - q_hi) * inv`? Wait: if q_hi == 2^32 - 1, q_lo MUST == 0!
    // Instead of carrying all1_hi0 across rows, on Row 3 we have `q_hi` AND we simply witness `inv_hi` (if q_hi != 2^32-1)
    // and `is_max_hi` (boolean): `(q_hi - (2^32 - 1)) * is_max_hi == 0` AND `(q_hi - (2^32 - 1)) * inv_hi == 1 - is_max_hi`
    // AND `is_max_hi * q_lo == 0`!! ZERO extra bits carried!!
    let _ = (all1_hi0, all1_hi1);
    tr.set(r1, 28, F(q_hi_lo16));
    tr.set_ef(r1, 29, claim_carry);

    // Row 2: q_lo_lo16
    let r2 = start_row + 2;
    tr.set_slice(r2, 0, &state);
    for k in 0..8 {
        tr.set(r2, 20 + k, F((q_lo_lo16 >> (2 * k)) & 3));
    }
    tr.set(r2, 28, F(q_hi));
    tr.set_ef(r2, 29, claim_carry);

    // Row 3: q_lo_hi8 (4 limbs) + canonical < P check + state[0] == q_hi*2^32 + q_lo*2^bits!
    let r3 = start_row + 3;
    tr.set_slice(r3, 0, &state);
    for k in 0..4 {
        tr.set(r3, 20 + k, F((q_lo_hi8 >> (2 * k)) & 3));
    }
    let max_u32 = 0xFFFF_FFFFu64;
    let (is_max_hi, inv_hi) = if q_hi == max_u32 {
        (F::ONE, F::ZERO)
    } else {
        (F::ZERO, F(q_hi).sub(F(max_u32)).inv())
    };
    tr.set(r3, 24, is_max_hi);
    tr.set(r3, 25, inv_hi);
    tr.set(r3, 26, F(q_lo_lo16));
    tr.set(r3, 27, F(q_hi));
    // col 28: bit mask check for odd `bits` (if (32 - bits) is odd, top limb must be in {0, 1}!)
    tr.set(r3, 28, F(q_lo));
    tr.set_ef(r3, 29, claim_carry);
}

/// Write a 3-row canonical low-18-bit extraction check (`< P`, zero wraparound) for `state[lane]`
/// (`state[lane] == q_hi * 2^32 + q_mid * 2^18 + idx`, where `q_hi < 2^32`, `q_mid < 2^14`, `idx < 2^18`,
/// and `q_hi == 2^32 - 1 => q_mid == 0 && idx == 0`) at `start_row..start_row+3`,
/// preserving `state[0..20]` and `claim_carry`!
fn write_qidx_3rows(
    tr: &mut OuterTrace,
    start_row: usize,
    state: [F; T],
    lane: usize,
    idx: usize,
    claim_carry: EF,
) {
    let val = state[lane].0;
    assert_eq!((val & ((1u64 << 18) - 1)) as usize, idx, "write_qidx_3rows: idx mismatch");
    let q_hi = val >> 32;
    let q_mid = (val & 0xFFFF_FFFF) >> 18; // 14 bits = 7 two-bit limbs!
    let q_hi_lo16 = q_hi & 0xFFFF;
    let q_hi_hi16 = q_hi >> 16;

    // Row 0: q_hi_lo16 (8 limbs)
    let r0 = start_row;
    tr.set_slice(r0, 0, &state);
    for k in 0..8 {
        tr.set(r0, 20 + k, F((q_hi_lo16 >> (2 * k)) & 3));
    }
    tr.set(r0, 28, F::ZERO);
    tr.set_ef(r0, 29, claim_carry);

    // Row 1: q_hi_hi16 (8 limbs), col 28 = q_hi_lo16
    let r1 = start_row + 1;
    tr.set_slice(r1, 0, &state);
    for k in 0..8 {
        tr.set(r1, 20 + k, F((q_hi_hi16 >> (2 * k)) & 3));
    }
    tr.set(r1, 28, F(q_hi_lo16));
    tr.set_ef(r1, 29, claim_carry);

    // Row 2: q_mid (7 limbs in cols 20..27) + is_max_hi (27) + inv_hi (28? Wait: we also need q_hi!)
    // Put q_mid in cols 20..27 (7 limbs), is_max_hi in col 27, q_hi in col 28 -> wait: where does inv_hi go?
    // Put `inv_hi` in col 63 (our 1 FREE non-shifted col on every row!!)!
    let r2 = start_row + 2;
    tr.set_slice(r2, 0, &state);
    for k in 0..7 {
        tr.set(r2, 20 + k, F((q_mid >> (2 * k)) & 3));
    }
    let max_u32 = 0xFFFF_FFFFu64;
    let (is_max_hi, inv_hi) = if q_hi == max_u32 {
        (F::ONE, F::ZERO)
    } else {
        (F::ZERO, F(q_hi).sub(F(max_u32)).inv())
    };
    tr.set(r2, 27, is_max_hi);
    tr.set(r2, 28, F(q_hi));
    tr.set_ef(r2, 29, claim_carry);
    tr.set(r2, 63, inv_hi);
}

// ===================================================================== Helper: Write 1 Tree 0 Query (122 rows)

fn write_tree0_query(
    tr: &mut OuterTrace,
    base_row: usize,
    j: usize,
    vt: &InnerVerificationTrace,
    acc_s0_in: EF,
) -> EF {
    let q = &vt.tree0_queries[j];
    let idx = q.leaf_idx;
    let ch = &vt.inner_chal;
    let w_n0_inv = F::two_adic_generator(LOG_N0_IN).inv();
    let tab_y = limb_pow_tables(w_n0_inv);

    // Row 0 (T0_START): 9 limbs of idx -> y0, y1..y4
    let mut limbs = [0usize; 9];
    let mut y_prods = [F::ONE; 9];
    let mut acc_y = F::ONE;
    for k in 0..9 {
        let d = (idx >> (2 * k)) & 3;
        limbs[k] = d;
        acc_y = acc_y.mul(tab_y[k][d]);
        y_prods[k] = acc_y;
    }
    let y0 = y_prods[8];
    let y1 = y0.square();
    let y2 = y1.square();
    let y3 = y2.square();
    let y4 = y3.square();

    for k in 0..9 {
        tr.set(base_row, k, F(limbs[k] as u64));
    }
    for k in 0..8 {
        // y_prods[0] is mux(d0), y_prods[1..=8] are running products (8 cols: 9..17)
        tr.set(base_row, 9 + k, y_prods[k + 1]);
    }
    tr.set(base_row, 17, y1);
    tr.set(base_row, 18, y2);
    tr.set(base_row, 19, y3);
    tr.set(base_row, 20, y4);
    tr.set_ef(base_row, 25, acc_s0_in);

    // Row 1 (T0_LEAF_0): initial leaf sponge state, acc_s0 = acc_s0_in * gamma_0
    let acc_after_gamma = acc_s0_in.mul(ch.gamma_0);
    let mut init_st = [F::ZERO; T];
    init_st[15] = DOMAIN_LEAF;
    init_st[16] = F((LEAF0_ELEMS + 2) as u64); // 34
    tr.set_slice(base_row + 1, 0, &init_st);
    tr.set_slice(base_row + 1, 20, &[y0, y1, y2, y3, y4]);
    tr.set_ef(base_row + 1, 25, acc_after_gamma);
    tr.set(base_row + 1, 28, F(idx as u64));

    // Compute exact per-chunk fold contributions using fold_t0_chunk_e3 (guaranteed bit-exact!)
    let alphas0_e3 = [
        E3::from_inner_ef(ch.alphas_0[0]),
        E3::from_inner_ef(ch.alphas_0[1]),
        E3::from_inner_ef(ch.alphas_0[2]),
        E3::from_inner_ef(ch.alphas_0[3]),
        E3::from_inner_ef(ch.alphas_0[4]),
    ];
    let y_ef5 = [
        EF::from_base(y0),
        EF::from_base(y1),
        EF::from_base(y2),
        EF::from_base(y3),
        EF::from_base(y4),
    ];
    let e3_to_ef = |v: E3| EF([v.0[0].0[0], v.0[1].0[0], v.0[2].0[0]]);

    // Chunk 0 (leaf[0..15]) -> Leaf Perm 0 (rows 2..11)
    let mut d0 = [EF::ZERO; 15];
    for i in 0..15 {
        d0[i] = EF::from_base(q.leaf[i]);
    }
    let acc_p0 = acc_after_gamma.add(e3_to_ef(fold_t0_chunk_e3(0, &d0, &y_ef5, &alphas0_e3)));
    let mut carry_p0 = [F::ZERO; 12];
    carry_p0[0..5].copy_from_slice(&[y0, y1, y2, y3, y4]);
    carry_p0[5..8].copy_from_slice(&acc_p0.0);
    carry_p0[8] = F(idx as u64);
    let out_p0 = write_perm_10(tr, base_row + 2, q.leaf_perms[0].input, carry_p0);
    debug_assert_eq!(out_p0, q.leaf_perms[0].output);

    // Chunk 1 (leaf[15..30]) -> Leaf Perm 1 (rows 12..21)
    let mut d1 = [EF::ZERO; 15];
    for i in 0..15 {
        d1[i] = EF::from_base(q.leaf[15 + i]);
    }
    let acc_p1 = acc_p0.add(e3_to_ef(fold_t0_chunk_e3(1, &d1, &y_ef5, &alphas0_e3)));
    let mut carry_p1 = [F::ZERO; 12];
    carry_p1[0..5].copy_from_slice(&[y0, y1, y2, y3, y4]);
    carry_p1[5..8].copy_from_slice(&acc_p1.0);
    carry_p1[8] = F(idx as u64);
    let out_p1 = write_perm_10(tr, base_row + 12, q.leaf_perms[1].input, carry_p1);
    debug_assert_eq!(out_p1, q.leaf_perms[1].output);

    // Chunk 2 (leaf[30], leaf[31], salt[0], salt[1]) -> Leaf Perm 2 (rows 22..31)
    let mut d2 = [EF::ZERO; 15];
    d2[0] = EF::from_base(q.leaf[30]);
    d2[1] = EF::from_base(q.leaf[31]);
    let acc_p2 = acc_p1.add(e3_to_ef(fold_t0_chunk_e3(2, &d2, &y_ef5, &alphas0_e3)));
    debug_assert_eq!(
        acc_p2,
        acc_after_gamma.add(q.folded_val),
        "Tree 0 fold_t0_chunk_e3 mismatch at query j={}",
        j
    );
    let mut carry_p2 = [F::ZERO; 12];
    // dm_x = 0 on Leaf Perm 2 so FULL_7 parent = out_p2[0..5] + 0 = leaf_digest!
    carry_p2[5..8].copy_from_slice(&acc_p2.0);
    carry_p2[8] = F(idx as u64);
    // Slot bits (b0, b1) for Merkle lvl 0 sit in cols[29..31] on FULL_7 of Leaf Perm 2 (row base+31)!
    let out_p2 = write_perm_10(tr, base_row + 22, q.leaf_perms[2].input, carry_p2);
    debug_assert_eq!(out_p2[0..5], q.leaf_digest);
    tr.set(base_row + 31, 29, F((idx & 1) as u64));
    tr.set(base_row + 31, 30, F(((idx >> 1) & 1) as u64));

    // 9 Merkle levels (lvl 0..8, rows 32..121)
    let mut cur_idx = idx;
    for lvl in 0..MERKLE4_DEPTH {
        cur_idx >>= 2;
        let mrec = &q.merkle_perms[lvl];
        let mut carry_m = [F::ZERO; 12];
        carry_m[0..5].copy_from_slice(&mrec.input[0..5]); // dm_x = x[0..5]
        carry_m[5..8].copy_from_slice(&acc_p2.0);
        carry_m[8] = F(cur_idx as u64);
        let start = base_row + 32 + 10 * lvl;
        let out_m = write_perm_10(tr, start, mrec.input, carry_m);
        debug_assert_eq!(out_m, mrec.output);
        if lvl + 1 < MERKLE4_DEPTH {
            // Set slot bits (b0, b1) for next level on FULL_7 (row start + 9)
            tr.set(start + 9, 29, F((cur_idx & 1) as u64));
            tr.set(start + 9, 30, F(((cur_idx >> 1) & 1) as u64));
        }
    }
    debug_assert_eq!(cur_idx, 0);
    acc_p2
}

// ===================================================================== Helper: Write 1 Tree 1 Query (133 rows, off 122..254)

fn write_tree1_query(
    tr: &mut OuterTrace,
    base_row: usize, // blk * 256 + 122
    j: usize,
    vt: &InnerVerificationTrace,
    acc_s0_pass: EF,
) {
    let q = &vt.tree1_queries[j];
    let idx = q.leaf_idx;
    let ch = &vt.inner_chal;
    let w_t18 = F::two_adic_generator(TREE1_H);
    let w_n1_inv = F::two_adic_generator(LOG_N1_IN).inv();
    let tab_u = limb_pow_tables(w_t18);
    let tab_y = limb_pow_tables(w_n1_inv);

    // Row 0 (off 122, T1_START_0): 9 limbs of idx -> u_j and y0
    let mut limbs = [0usize; 9];
    let mut u_prods = [F::ONE; 9];
    let mut y_prods = [F::ONE; 9];
    let mut acc_u = F::ONE;
    let mut acc_y = F::ONE;
    for k in 0..9 {
        let d = (idx >> (2 * k)) & 3;
        limbs[k] = d;
        acc_u = acc_u.mul(tab_u[k][d]);
        acc_y = acc_y.mul(tab_y[k][d]);
        u_prods[k] = acc_u;
        y_prods[k] = acc_y;
    }
    let u_j = u_prods[8];
    let y0 = y_prods[8];
    debug_assert_eq!(u_j, q.u_j);

    for k in 0..9 {
        tr.set(base_row, k, F(limbs[k] as u64));
    }
    for k in 0..8 {
        tr.set(base_row, 9 + k, u_prods[k + 1]);
        tr.set(base_row, 17 + k, y_prods[k + 1]);
    }
    tr.set_ef(base_row, 25, acc_s0_pass);
    tr.set(base_row, 28, F(idx as u64));

    // Row 1 (off 123, T1_START_1): u_j, y0, u_j^2..u_j^15 (14 cols), y1..y3 (3 cols), acc_s0, idx
    let r1 = base_row + 1;
    let mut u_pows = [F::ONE; 16];
    for k in 1..16 {
        u_pows[k] = u_pows[k - 1].mul(u_j);
    }
    let y1 = y0.square();
    let y2 = y1.square();
    let y3 = y2.square();
    tr.set(r1, 0, u_j);
    tr.set(r1, 1, y0);
    for k in 2..16 {
        tr.set(r1, k, u_pows[k]); // cols 2..16 = u^2..u^15
    }
    tr.set(r1, 16, y1);
    tr.set(r1, 17, y2);
    tr.set(r1, 18, y3);
    tr.set_ef(r1, 25, acc_s0_pass);
    tr.set(r1, 28, F(idx as u64));

    let neg_afinal = EF::ZERO.sub(eval_poly_at_base(&ch.a_final_in, u_j));
    debug_assert_eq!(neg_afinal.add(q.folded_val), EF::ZERO);

    // Row 2 (off 124, T1_LEAF_0): initial leaf sponge state, fold_acc = -a_final(u_j) in cols[29..32]
    let r2 = base_row + 2;
    let mut init_st = [F::ZERO; T];
    init_st[15] = DOMAIN_LEAF;
    init_st[16] = F((LEAF1_ELEMS * 3 + 2) as u64); // 50
    tr.set_slice(r2, 0, &init_st);
    tr.set_slice(r2, 20, &[y0, y1, y2, y3, F::ZERO]);
    tr.set_ef(r2, 25, acc_s0_pass);
    tr.set(r2, 28, F(idx as u64));
    tr.set_ef(r2, 29, neg_afinal);

    let alphas1_e3 = [
        E3::from_inner_ef(ch.alphas_1[0]),
        E3::from_inner_ef(ch.alphas_1[1]),
        E3::from_inner_ef(ch.alphas_1[2]),
        E3::from_inner_ef(ch.alphas_1[3]),
    ];
    let y_ef4 = [EF::from_base(y0), EF::from_base(y1), EF::from_base(y2), EF::from_base(y3)];
    let e3_to_ef = |v: E3| EF([v.0[0].0[0], v.0[1].0[0], v.0[2].0[0]]);

    // 4 Leaf Perms (rows 3..42 relative to base_row, i.e., off 125..164)
    let mut fold_acc = neg_afinal;
    for chunk in 0..4 {
        let mut dc = [EF::ZERO; 15];
        if chunk < 3 {
            for k in 0..5 {
                let v = q.leaf[5 * chunk + k];
                dc[3 * k] = EF::from_base(v.0[0]);
                dc[3 * k + 1] = EF::from_base(v.0[1]);
                dc[3 * k + 2] = EF::from_base(v.0[2]);
            }
        } else {
            let v = q.leaf[15];
            dc[0] = EF::from_base(v.0[0]);
            dc[1] = EF::from_base(v.0[1]);
            dc[2] = EF::from_base(v.0[2]);
        }
        fold_acc = fold_acc.add(e3_to_ef(fold_t1_chunk_e3(chunk, &dc, &y_ef4, &alphas1_e3)));
        if chunk == 3 {
            debug_assert_eq!(fold_acc, EF::ZERO, "Tree 1 fold_acc != 0 at query j={}", j);
        }
        let mut carry = [F::ZERO; 12];
        if chunk < 3 {
            carry[0..4].copy_from_slice(&[y0, y1, y2, y3]);
        } // else chunk == 3: dm_x = 0 for Merkle lvl 0!
        carry[5..8].copy_from_slice(&acc_s0_pass.0);
        carry[8] = F(idx as u64);
        carry[9..12].copy_from_slice(&fold_acc.0);
        let start = base_row + 3 + 10 * chunk;
        let out_p = write_perm_10(tr, start, q.leaf_perms[chunk].input, carry);
        debug_assert_eq!(out_p, q.leaf_perms[chunk].output);
    }
    // Slot bits (b0, b1) for Merkle lvl 0 sit in cols[29..31] on FULL_7 of Leaf Perm 3 (base_row + 42 = off 164)
    tr.set(base_row + 42, 29, F((idx & 1) as u64));
    tr.set(base_row + 42, 30, F(((idx >> 1) & 1) as u64));

    // 9 Merkle Perms (base_row + 43 .. base_row + 132, i.e., off 165..254)
    let mut cur_idx = idx;
    for lvl in 0..MERKLE4_DEPTH {
        cur_idx >>= 2;
        let mrec = &q.merkle_perms[lvl];
        let mut carry_m = [F::ZERO; 12];
        carry_m[0..5].copy_from_slice(&mrec.input[0..5]);
        carry_m[5..8].copy_from_slice(&acc_s0_pass.0);
        carry_m[8] = F(cur_idx as u64);
        let start = base_row + 43 + 10 * lvl;
        let out_m = write_perm_10(tr, start, mrec.input, carry_m);
        debug_assert_eq!(out_m, mrec.output);
        if lvl + 1 < MERKLE4_DEPTH {
            tr.set(start + 9, 29, F((cur_idx & 1) as u64));
            tr.set(start + 9, 30, F(((cur_idx >> 1) & 1) as u64));
        }
    }
    debug_assert_eq!(cur_idx, 0);
}

// ===================================================================== Helper: Inner MiniVM AIR Powers & Terms

#[derive(Clone)]
pub struct MiniVmPublicCoeffs {
    is_wit: E3,
    is_first: E3,
    is_last: E3,
    not_last: E3,
    /// `ap[k] = alpha_air^k` for `k = 0..62`. Constraint `m` (`0..62`) gets weight `ap[61 - m]`.
    ap: [E3; 62],
}

fn precompute_minivm_coeffs(ch: &InnerChal) -> MiniVmPublicCoeffs {
    let r_zc: [E3; IN_LOG_ROWS] = std::array::from_fn(|i| E3::from_inner_ef(ch.r_zc[i]));
    let alpha = E3::from_inner_ef(ch.alpha_air);
    let is_wit = E3::ONE.sub(r_zc[6]);
    let mut is_first = E3::ONE;
    let mut is_last = E3::ONE;
    for i in 0..IN_LOG_STEPS {
        is_first = is_first.mul(E3::ONE.sub(r_zc[i]));
        is_last = is_last.mul(r_zc[i]);
    }
    let not_last = E3::ONE.sub(is_last);
    let mut ap = [E3::ONE; 62];
    for k in 1..62 {
        ap[k] = ap[k - 1].mul(alpha);
    }
    MiniVmPublicCoeffs { is_wit, is_first, is_last, not_last, ap }
}

/// Evaluate exact MiniVM constraint contributions for Pass M1 at Perm 24 (`op0..3` x `imm, val_dst, val_src, res, aux, is_zero`,
/// EXCLUDING `m=25 MIX`, `m=29 SHR2`, `m=30 MIX` which are computed in Pass M2 with degree `<= 5`!).
fn eval_m1_perm24_terms(
    op_bits: &[E3; 4],
    imm: E3,
    val_dst: E3,
    val_src: E3,
    res: E3,
    aux: E3,
    is_zero: E3,
    mc: &MiniVmPublicCoeffs,
) -> E3 {
    let is_op = expand_eq4_e3(op_bits);
    let mut acc = E3::ZERO;

    // m = 25 (alu_res, excluding MIX's -aux^2*t_mix term which goes to M2; res - val_dst of MIX stays here!)
    let is_keep = is_op[OP_HALT as usize]
        .add(is_op[OP_JNZ as usize])
        .add(is_op[OP_ASSERT_Z as usize])
        .add(is_op[OP_MIX as usize]);
    let alu_no_mix = is_keep.mul(res.sub(val_dst))
        .add(is_op[OP_ADD as usize].mul(res.sub(val_dst).sub(val_src)))
        .add(is_op[OP_SUB as usize].mul(res.sub(val_dst).add(val_src)))
        .add(is_op[OP_MUL as usize].mul(res.sub(val_dst.mul(val_src))))
        .add(is_op[OP_ADDI as usize].mul(res.sub(val_dst).sub(imm)))
        .add(is_op[OP_MOV as usize].mul(res.sub(val_src)))
        .add(is_op[OP_MOVI as usize].mul(res.sub(imm)))
        .add(is_op[OP_EQZ as usize].mul(res.sub(is_zero)));
    acc = acc.add(mc.ap[61 - 25].mul(alu_no_mix));

    // m = 26, 27: is_zop * val_src * is_zero; is_zop * (val_src * aux - (1 - is_zero))
    let is_zop = is_op[OP_EQZ as usize].add(is_op[OP_JNZ as usize]);
    acc = acc.add(mc.ap[61 - 26].mul(is_zop.mul(val_src).mul(is_zero)));
    acc = acc.add(mc.ap[61 - 27].mul(is_zop.mul(val_src.mul(aux).sub(E3::ONE.sub(is_zero)))));

    // m = 28: is_op[ASSERT_Z] * val_src
    acc = acc.add(mc.ap[61 - 28].mul(is_op[OP_ASSERT_Z as usize].mul(val_src)));

    // m = 29 (first SHR2 constraint, index 29): is_op[SHR2] * (aux - d_shr*(d_shr - 1)) -> deg 4 + 2 = 6!
    let d_shr = val_src.sub(res.scale_f(F(4)));
    acc = acc.add(mc.ap[61 - 29].mul(is_op[OP_SHR2 as usize].mul(aux.sub(d_shr.mul(d_shr.sub(E3::ONE))))));

    // m = 31 (MIX aux term, index 31): is_op[MIX] * aux (the -is_op[MIX]*t_mix^3 goes to M2!)
    acc = acc.add(mc.ap[61 - 31].mul(is_op[OP_MIX as usize].mul(aux)));

    // m = 32, 33, 34: uses_aux, is_zop, is_zero*aux
    let uses_aux = is_zop.add(is_op[OP_SHR2 as usize]).add(is_op[OP_MIX as usize]);
    acc = acc.add(mc.ap[61 - 32].mul(E3::ONE.sub(uses_aux).mul(aux)));
    acc = acc.add(mc.ap[61 - 33].mul(E3::ONE.sub(is_zop).mul(is_zero)));
    acc = acc.add(mc.ap[61 - 34].mul(is_zero.mul(aux)));

    // m = 43 (pc_target JNZ imm-1 part): -not_last * is_op[JNZ] * (1 - is_zero) * (imm - 1)
    // (the +not_last * is_op[JNZ] * (1 - is_zero) * pc goes to M2!)
    let jnz_imm = is_op[OP_JNZ as usize].mul(E3::ONE.sub(is_zero)).mul(imm.sub(E3::ONE));
    acc = acc.sub(mc.ap[61 - 43].mul(mc.not_last).mul(jnz_imm));

    acc
}

/// Evaluate Pass M2 Perm 21 (`pc0..pc3` + guessed `pc4` -> `-prog_ctl_v, -prog_imm_v`), deg 5!
fn eval_m2_perm21_prog(pc_bits: &[E3; 5], prog: &Program, mc: &MiniVmPublicCoeffs) -> E3 {
    let is_pc = expand_eq5_e3(pc_bits);
    let mut ctl_v = E3::ZERO;
    let mut imm_v = E3::ZERO;
    for k in 0..PROG_LEN {
        ctl_v = ctl_v.add(is_pc[k].scale_f(prog.ctl[k]));
        imm_v = imm_v.add(is_pc[k].scale_f(prog.imm[k]));
    }
    E3::ZERO.sub(mc.ap[61 - 20].mul(ctl_v)).sub(mc.ap[61 - 21].mul(imm_v))
}

/// Evaluate Pass M2 Perm 22 (`halted` + `op0..op3` standalone terms), deg `<= 5`!
fn eval_m2_perm22_terms(halted: E3, op_bits: &[E3; 4], mc: &MiniVmPublicCoeffs) -> E3 {
    let is_op = expand_eq4_e3(op_bits);
    let mut acc = E3::ZERO;
    // m = 17, 18: forbid op 13, 14, 15
    let op32 = op_bits[3].mul(op_bits[2]);
    acc = acc.add(mc.ap[61 - 17].mul(op32.mul(op_bits[0])));
    acc = acc.add(mc.ap[61 - 18].mul(op32.mul(op_bits[1])));
    // m = 24: halted * (1 - is_op[HALT])
    acc = acc.add(mc.ap[61 - 24].mul(halted.mul(E3::ONE.sub(is_op[OP_HALT as usize]))));
    // m = 43: +not_last * is_op[HALT] (since next[8] - (pc + 1 - is_op[HALT] + jnz_term))
    acc = acc.add(mc.ap[61 - 43].mul(mc.not_last).mul(is_op[OP_HALT as usize]));
    // m = 45: -not_last * is_op[HALT] (since next[10] - is_op[HALT])
    acc = acc.sub(mc.ap[61 - 45].mul(mc.not_last).mul(is_op[OP_HALT as usize]));
    // m = 61: is_last * (1 - is_op[HALT])
    acc = acc.add(mc.ap[61 - 61].mul(mc.is_last).mul(E3::ONE.sub(is_op[OP_HALT as usize])));
    acc
}

/// Evaluate Pass M2 Perm 24 (`is_shr2` & `is_mix` degree-3 terms, total deg `<= 4`!),
/// given precomputed `is_shr2` (deg 1) and `is_mix` (deg 1)!
fn eval_m2_perm24_shr_mix(
    is_shr2: E3,
    is_mix: E3,
    imm: E3,
    val_dst: E3,
    val_src: E3,
    res: E3,
    aux: E3,
    mc: &MiniVmPublicCoeffs,
) -> E3 {
    let t_mix = val_dst.add(val_src).add(imm);
    let d_shr = val_src.sub(res.scale_f(F(4)));
    let mut acc = E3::ZERO;
    // m = 25 (MIX part): -is_mix * aux^2 * t_mix
    acc = acc.sub(mc.ap[61 - 25].mul(is_mix).mul(aux.square()).mul(t_mix));
    // m = 30 (second SHR2 constraint, index 30): is_shr2 * aux * (d_shr - 2) * (d_shr - 3)
    acc = acc.add(
        mc.ap[61 - 30]
            .mul(is_shr2)
            .mul(aux)
            .mul(d_shr.sub(E3::from_f(F(2))))
            .mul(d_shr.sub(E3::from_f(F(3)))),
    );
    // m = 31 (MIX t3 part): -is_mix * t_mix^3
    acc = acc.sub(mc.ap[61 - 31].mul(is_mix).mul(t_mix.square().mul(t_mix)));
    acc
}

/// Evaluate Pass M4 remaining inline linear/boolean terms on Perms 19..27!
fn eval_m4_inline_perm(
    p: usize,
    delta: &[EF; 15],
    state_in: &[F; 4],
    state_out: &[F; 4],
    mc: &MiniVmPublicCoeffs,
) -> E3 {
    let ef = |idx: usize| E3::from_slice(&delta[3 * idx..3 * idx + 3]);
    let mut acc = E3::ZERO;
    match p {
        19 => {
            // col[0..5]
            for k in 0..5 {
                let ck = ef(k);
                // Group D: -not_last * col[k] (m = 35 + k)
                acc = acc.sub(mc.ap[61 - (35 + k)].mul(mc.not_last).mul(ck));
                // Group E first: m = 46 + k
                if k < 4 {
                    acc = acc.add(mc.ap[61 - (46 + k)].mul(mc.is_first).mul(ck.sub(E3::from_f(state_in[k]))));
                    // Group E last: m = 57 + k
                    acc = acc.add(mc.ap[61 - (57 + k)].mul(mc.is_last).mul(ck.sub(E3::from_f(state_out[k]))));
                } else {
                    acc = acc.add(mc.ap[61 - (46 + k)].mul(mc.is_first).mul(ck));
                }
            }
        }
        20 => {
            // col[5..8], pc=col[8], clk=col[9]
            for k in 0..3 {
                let ck = ef(k); // col[5+k]
                acc = acc.sub(mc.ap[61 - (40 + k)].mul(mc.not_last).mul(ck));
                acc = acc.add(mc.ap[61 - (51 + k)].mul(mc.is_first).mul(ck));
            }
            let pc = ef(3);
            let clk = ef(4);
            // m = 19: +pc (pc - pc_bits)
            acc = acc.add(mc.ap[61 - 19].mul(pc));
            // m = 43: -not_last * (pc + 1)
            acc = acc.sub(mc.ap[61 - 43].mul(mc.not_last).mul(pc.add(E3::ONE)));
            // m = 44: -not_last * (clk + 1)
            acc = acc.sub(mc.ap[61 - 44].mul(mc.not_last).mul(clk.add(E3::ONE)));
            // m = 54, 55: is_first * pc, is_first * clk
            acc = acc.add(mc.ap[61 - 54].mul(mc.is_first).mul(pc));
            acc = acc.add(mc.ap[61 - 55].mul(mc.is_first).mul(clk));
        }
        21 => {
            // halted=col[10], pc0..pc3=col[11..15]
            let halted = ef(0);
            acc = acc.add(mc.ap[61 - 0].mul(halted.mul(halted.sub(E3::ONE))));
            acc = acc.add(mc.ap[61 - 56].mul(mc.is_first).mul(halted));
            for b in 0..4 {
                let pb = ef(1 + b);
                acc = acc.add(mc.ap[61 - (1 + b)].mul(pb.mul(pb.sub(E3::ONE))));
                acc = acc.sub(mc.ap[61 - 19].mul(pb.scale_f(F(1u64 << b))));
            }
        }
        22 => {
            // pc4=col[15], op0..op3=col[16..20]
            let pc4 = ef(0);
            acc = acc.add(mc.ap[61 - 5].mul(pc4.mul(pc4.sub(E3::ONE))));
            acc = acc.sub(mc.ap[61 - 19].mul(pc4.scale_f(F(16))));
            for b in 0..4 {
                let ob = ef(1 + b);
                acc = acc.add(mc.ap[61 - (6 + b)].mul(ob.mul(ob.sub(E3::ONE))));
                // m = 20: ctl_word op_val part
                acc = acc.add(mc.ap[61 - 20].mul(ob.scale_f(F(1u64 << b))));
            }
        }
        23 => {
            // dst0..dst2=col[20..23], src0..src1=col[23..25]
            for b in 0..3 {
                let db = ef(b);
                acc = acc.add(mc.ap[61 - (10 + b)].mul(db.mul(db.sub(E3::ONE))));
                // m = 20: ctl_word dst_val * 16
                acc = acc.add(mc.ap[61 - 20].mul(db.scale_f(F(16u64 << b))));
            }
            for b in 0..2 {
                let sb = ef(3 + b);
                acc = acc.add(mc.ap[61 - (13 + b)].mul(sb.mul(sb.sub(E3::ONE))));
                // m = 20: ctl_word src_val * 128
                acc = acc.add(mc.ap[61 - 20].mul(sb.scale_f(F(128u64 << b))));
            }
        }
        24 => {
            // src2=col[25], imm=col[26], val_dst=col[27], val_src=col[28], res=col[29]
            let src2 = ef(0);
            acc = acc.add(mc.ap[61 - 15].mul(src2.mul(src2.sub(E3::ONE))));
            acc = acc.add(mc.ap[61 - 20].mul(src2.scale_f(F(512))));
            acc = acc.add(mc.ap[61 - 21].mul(ef(1))); // +imm
            acc = acc.add(mc.ap[61 - 22].mul(ef(2))); // +val_dst
            acc = acc.add(mc.ap[61 - 23].mul(ef(3))); // +val_src
        }
        25 => {
            // aux=col[30], is_zero=col[31], next[0..3]
            let is_zero = ef(1);
            acc = acc.add(mc.ap[61 - 16].mul(is_zero.mul(is_zero.sub(E3::ONE))));
            for k in 0..3 {
                acc = acc.add(mc.ap[61 - (35 + k)].mul(mc.not_last).mul(ef(2 + k)));
            }
        }
        26 => {
            // next[3..8]
            for k in 0..5 {
                acc = acc.add(mc.ap[61 - (38 + k)].mul(mc.not_last).mul(ef(k)));
            }
        }
        27 => {
            // next[8..11] = next_pc, next_clk, next_halted
            acc = acc.add(mc.ap[61 - 43].mul(mc.not_last).mul(ef(0)));
            acc = acc.add(mc.ap[61 - 44].mul(mc.not_last).mul(ef(1)));
            acc = acc.add(mc.ap[61 - 45].mul(mc.not_last).mul(ef(2)));
        }
        _ => {}
    }
    acc
}

// ===================================================================== Helper: Write 4 `eval_minivm_air` Passes (Blocks 20..28)

fn write_minivm_passes(
    tr: &mut OuterTrace,
    proof: &InnerProof,
    vt: &InnerVerificationTrace,
    prog: &Program,
    pub_in: &PublicInputs,
) -> EF {
    let ch = &vt.inner_chal;
    let mc = precompute_minivm_coeffs(ch);
    let e3_to_ef = |v: E3| EF([v.0[0].0[0], v.0[1].0[0], v.0[2].0[0]]);
    let ef_to_e3 = |v: EF| E3::from_inner_ef(v);

    // Helper to get delta[0..15] for transcript perm p (0..28)
    let tr_delta = |p: usize| -> [EF; 15] {
        let mut d = [EF::ZERO; 15];
        if p == 0 {
            for i in 0..4 {
                d[i] = EF::from_base(DOMAIN_FS_IN[i]);
            }
        } else {
            let prev_out = &vt.transcript_perms[p - 1].output;
            let cur_in = &vt.transcript_perms[p].input;
            for i in 0..15 {
                d[i] = EF::from_base(cur_in[i].sub(prev_out[i]));
            }
        }
        d
    };

    // ---------------- PASS M1 (Blocks 20..21): op0..3 x Perm 24/25 ----------------
    let base_m1 = BLK_M1 * 256;
    let mut init_st = [F::ZERO; T];
    init_st[0..4].copy_from_slice(&DOMAIN_FS_IN);
    tr.set_slice(base_m1, 0, &init_st);

    let op_bits = [
        ef_to_e3(proof.col_eval[16]),
        ef_to_e3(proof.col_eval[17]),
        ef_to_e3(proof.col_eval[18]),
        ef_to_e3(proof.col_eval[19]),
    ];
    let air_m1 = e3_to_ef(eval_m1_perm24_terms(
        &op_bits,
        ef_to_e3(proof.col_eval[26]),
        ef_to_e3(proof.col_eval[27]),
        ef_to_e3(proof.col_eval[28]),
        ef_to_e3(proof.col_eval[29]),
        ef_to_e3(proof.col_eval[30]),
        ef_to_e3(proof.col_eval[31]),
        &mc,
    ));

    for p in 0..M_PASS_N_PERMS {
        let mut carry = [F::ZERO; 12];
        if p == 22 || p == 23 {
            carry[0..3].copy_from_slice(&proof.col_eval[16].0);
            carry[3..6].copy_from_slice(&proof.col_eval[17].0);
            carry[6..9].copy_from_slice(&proof.col_eval[18].0);
            carry[9..12].copy_from_slice(&proof.col_eval[19].0);
        } else if p == 24 {
            carry[0..3].copy_from_slice(&proof.col_eval[30].0); // aux
            carry[3..6].copy_from_slice(&proof.col_eval[31].0); // is_zero
            carry[9..12].copy_from_slice(&air_m1.0);
        } else if p >= 25 {
            carry[9..12].copy_from_slice(&air_m1.0);
        }
        write_perm_10(tr, base_m1 + 1 + 10 * p, vt.transcript_perms[p].input, carry);
    }
    // Carry air_m1 through rows base_m1 + 281 .. base_m1 + 511 -> BLK_M2 * 256!
    for r in (base_m1 + 281)..(BLK_M2 * 256) {
        tr.set_ef(r, 29, air_m1);
    }

    // ---------------- PASS M2 (Blocks 22..23): pc4/prog + halted + is_shr2/is_mix + jnz_pc ----------------
    let base_m2 = BLK_M2 * 256;
    tr.set_slice(base_m2, 0, &init_st);
    tr.set_ef(base_m2, 29, air_m1);

    let pc_bits = [
        ef_to_e3(proof.col_eval[11]),
        ef_to_e3(proof.col_eval[12]),
        ef_to_e3(proof.col_eval[13]),
        ef_to_e3(proof.col_eval[14]),
        ef_to_e3(proof.col_eval[15]),
    ];
    let is_op = expand_eq4_e3(&op_bits);
    let is_shr2 = e3_to_ef(is_op[OP_SHR2 as usize]);
    let is_mix = e3_to_ef(is_op[OP_MIX as usize]);
    let jnz_pc = e3_to_ef(is_op[OP_JNZ as usize].mul(ef_to_e3(proof.col_eval[8])));

    let air_m2_p21 = air_m1.add(e3_to_ef(eval_m2_perm21_prog(&pc_bits, prog, &mc)));
    let air_m2_p22 = air_m2_p21.add(e3_to_ef(eval_m2_perm22_terms(
        ef_to_e3(proof.col_eval[10]),
        &op_bits,
        &mc,
    )));
    let air_m2_p24 = air_m2_p22.add(e3_to_ef(eval_m2_perm24_shr_mix(
        is_op[OP_SHR2 as usize],
        is_op[OP_MIX as usize],
        ef_to_e3(proof.col_eval[26]),
        ef_to_e3(proof.col_eval[27]),
        ef_to_e3(proof.col_eval[28]),
        ef_to_e3(proof.col_eval[29]),
        ef_to_e3(proof.col_eval[30]),
        &mc,
    )));
    // Perm 25: +not_last * ap[61 - 43] * jnz_pc * (1 - is_zero)
    let jnz_pc_term = e3_to_ef(
        mc.ap[61 - 43]
            .mul(mc.not_last)
            .mul(ef_to_e3(jnz_pc))
            .mul(E3::ONE.sub(ef_to_e3(proof.col_eval[31]))),
    );
    let air_m2 = air_m2_p24.add(jnz_pc_term);

    for p in 0..M_PASS_N_PERMS {
        let mut carry = [F::ZERO; 12];
        match p {
            0..=19 => {
                carry[9..12].copy_from_slice(&air_m1.0);
            }
            20 => {
                carry[0..3].copy_from_slice(&proof.col_eval[8].0); // pc
                carry[9..12].copy_from_slice(&air_m1.0);
            }
            21 => {
                carry[0..3].copy_from_slice(&proof.col_eval[8].0); // pc
                carry[3..6].copy_from_slice(&proof.col_eval[15].0); // guessed pc4
                carry[6..9].copy_from_slice(&proof.col_eval[10].0); // halted
                carry[9..12].copy_from_slice(&air_m2_p21.0);
            }
            22 | 23 => {
                carry[0..3].copy_from_slice(&is_shr2.0);
                carry[3..6].copy_from_slice(&is_mix.0);
                carry[6..9].copy_from_slice(&jnz_pc.0);
                carry[9..12].copy_from_slice(&air_m2_p22.0);
            }
            24 => {
                carry[0..3].copy_from_slice(&proof.col_eval[30].0); // guessed aux
                carry[6..9].copy_from_slice(&jnz_pc.0);
                carry[9..12].copy_from_slice(&air_m2_p24.0);
            }
            25..=27 => {
                carry[9..12].copy_from_slice(&air_m2.0);
            }
            _ => unreachable!(),
        }
        write_perm_10(tr, base_m2 + 1 + 10 * p, vt.transcript_perms[p].input, carry);
    }
    for r in (base_m2 + 281)..(BLK_M3 * 256) {
        tr.set_ef(r, 29, air_m2);
    }

    // ---------------- PASS M3 (Blocks 24..25): dst0..2 x col[0..8], res ----------------
    let base_m3 = BLK_M3 * 256;
    tr.set_slice(base_m3, 0, &init_st);
    tr.set_ef(base_m3, 29, air_m2);

    let dst_bits = [
        ef_to_e3(proof.col_eval[20]),
        ef_to_e3(proof.col_eval[21]),
        ef_to_e3(proof.col_eval[22]),
    ];
    let is_dst = expand_eq3_e3(&dst_bits);
    let mut d19 = E3::ZERO;
    for k in 0..5 {
        let w = mc.not_last.mul(mc.ap[61 - (35 + k)]).sub(mc.ap[61 - 22]);
        d19 = d19.add(w.mul(is_dst[k]).mul(ef_to_e3(proof.col_eval[k])));
    }
    let air_m3_p19 = air_m2.add(e3_to_ef(d19));
    let mut d20 = E3::ZERO;
    for k in 5..8 {
        let w = mc.not_last.mul(mc.ap[61 - (35 + k)]).sub(mc.ap[61 - 22]);
        d20 = d20.add(w.mul(is_dst[k]).mul(ef_to_e3(proof.col_eval[k])));
    }
    let air_m3_p20 = air_m3_p19.add(e3_to_ef(d20));
    let mut d24 = E3::ZERO;
    let res_e3 = ef_to_e3(proof.col_eval[29]);
    for k in 0..8 {
        d24 = d24.sub(mc.ap[61 - (35 + k)].mul(mc.not_last).mul(is_dst[k]).mul(res_e3));
    }
    let air_m3 = air_m3_p20.add(e3_to_ef(d24));

    for p in 0..M_PASS_N_PERMS {
        let mut carry = [F::ZERO; 12];
        if p <= 23 {
            carry[0..3].copy_from_slice(&proof.col_eval[20].0);
            carry[3..6].copy_from_slice(&proof.col_eval[21].0);
            carry[6..9].copy_from_slice(&proof.col_eval[22].0);
        }
        let a_cur = match p {
            0..=18 => air_m2,
            19 => air_m3_p19,
            20..=23 => air_m3_p20,
            _ => air_m3,
        };
        carry[9..12].copy_from_slice(&a_cur.0);
        write_perm_10(tr, base_m3 + 1 + 10 * p, vt.transcript_perms[p].input, carry);
    }
    // Note: pass dst0..2 at row base_m3 as well
    tr.set_ef(base_m3, 20, proof.col_eval[20]);
    tr.set_ef(base_m3, 23, proof.col_eval[21]);
    tr.set_ef(base_m3, 26, proof.col_eval[22]);
    for r in (base_m3 + 281)..(BLK_M4 * 256) {
        tr.set_ef(r, 29, air_m3);
    }

    // ---------------- PASS M4 (Blocks 26..27): src0..2 x col[0..8] + remaining inline -> * is_wit == air_eval ----------------
    let base_m4 = BLK_M4 * 256;
    tr.set_slice(base_m4, 0, &init_st);
    tr.set_ef(base_m4, 20, proof.col_eval[23]);
    tr.set_ef(base_m4, 23, proof.col_eval[24]);
    tr.set_ef(base_m4, 26, proof.col_eval[25]);
    tr.set_ef(base_m4, 29, air_m3);

    let src_bits = [
        ef_to_e3(proof.col_eval[23]),
        ef_to_e3(proof.col_eval[24]),
        ef_to_e3(proof.col_eval[25]),
    ];
    let is_src = expand_eq3_e3(&src_bits);

    let mut cur_air = air_m3;
    for p in 0..M_PASS_N_PERMS {
        if p >= 19 {
            let dp = tr_delta(p);
            let mut add_e3 = eval_m4_inline_perm(p, &dp, &pub_in.state_in, &pub_in.state_out, &mc);
            if p == 19 {
                for k in 0..5 {
                    add_e3 = add_e3.sub(mc.ap[61 - 23].mul(is_src[k]).mul(ef_to_e3(proof.col_eval[k])));
                }
            } else if p == 20 {
                for k in 5..8 {
                    add_e3 = add_e3.sub(mc.ap[61 - 23].mul(is_src[k]).mul(ef_to_e3(proof.col_eval[k])));
                }
            }
            cur_air = cur_air.add(e3_to_ef(add_e3));
        }
        let mut carry = [F::ZERO; 12];
        if p <= 23 {
            carry[0..3].copy_from_slice(&proof.col_eval[23].0);
            carry[3..6].copy_from_slice(&proof.col_eval[24].0);
            carry[6..9].copy_from_slice(&proof.col_eval[25].0);
        }
        carry[9..12].copy_from_slice(&cur_air.0);
        write_perm_10(tr, base_m4 + 1 + 10 * p, vt.transcript_perms[p].input, carry);
    }

    let air_eval_computed = cur_air.mul(EF::ONE.sub(ch.r_zc[6]));
    assert_eq!(
        air_eval_computed, vt.air_eval,
        "Pass M1..M4 computed air_eval != vt.air_eval!"
    );
    // Row base_m4 + 281 multiplies cur_air * is_wit -> air_eval, carried to ROW_TR_BASE!
    tr.set_ef(base_m4 + 281, 29, air_eval_computed);
    for r in (base_m4 + 281)..ROW_TR_BASE {
        tr.set_ef(r, 29, air_eval_computed);
    }
    air_eval_computed
}

// ===================================================================== Helper: Write Pass 1 (Blocks 28..31)

fn write_pass1_and_tail(
    tr: &mut OuterTrace,
    proof: &InnerProof,
    vt: &InnerVerificationTrace,
    pub_in: &PublicInputs,
    cfg: InnerWhirConfig,
    air_eval: EF,
) {
    let ch = &vt.inner_chal;
    let _ = pub_in;
    let mut init_st = [F::ZERO; T];
    init_st[0..4].copy_from_slice(&DOMAIN_FS_IN);
    tr.set_slice(ROW_TR_BASE, 0, &init_st);

    // Precompute sig_col_pub & sig_next_pub directly from ch.col_eval / ch.next_eval!
    let mut gp_cur = EF::ONE;
    let mut sig_col_pub = EF::ZERO;
    for c in 0..IN_N_COLS {
        sig_col_pub = sig_col_pub.add(gp_cur.mul(ch.col_eval[c]));
        gp_cur = gp_cur.mul(ch.gamma_col);
    }
    let mut bp_cur = EF::ONE;
    let mut sig_next_pub = EF::ZERO;
    for j in 0..IN_N_NEXT {
        sig_next_pub = sig_next_pub.add(bp_cur.mul(ch.next_eval[j]));
        bp_cur = bp_cur.mul(ch.beta_sh);
    }
    let eta2 = ch.eta.square();
    let eta3 = eta2.mul(ch.eta);
    let eta4 = eta3.mul(ch.eta);
    let eta5 = eta4.mul(ch.eta);

    let mut eq_acc = EF::ZERO;
    let mut zc_claim = EF::ZERO;
    let mut whir_acc = EF::ZERO;
    let mut sh_claim = EF::ZERO;
    let mut whir_claim = EF::ZERO;
    let mut pow_idx = 0usize;

    let mut sh_claim_post_34 = EF::ZERO;
    let mut sigma_shift_saved = EF::ZERO;
    let mut v_g_sh_saved = EF::ZERO;

    for p in 0..57 {
        let perm_in = vt.transcript_perms[p].input;
        let perm_out = vt.transcript_perms[p].output;

        // Update accumulators at entry into perm p (matching the exact fused FULL_7 of perm p-1!)
        match p {
            3 => {
                // Absorbs rt0_in[0..5], h_zc[0..3]
                zc_claim = ch.rho_zc.mul(proof.h_zc);
                whir_acc = eta2.mul(proof.h_zc);
            }
            4 => {
                // S_3 squeezes alpha_air, tau[0..4]
                eq_acc = eval_eq(&vt.tau[0..4], &ch.r_zc[0..4]);
            }
            5 => {
                // S_4 squeezes tau[4..6], rho_zc
                eq_acc = eq_acc.mul(eval_eq(&vt.tau[4..6], &ch.r_zc[4..6]));
                debug_assert_eq!(eq_acc, vt.eq6_val);
                // Also ZC round 0 Part A!
                let r = ch.r_zc[0];
                let mut r_pows = [EF::ONE; 9];
                for d in 1..9 { r_pows[d] = r_pows[d - 1].mul(r); }
                let sc = proof.zc_sc[0];
                zc_claim = r.mul(zc_claim)
                    .add(EF::ONE.sub(r.add(r)).mul(sc[0]))
                    .add(r_pows[2].sub(r).mul(sc[1]))
                    .add(r_pows[3].sub(r).mul(sc[2]))
                    .add(r_pows[4].sub(r).mul(sc[3]))
                    .add(r_pows[5].sub(r).mul(sc[4]));
            }
            6..=18 => {
                let round = (p - 5) / 2;
                let is_part_a = (p - 5) % 2 == 0;
                let r = ch.r_zc[round];
                let mut r_pows = [EF::ONE; 9];
                for d in 1..9 { r_pows[d] = r_pows[d - 1].mul(r); }
                let sc = proof.zc_sc[round];
                if is_part_a {
                    zc_claim = r.mul(zc_claim)
                        .add(EF::ONE.sub(r.add(r)).mul(sc[0]))
                        .add(r_pows[2].sub(r).mul(sc[1]))
                        .add(r_pows[3].sub(r).mul(sc[2]))
                        .add(r_pows[4].sub(r).mul(sc[3]))
                        .add(r_pows[5].sub(r).mul(sc[4]));
                } else {
                    zc_claim = zc_claim
                        .add(r_pows[6].sub(r).mul(sc[5]))
                        .add(r_pows[7].sub(r).mul(sc[6]))
                        .add(r_pows[8].sub(r).mul(sc[7]));
                    debug_assert_eq!(zc_claim, vt.zc_steps[round].claim_out);
                }
            }
            19..=24 => {}
            25 => {
                // col[0..32] & next[0..11] bound in INNER_CHAL -> jump whir_acc by +sig_col_pub directly!
                whir_acc = whir_acc.add(sig_col_pub);
                zc_claim = zc_claim.sub(eq_acc.mul(air_eval));
            }
            26 => {}
            27 => {
                // next[0..11] bound in INNER_CHAL -> set sh_claim = sig_next_pub + rho_sh * h_sh directly!
                sh_claim = sig_next_pub.add(ch.rho_sh.mul(proof.h_sh));
                debug_assert_eq!(zc_claim, ch.rho_zc.mul(proof.v_g_zc));
                whir_acc = whir_acc
                    .add(eta3.mul(proof.v_g_zc))
                    .add(eta4.mul(proof.h_sh));
            }
            28..=34 => {
                let round = p - 28;
                let [c0, c2] = proof.sh_sc[round];
                let r = ch.r_sh[round];
                let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
                sh_claim = c0.add(r.mul(c1.add(r.mul(c2))));
                debug_assert_eq!(sh_claim, vt.sh_steps[round].claim_out);
                if round == 6 {
                    sh_claim_post_34 = sh_claim;
                }
            }
            35 => {
                // sigma_shift, v_g_sh -> finishes whir_claim_init!
                sigma_shift_saved = proof.sigma_shift;
                v_g_sh_saved = proof.v_g_sh;
                whir_claim = whir_acc
                    .add(ch.eta.mul(proof.sigma_shift))
                    .add(eta5.mul(proof.v_g_sh));
                debug_assert_eq!(whir_claim, vt.whir_claim_init);
                // Remember sh_claim_post_34 - rho_sh * v_g_sh (to check == t_shift * sigma_shift!)
                sh_claim = sh_claim_post_34.sub(ch.rho_sh.mul(proof.v_g_sh));
            }
            36..=40 => {
                let s = p - 36;
                let [c0, c2] = proof.r0_sc[s];
                let a = ch.alphas_0[s];
                let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
                whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
                debug_assert_eq!(whir_claim, vt.r0_steps[s].claim_out);
            }
            41 => {
                // rt1_in: combine OOD + sum_s0 into whir_claim!
                whir_claim = whir_claim.add(ch.gamma_0.mul(ch.ood_y1)).add(ch.sum_s0);
                debug_assert_eq!(whir_claim, vt.whir_claim_post_combine);
            }
            42 | 43 => {}
            44..=47 => {
                let s = p - 44;
                let [c0, c2] = proof.r1_sc[s];
                let a = ch.alphas_1[s];
                let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
                whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
                debug_assert_eq!(whir_claim, vt.r1_steps[s].claim_out);
            }
            48..=50 => {}
            51..=54 => {
                let s = p - 51;
                let [c0, c2] = proof.fin_sc[s];
                let a = ch.alphas_fin[s];
                let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
                whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
                debug_assert_eq!(whir_claim, vt.fin_steps[s].claim_out);
            }
            55 | 56 => {}
            _ => {}
        }

        // Pack 12-col carry for Perm p:
        let mut carry = [F::ZERO; 12];
        if p < 25 {
            carry[0..3].copy_from_slice(&eq_acc.0);
            carry[3..6].copy_from_slice(&zc_claim.0);
            carry[6..9].copy_from_slice(&whir_acc.0);
        } else if p < 28 {
            carry[0..3].copy_from_slice(&sh_claim.0);
            carry[3..6].copy_from_slice(&zc_claim.0);
            carry[6..9].copy_from_slice(&whir_acc.0);
        } else if p < 35 {
            carry[0..3].copy_from_slice(&sh_claim.0);
            carry[6..9].copy_from_slice(&whir_acc.0);
        } else if p == 35 {
            carry[0..3].copy_from_slice(&sh_claim.0); // sh_claim_post_34 - rho_sh*v_g_sh
            carry[3..6].copy_from_slice(&sigma_shift_saved.0);
            carry[9..12].copy_from_slice(&whir_claim.0);
        } else {
            // p >= 36: preserve sh_claim (cols[20..23] only on perm rows without PoW/qidx) — wait!
            // During PoW/qidx rows, cols[20..29] are used for limbs, so ONLY cols[29..32] (whir_claim) survives PoW!
            // Therefore we check sh_claim == t_shift * sigma_shift BEFORE p=36?
            // Wait: ROW_SHIFT_T is at 7,903 (after p=56). Even cleaner: we can compute t_shift directly in eval_outer_air
            // as a PUBLIC CONSTANT (since BOTH r_zc and r_sh are PUBLIC in INNER_CHAL!!)!
            // WAIT A SECOND! Check that: `t_shift_val = eval_shift_t(r_zc, r_sh)` depends ONLY on `r_zc` and `r_sh`
            // (BOTH public in `INNER_CHAL`!), and costs ONLY 39 EF muls!
            // Even better: checking `sh_claim_post_34 == t_shift_val * sigma_shift + rho_sh * v_g_sh` RIGHT ON PERM 35
            // (with t_shift computed in ROW_SHIFT_T or directly) saves carrying sh_claim & sigma_shift!
            carry[9..12].copy_from_slice(&whir_claim.0);
        }

        let start = TR_PERM_ROW[p];
        // Fill 6 stride-16 copy rows between Perm p-1 exit (l=9) and Perm p start (l=0) when no PoW/qChk!
        if p > 0 && !has_post_pow_or_qchk(p - 1) {
            let mut s_me = perm_in;
            apply_me(&mut s_me);
            let prev_start = TR_PERM_ROW[p - 1];
            for r in (prev_start + 10)..(prev_start + 16) {
                tr.set_slice(r, 0, &s_me);
                tr.set_slice(r, 20, &carry);
            }
        }
        let out = write_perm_10(tr, start, perm_in, carry);
        debug_assert_eq!(out, perm_out);

        let fill_copy_st = |tr: &mut OuterTrace, row: usize| {
            tr.set_slice(row, 0, &perm_out);
            tr.set_ef(row, 29, whir_claim);
        };

        // Write post-perm PoW / q0_idx / q1_idx range-check rows & aligned copy rows!
        if (p >= 36 && p <= 40) || (p >= 44 && p <= 47) {
            let bits = if p <= 40 { cfg.fold_pow[0] } else { cfg.fold_pow[1] };
            write_pow_4rows(tr, TR_POW_ROW[pow_idx], perm_out, bits, whir_claim);
            pow_idx += 1;
            fill_copy_st(tr, start + 14);
            fill_copy_st(tr, start + 15);
        } else if p == 42 {
            write_pow_4rows(tr, TR_POW_ROW[pow_idx], perm_out, cfg.query_pow[0], whir_claim);
            pow_idx += 1;
            fill_copy_st(tr, start + 14);
            fill_copy_st(tr, start + 15);
            let q_base = start + 16;
            for k in 0..14 {
                write_qidx_3rows(tr, TR_Q0_CHK_ROW[k], perm_out, 1 + k, ch.q0_idx[k], whir_claim);
                fill_copy_st(tr, TR_Q0_CHK_ROW[k] + 3);
            }
            for r in (q_base + 56)..(q_base + 64) {
                fill_copy_st(tr, r);
            }
        } else if p == 43 {
            for r in (start + 10)..(start + 16) {
                fill_copy_st(tr, r);
            }
            let q_base = start + 16;
            for k in 14..23 {
                write_qidx_3rows(tr, TR_Q0_CHK_ROW[k], perm_out, k - 14, ch.q0_idx[k], whir_claim);
                fill_copy_st(tr, TR_Q0_CHK_ROW[k] + 3);
            }
            for r in (q_base + 36)..(q_base + 48) {
                fill_copy_st(tr, r);
            }
        } else if p == 55 {
            write_pow_4rows(tr, TR_POW_ROW[pow_idx], perm_out, cfg.query_pow[1], whir_claim);
            pow_idx += 1;
            fill_copy_st(tr, start + 14);
            fill_copy_st(tr, start + 15);
            let q_base = start + 16;
            for k in 0..14 {
                write_qidx_3rows(tr, TR_Q1_CHK_ROW[k], perm_out, 1 + k, ch.q1_idx[k], whir_claim);
                fill_copy_st(tr, TR_Q1_CHK_ROW[k] + 3);
            }
            for r in (q_base + 56)..(q_base + 64) {
                fill_copy_st(tr, r);
            }
        } else if p == 56 {
            for r in (start + 10)..(start + 16) {
                fill_copy_st(tr, r);
            }
            let q_base = start + 16;
            for k in 14..17 {
                write_qidx_3rows(tr, TR_Q1_CHK_ROW[k], perm_out, k - 14, ch.q1_idx[k], whir_claim);
                fill_copy_st(tr, TR_Q1_CHK_ROW[k] + 3);
            }
            for r in (q_base + 12)..(q_base + 16) {
                fill_copy_st(tr, r);
            }
        }
    }
    let _ = v_g_sh_saved;
    assert_eq!(pow_idx, 11);

    // ---------------- ROW_SUM_W0 (92 rows = 23 x 4 stride-4, 6,240..6,331) + ROW_TERMINAL (6,332) ----------------
    {
        let w_t18 = F::two_adic_generator(TREE0_H);
        let tab_u = limb_pow_tables(w_t18);
        let mut z1 = [EF::ZERO; M1_IN];
        z1[0..K1_IN].copy_from_slice(&ch.alphas_1);
        z1[K1_IN..M1_IN].copy_from_slice(&ch.alphas_fin);

        let mut acc_w0 = EF::ZERO;
        for step in 0..Q0_IN {
            let j = Q0_IN - 1 - step;
            let idx = ch.q0_idx[j];
            let r0 = ROW_SUM_W0 + 4 * step;
            let r1 = r0 + 1;
            let r2 = r0 + 2;
            let r3 = r0 + 3;

            let mut u_prods = [F::ONE; 9];
            let mut acc_u = F::ONE;
            for k in 0..9 {
                let d = (idx >> (2 * k)) & 3;
                tr.set(r0, k, F(d as u64));
                acc_u = acc_u.mul(tab_u[k][d]);
                u_prods[k] = acc_u;
            }
            for k in 0..8 {
                tr.set(r0, 9 + k, u_prods[k + 1]);
            }
            tr.set_ef(r0, 25, acc_w0);
            tr.set_ef(r0, 29, whir_claim);

            let mut u_sq = [F::ZERO; 8];
            u_sq[0] = u_prods[8];
            for k in 1..8 {
                u_sq[k] = u_sq[k - 1].square();
            }
            let eq_factor = |u: F, z: EF| {
                let ue = EF::from_base(u);
                ue.mul(z).add(EF::ONE.sub(ue).mul(EF::ONE.sub(z)))
            };
            let p01 = eq_factor(u_sq[0], z1[0]).mul(eq_factor(u_sq[1], z1[1]));
            let p23 = eq_factor(u_sq[2], z1[2]).mul(eq_factor(u_sq[3], z1[3]));
            let p0123 = p01.mul(p23);
            tr.set_slice(r1, 0, &u_sq);
            tr.set_ef(r1, 8, p01);
            tr.set_ef(r1, 11, p23);
            tr.set_ef(r1, 14, p0123);
            tr.set_ef(r1, 25, acc_w0);
            tr.set_ef(r1, 29, whir_claim);

            let p45 = eq_factor(u_sq[4], z1[4]).mul(eq_factor(u_sq[5], z1[5]));
            let p67 = eq_factor(u_sq[6], z1[6]).mul(eq_factor(u_sq[7], z1[7]));
            let eq_u_z1 = p0123.mul(p45).mul(p67);
            tr.set_slice(r2, 0, &u_sq);
            tr.set_ef(r2, 8, p45);
            tr.set_ef(r2, 11, p67);
            tr.set_ef(r2, 14, p0123);
            tr.set_ef(r2, 17, eq_u_z1);
            tr.set_ef(r2, 25, acc_w0);
            tr.set_ef(r2, 29, whir_claim);

            acc_w0 = acc_w0.mul(ch.gamma_0).add(eq_u_z1);
            tr.set_ef(r3, 25, acc_w0);
            tr.set_ef(r3, 29, whir_claim);
        }
        debug_assert_eq!(acc_w0.mul(ch.gamma_0.square()), ch.sum_w0);
        tr.set_ef(ROW_TERMINAL, 25, acc_w0);
        tr.set_ef(ROW_TERMINAL, 29, whir_claim);
    }
}

// ===================================================================== Public Outer Trace Builder

/// Build the complete `8,192 x 64` outer recursive verifier trace from a verified inner proof!
pub fn build_outer_trace(
    proof: &InnerProof,
    vt: &InnerVerificationTrace,
    prog: &Program,
    pub_in: &PublicInputs,
    cfg: InnerWhirConfig,
) -> OuterTrace {
    let mut tr = OuterTrace::new();

    // 1. Blocks 0..17 (17 blocks): Tree 0 queries j = 22..6 (off 0..121) + Tree 1 queries j = 0..16 (off 122..254)
    let mut acc_s0 = EF::ZERO;
    for b in 0..BLK_T01_COUNT {
        let blk_base = (BLK_T01_START + b) * 256;
        let j0 = Q0_IN - 1 - b; // 22 down to 6
        acc_s0 = write_tree0_query(&mut tr, blk_base, j0, vt, acc_s0);
        write_tree1_query(&mut tr, blk_base + 122, b, vt, acc_s0);
        // Row off = 255: pad carrying acc_s0 to next block!
        tr.set_ef(blk_base + 255, 25, acc_s0);
    }

    // 2. Blocks 17..20 (3 blocks): remaining 6 Tree 0 queries j = 5..0 (2 per block: off 0..121 and 128..249)
    for k in 0..BLK_T00_COUNT {
        let blk_base = (BLK_T00_START + k) * 256;
        let j_a = 5 - 2 * k;
        let j_b = 4 - 2 * k;
        acc_s0 = write_tree0_query(&mut tr, blk_base, j_a, vt, acc_s0);
        for pad_off in 122..128 {
            tr.set_ef(blk_base + pad_off, 25, acc_s0);
        }
        acc_s0 = write_tree0_query(&mut tr, blk_base + 128, j_b, vt, acc_s0);
        for pad_off in 250..256 {
            tr.set_ef(blk_base + pad_off, 25, acc_s0);
        }
    }
    assert_eq!(
        acc_s0.mul(vt.inner_chal.gamma_0.square()),
        vt.inner_chal.sum_s0,
        "Tree 0 acc_s0 * gamma_0^2 != sum_s0!"
    );

    // 3. Evaluate inner MiniVM AIR directly in single EF (bound via INNER_CHAL col_eval[32] & next_eval[11]!)
    let air_eval = crate::minivm::eval_minivm_air(
        &vt.inner_chal.r_zc,
        &vt.inner_chal.col_eval,
        &vt.inner_chal.next_eval,
        prog,
        &pub_in.state_in,
        &pub_in.state_out,
        vt.inner_chal.alpha_air,
    );
    assert_eq!(air_eval, vt.air_eval, "eval_minivm_air != vt.air_eval!");

    // 4. Blocks 28..32 (4 blocks): Full 57-perm Transcript + 11 PoWs + 40 q0/q1 + eval_shift_t + sum_w0 + eval_w0 + terminal
    write_pass1_and_tail(&mut tr, proof, vt, pub_in, cfg, air_eval);

    // 5. Fill deterministic un-gated deg-7 S-boxes on all non-perm rows!
    fill_all_ungated_sboxes(&mut tr);
    tr.used_rows = ROW_USED_END;
    tr
}

// ===================================================================== Public Outer AIR Evaluator (CashVM CODE_AIR 1-to-1!)

/// Precomputed public constants for `eval_outer_air_precomp` (built ONCE per Zerocheck proof/verify!).
#[derive(Clone)]
pub struct OuterAirPrecomp {
    pub ch: InnerChal,
    pub outer_pub: OuterPubInputs,
    pub header: [F; 10],
    pub stmt: [F; 20],
    pub gamma_0: E3,
    pub gamma_0_sq: E3,
    pub sum_s0: E3,
    pub sum_w0: E3,
    pub alphas0: [E3; K0_IN],
    pub alphas1: [E3; K1_IN],
    pub alphas_fin: [E3; M_FINAL_IN],
    pub mc: MiniVmPublicCoeffs,
    pub tab_y0: [[F; 4]; 9],
    pub tab_u18: [[F; 4]; 9],
    pub tab_y1: [[F; 4]; 9],
    pub t_shift_pub: E3,
    pub w0_pub: E3,
    pub w_ood_pub: E3,
    pub f_fin_pub: E3,
    pub air_eval_pub: E3,
    pub sig_col_pub: E3,
    pub sig_next_pub: E3,
    pub sum_w0_pub: E3,
    pub cl_expected_pub: E3,
}

impl OuterAirPrecomp {
    pub fn new(outer_pub: &OuterPubInputs, inner_chal_elems: &[F; INNER_CHAL_ELEMS]) -> Self {
        let mut bytes = Vec::with_capacity(INNER_CHAL_ELEMS * 8);
        for x in inner_chal_elems {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
        let ch = InnerChal::from_bytes(&bytes).expect("OuterAirPrecomp: invalid INNER_CHAL");
        let gamma_0 = E3::from_inner_ef(ch.gamma_0);
        let gamma_0_sq = gamma_0.square();
        let sum_s0 = E3::from_inner_ef(ch.sum_s0);
        let sum_w0 = E3::from_inner_ef(ch.sum_w0);
        let alphas0: [E3; K0_IN] = std::array::from_fn(|i| E3::from_inner_ef(ch.alphas_0[i]));
        let alphas1: [E3; K1_IN] = std::array::from_fn(|i| E3::from_inner_ef(ch.alphas_1[i]));
        let alphas_fin: [E3; M_FINAL_IN] = std::array::from_fn(|i| E3::from_inner_ef(ch.alphas_fin[i]));
        let mc = precompute_minivm_coeffs(&ch);
        let tab_y0 = limb_pow_tables(F::two_adic_generator(LOG_N0_IN).inv());
        let tab_u18 = limb_pow_tables(F::two_adic_generator(TREE0_H));
        let tab_y1 = limb_pow_tables(F::two_adic_generator(LOG_N1_IN).inv());
        let t_shift_pub = E3::from_inner_ef(crate::minivm::eval_shift_t(&ch.r_zc, &ch.r_sh));
        let mut z_full_ef = [EF::ZERO; M0_IN];
        z_full_ef[0..K0_IN].copy_from_slice(&ch.alphas_0);
        z_full_ef[K0_IN..K0_IN + K1_IN].copy_from_slice(&ch.alphas_1);
        z_full_ef[K0_IN + K1_IN..M0_IN].copy_from_slice(&ch.alphas_fin);
        let w0_pub = E3::from_inner_ef(eval_w0_minivm(
            &z_full_ef,
            &ch.r_zc,
            &ch.r_sh,
            ch.gamma_col,
            ch.beta_sh,
            ch.eta,
        ));
        let w_ood_pub = E3::from_inner_ef(
            ch.gamma_0.mul(eval_eq(&pow_vec_ef(ch.ood_z1, M1_IN), &z_full_ef[K0_IN..M0_IN])),
        );
        let f_fin_pub = E3::from_inner_ef(eval_mono_mle(&ch.a_final_in, &ch.alphas_fin));
        let air_eval_pub = E3::from_inner_ef(crate::minivm::eval_minivm_air(
            &ch.r_zc,
            &ch.col_eval,
            &ch.next_eval,
            &outer_pub.prog,
            &outer_pub.pub_in.state_in,
            &outer_pub.pub_in.state_out,
            ch.alpha_air,
        ));
        let mut gp_cur = EF::ONE;
        let mut sig_col_ef = EF::ZERO;
        for c in 0..IN_N_COLS {
            sig_col_ef = sig_col_ef.add(gp_cur.mul(ch.col_eval[c]));
            gp_cur = gp_cur.mul(ch.gamma_col);
        }
        let mut bp_cur = EF::ONE;
        let mut sig_next_ef = EF::ZERO;
        for j in 0..IN_N_NEXT {
            sig_next_ef = sig_next_ef.add(bp_cur.mul(ch.next_eval[j]));
            bp_cur = bp_cur.mul(ch.beta_sh);
        }
        let sig_col_pub = E3::from_inner_ef(sig_col_ef);
        let sig_next_pub = E3::from_inner_ef(sig_next_ef);
        let sum_w0_pub = sum_w0;
        let cl_expected_pub = f_fin_pub.mul(w0_pub.add(w_ood_pub).add(sum_w0));
        Self {
            header: outer_pub.inner_cfg.header_elems(),
            stmt: statement_elems(&outer_pub.pub_in),
            ch,
            outer_pub: outer_pub.clone(),
            gamma_0,
            gamma_0_sq,
            sum_s0,
            sum_w0,
            alphas0,
            alphas1,
            alphas_fin,
            mc,
            tab_y0,
            tab_u18,
            tab_y1,
            t_shift_pub,
            w0_pub,
            w_ood_pub,
            f_fin_pub,
            air_eval_pub,
            sig_col_pub,
            sig_next_pub,
            sum_w0_pub,
            cl_expected_pub,
        }
    }
}

struct AirAcc {
    val: EF,
    alpha: EF,
    count: usize,
}

impl AirAcc {
    #[inline(never)]
    fn push(&mut self, c: EF) {
        self.val = self.val.mul(self.alpha).add(c);
        self.count += 1;
    }
    #[inline(never)]
    fn push_e3(&mut self, sel: EF, diff: E3) {
        self.push(sel.mul(diff.0[0]));
        self.push(sel.mul(diff.0[1]));
        self.push(sel.mul(diff.0[2]));
    }
}

pub const OUTER_AIR_PART_A0_COUNT: usize = 63;
pub const OUTER_AIR_PART_A1A_COUNT: usize = 79;
pub const OUTER_AIR_PART_A1B_COUNT: usize = 58;
pub const OUTER_AIR_PART_B0A_COUNT: usize = 67;
pub const OUTER_AIR_PART_B0B_COUNT: usize = 35;
pub const OUTER_AIR_PART_B1_COUNT: usize = 51;
pub const OUTER_AIR_TOTAL_COUNT: usize =
    OUTER_AIR_PART_A0_COUNT
        + OUTER_AIR_PART_A1A_COUNT
        + OUTER_AIR_PART_A1B_COUNT
        + OUTER_AIR_PART_B0A_COUNT
        + OUTER_AIR_PART_B0B_COUNT
        + OUTER_AIR_PART_B1_COUNT;

struct AirCtx<'a> {
    cur: &'a [EF; OUTER_N_COLS],
    next: &'a [EF; OUTER_N_NEXT],
    eq5: &'a [EF; 32],
    eq8: &'a [EF; 256],
    b_t01: EF,
    b_t00: EF,
    me_full: [EF; T],
    raw_in: [EF; T],
    d_me: [EF; 15],
    d_cur: [EF; 15],
    p: &'a OuterAirPrecomp,
}

impl<'a> AirCtx<'a> {
    #[inline]
    fn at(&self, row: usize) -> EF {
        self.eq5[row >> 8].mul(self.eq8[row & 255])
    }
    #[inline]
    fn sel_t0_off(&self, off: usize) -> EF {
        self.b_t01.mul(self.eq8[off]).add(self.b_t00.mul(self.eq8[off].add(self.eq8[128 + off])))
    }
}

/// Part A0 (`63` constraints): Sec 1 (Poseidon2 S-boxes + internal linear transitions).
/// Uses ONLY `r_row`, `cur`, `next` (ZERO `INNER_CHAL`, ZERO `raw_in`/`d_me`/`d_cur`)!
#[inline(never)]
fn eval_part_a0(ctx: &AirCtx<'_>, ca: &mut AirAcc) {
    let (cur, next, eq5, eq8) = (ctx.cur, ctx.next, ctx.eq5, ctx.eq8);
    let (b_t01, b_t00, me_full) = (ctx.b_t01, ctx.b_t00, &ctx.me_full);

    // --- Sec 1: Poseidon2 S-boxes (31 un-gated pushes) + internal linear transitions (32 pushes) ---
    let ps = eval_perm_selectors(eq5, eq8);
    for i in 0..T {
        let mut rc_i = EF::ZERO;
        for r in 0..8 {
            rc_i = rc_i.add(ps.full[r].scale(rc_full_table(r)[i]));
        }
        ca.push(cur[32 + i].sub(sbox7_ef(cur[i].add(rc_i))));
    }
    let mut st_part: [EF; T] = cur[0..T].try_into().unwrap();
    for k in 0..11 {
        let rc_p = ps.part[0].scale(RC_INT[k]).add(ps.part[1].scale(RC_INT[11 + k]));
        ca.push(cur[52 + k].sub(sbox7_ef(st_part[0].add(rc_p))));
        st_part[0] = cur[52 + k];
        apply_mi_ef(&mut st_part);
    }
    let is_full_mid = ps.full[0]
        .add(ps.full[1])
        .add(ps.full[2])
        .add(ps.full[3])
        .add(ps.full[4])
        .add(ps.full[5])
        .add(ps.full[6]);
    let is_part_any = ps.part[0].add(ps.part[1]);
    let is_perm_mid = is_full_mid.add(is_part_any);
    for i in 0..T {
        ca.push(
            is_perm_mid
                .mul(next[i])
                .sub(is_full_mid.mul(me_full[i]))
                .sub(is_part_any.mul(st_part[i])),
        );
    }
    for c in 20..29 {
        ca.push(is_perm_mid.mul(next[c].sub(cur[c])));
    }
    let mut lo_pre_mk_t01 = EF::ZERO;
    for &o in T0_MERKLE_LOAD_OFFS.iter().chain(T1_MERKLE_LOAD_OFFS.iter()) {
        lo_pre_mk_t01 = lo_pre_mk_t01.add(eq8[o - 1]);
    }
    let mut lo_pre_mk_t00 = EF::ZERO;
    for &base in &[0usize, 128usize] {
        for &o in &T0_MERKLE_LOAD_OFFS {
            lo_pre_mk_t00 = lo_pre_mk_t00.add(eq8[base + o - 1]);
        }
    }
    let is_pre_mk_f7 = b_t01.mul(lo_pre_mk_t01).add(b_t00.mul(lo_pre_mk_t00));
    let pres_29_32 = is_perm_mid.sub(is_pre_mk_f7);
    for c in 29..32 {
        ca.push(pres_29_32.mul(next[c].sub(cur[c])));
    }
}

/// Part A1a (`79` constraints): T0_START / T1_START_0 / T1_START_1 + `ROW_SUM_W0` (`23` queries -> `sum_w0`!)
#[inline(never)]
fn eval_part_a1a(ctx: &AirCtx<'_>, ca: &mut AirAcc) {
    let (cur, next, eq5, eq8, b_t01, ch) = (ctx.cur, ctx.next, ctx.eq5, ctx.eq8, ctx.b_t01, &ctx.p.ch);
    let (tab_y0, tab_u18, tab_y1) = (&ctx.p.tab_y0, &ctx.p.tab_u18, &ctx.p.tab_y1);
    let (gamma_0, gamma_0_sq, sum_w0) = (ctx.p.gamma_0, ctx.p.gamma_0_sq, ctx.p.sum_w0);
    let at = |r: usize| ctx.at(r);
    let sel_t0_off = |o: usize| ctx.sel_t0_off(o);

    let s_t0_0 = sel_t0_off(0);
    let s_t1_0 = b_t01.mul(eq8[122]);
    let mut s_sw0 = EF::ZERO;
    let mut s_sw1 = EF::ZERO;
    let mut s_sw2 = EF::ZERO;
    let mut s_sw3 = EF::ZERO;
    let mut sel_t01_idx_val = EF::ZERO;
    for b in 0..BLK_T01_COUNT {
        let j0 = Q0_IN - 1 - b;
        let eb = eq5[BLK_T01_START + b];
        sel_t01_idx_val = sel_t01_idx_val
            .add(eb.mul(eq8[0]).scale(F(ch.q0_idx[j0] as u64)))
            .add(eb.mul(eq8[122]).scale(F(ch.q1_idx[b] as u64)));
    }
    for k in 0..BLK_T00_COUNT {
        let j_a = 5 - 2 * k;
        let j_b = 4 - 2 * k;
        let bk = eq5[BLK_T00_START + k];
        sel_t01_idx_val = sel_t01_idx_val
            .add(bk.mul(eq8[0]).scale(F(ch.q0_idx[j_a] as u64)))
            .add(bk.mul(eq8[128]).scale(F(ch.q0_idx[j_b] as u64)));
    }
    for step in 0..Q0_IN {
        let r0 = ROW_SUM_W0 + 4 * step;
        let sr0 = at(r0);
        s_sw0 = s_sw0.add(sr0);
        s_sw1 = s_sw1.add(at(r0 + 1));
        s_sw2 = s_sw2.add(at(r0 + 2));
        s_sw3 = s_sw3.add(at(r0 + 3));
        sel_t01_idx_val = sel_t01_idx_val.add(sr0.scale(F(ch.q0_idx[Q0_IN - 1 - step] as u64)));
    }
    let s_u18 = s_t1_0.add(s_sw0);
    let s_st01 = s_t0_0.add(s_u18);

    let mut d2_arr = [EF::ZERO; 9];
    let mut d3_arr = [EF::ZERO; 9];
    let mut idx_recomp = EF::ZERO;
    let mut p4 = F::ONE;
    for k in 0..9 {
        let dk = cur[k];
        let d2 = dk.square();
        let d3 = d2.mul(dk);
        let d4 = d2.square();
        d2_arr[k] = d2;
        d3_arr[k] = d3;
        let q4 = d4.sub(d3.scale(F(6))).add(d2.scale(F(11))).sub(dk.scale(F(6)));
        ca.push(s_st01.mul(q4));
        idx_recomp = idx_recomp.add(dk.scale(p4));
        p4 = p4.mul(F(4));
    }
    ca.push(s_st01.mul(idx_recomp).sub(sel_t01_idx_val));

    let mut prev_y0 = mux4_2bit_const_mono(cur[0], d2_arr[0], d3_arr[0], tab_y0[0]);
    let mut prev_u18 = mux4_2bit_const_mono(cur[0], d2_arr[0], d3_arr[0], tab_u18[0]);
    let mut prev_y1 = mux4_2bit_const_mono(cur[0], d2_arr[0], d3_arr[0], tab_y1[0]);
    for k in 1..9 {
        let fy0 = mux4_2bit_const_mono(cur[k], d2_arr[k], d3_arr[k], tab_y0[k]);
        let fu18 = mux4_2bit_const_mono(cur[k], d2_arr[k], d3_arr[k], tab_u18[k]);
        let fy1 = mux4_2bit_const_mono(cur[k], d2_arr[k], d3_arr[k], tab_y1[k]);
        let c_mid = cur[8 + k];
        let c_y1 = cur[16 + k];
        ca.push(
            s_st01
                .mul(c_mid)
                .sub(s_t0_0.mul(prev_y0.mul(fy0)))
                .sub(s_u18.mul(prev_u18.mul(fu18))),
        );
        ca.push(s_t1_0.mul(c_y1.sub(prev_y1.mul(fy1))));
        prev_y0 = c_mid;
        prev_u18 = c_mid;
        prev_y1 = c_y1;
    }

    let s_t1_1 = b_t01.mul(eq8[123]);
    let u = cur[0];
    ca.push(s_t1_1.mul(cur[2].sub(u.square())));
    for k in 3..16 {
        ca.push(s_t1_1.mul(cur[k].sub(cur[k - 1].mul(u))));
    }
    let s_y12 = s_t0_0.add(s_t1_1);
    ca.push(s_t1_1.mul(cur[16].sub(cur[1].square())));
    ca.push(s_y12.mul(cur[17].sub(cur[16].square())));
    ca.push(s_y12.mul(cur[18].sub(cur[17].square())));
    ca.push(s_t0_0.mul(cur[19].sub(cur[18].square())));
    ca.push(s_t0_0.mul(cur[20].sub(cur[19].square())));

    let s_rt0 = sel_t0_off(121);
    let s_rt1 = b_t01.mul(eq8[254]);
    ca.push(s_t1_0.add(s_rt0).add(s_rt1).mul(cur[28]).sub(s_t1_0.mul(idx_recomp)));

    // --- ROW_SUM_W0 (33 pushes: 3 boundary/terminal + 7 squarings + 9 eq products + 14 next transitions) ---
    let s_sw_first = at(ROW_SUM_W0);
    let s_sw_term = at(ROW_TERMINAL);
    let sw_fin_diff = E3::from_slice(&cur[25..28]).mul(gamma_0_sq).sub(sum_w0);
    for c in 0..3 {
        ca.push(s_sw_first.mul(cur[25 + c]).add(s_sw_term.mul(sw_fin_diff.0[c])));
    }
    for k in 1..8 {
        ca.push(s_sw1.mul(cur[k].sub(cur[k - 1].square())));
    }
    let mut z1 = [E3::ZERO; M1_IN];
    for i in 0..K1_IN {
        z1[i] = ctx.p.alphas1[i];
    }
    for i in 0..M_FINAL_IN {
        z1[K1_IN + i] = ctx.p.alphas_fin[i];
    }
    let eq_f = |u_ef: EF, z: E3| -> E3 {
        let ue = E3::from_outer_base(u_ef);
        ue.mul(z).add(E3::ONE.sub(ue).mul(E3::ONE.sub(z)))
    };
    let p01_rhs = eq_f(cur[0], z1[0]).mul(eq_f(cur[1], z1[1]));
    let p23_rhs = eq_f(cur[2], z1[2]).mul(eq_f(cur[3], z1[3]));
    let p45_rhs = eq_f(cur[4], z1[4]).mul(eq_f(cur[5], z1[5]));
    let p67_rhs = eq_f(cur[6], z1[6]).mul(eq_f(cur[7], z1[7]));
    let c8 = E3::from_slice(&cur[8..11]);
    let c11 = E3::from_slice(&cur[11..14]);
    let c14 = E3::from_slice(&cur[14..17]);
    let c17 = E3::from_slice(&cur[17..20]);
    let d_p01 = c8.sub(p01_rhs);
    let d_p45 = c8.sub(p45_rhs);
    let d_p23 = c11.sub(p23_rhs);
    let d_p67 = c11.sub(p67_rhs);
    let c8_c11 = c8.mul(c11);
    let d_p0123 = c14.sub(c8_c11);
    let d_eq = c17.sub(c14.mul(c8_c11));
    for c in 0..3 {
        ca.push(s_sw1.mul(d_p01.0[c]).add(s_sw2.mul(d_p45.0[c])));
    }
    for c in 0..3 {
        ca.push(s_sw1.mul(d_p23.0[c]).add(s_sw2.mul(d_p67.0[c])));
    }
    for c in 0..3 {
        ca.push(s_sw1.mul(d_p0123.0[c]).add(s_sw2.mul(d_eq.0[c])));
    }
    // 14 next transitions for ROW_SUM_W0
    ca.push(s_sw0.add(s_sw1).mul(next[0]).sub(s_sw0.mul(cur[16])).sub(s_sw1.mul(cur[0])));
    for k in 1..8 {
        ca.push(s_sw1.mul(next[k].sub(cur[k])));
    }
    for c in 0..3 {
        ca.push(s_sw1.mul(next[14 + c].sub(cur[14 + c])));
    }
    let acc_sw_next = E3::from_slice(&cur[25..28]).mul(gamma_0).add(c17);
    let s_sw_pres = s_sw0.add(s_sw1).add(s_sw3);
    let s_sw_all = s_sw_pres.add(s_sw2);
    for c in 0..3 {
        ca.push(
            s_sw_all
                .mul(next[25 + c])
                .sub(s_sw_pres.mul(cur[25 + c]))
                .sub(s_sw2.mul(acc_sw_next.0[c])),
        );
    }
}

/// Part A1b (`58` constraints): Tree 0/1 fold + Merkle checks + 48 flushes (ZERO Q4/MUX4/tab tables!)
#[inline(never)]
fn eval_part_a1b(ctx: &AirCtx<'_>, ca: &mut AirAcc) {
    let (cur, next, eq8) = (ctx.cur, ctx.next, ctx.eq8);
    let (b_t01, b_t00, me_full, raw_in, d_me, d_cur) =
        (ctx.b_t01, ctx.b_t00, &ctx.me_full, &ctx.raw_in, &ctx.d_me, &ctx.d_cur);
    let ch = &ctx.p.ch;
    let (gamma_0, gamma_0_sq, sum_s0) = (ctx.p.gamma_0, ctx.p.gamma_0_sq, ctx.p.sum_s0);
    let (alphas0, alphas1) = (&ctx.p.alphas0, &ctx.p.alphas1);
    let at = |r: usize| ctx.at(r);
    let sel_t0_off = |o: usize| ctx.sel_t0_off(o);

    let mut n_sel = [EF::ZERO; OUTER_N_NEXT];
    let mut n_rhs = [EF::ZERO; OUTER_N_NEXT];
    let mut cap_cur_sel = EF::ZERO;
    let mut cap_me_sel = EF::ZERO;
    let mut dme_zero_sel = [EF::ZERO; 15];

    let s_t0_0 = sel_t0_off(0);
    let s_t1_0 = b_t01.mul(eq8[122]);
    let s_st01 = s_t0_0.add(s_t1_0);
    let mut idx_recomp = EF::ZERO;
    let mut p4 = F::ONE;
    for k in 0..9 {
        idx_recomp = idx_recomp.add(cur[k].scale(p4));
        p4 = p4.mul(F(4));
    }
    n_sel[28] = n_sel[28].add(s_st01);
    n_rhs[28] = n_rhs[28].add(s_st01.mul(idx_recomp));

    // T0_START next updates
    for j in 0..5 {
        n_sel[20 + j] = n_sel[20 + j].add(s_t0_0);
        n_rhs[20 + j] = n_rhs[20 + j].add(s_t0_0.mul(cur[16 + j]));
    }
    let acc_mul_g0 = E3::from_slice(&cur[25..28]).mul(gamma_0);
    for c in 0..3 {
        n_sel[25 + c] = n_sel[25 + c].add(s_t0_0);
        n_rhs[25 + c] = n_rhs[25 + c].add(s_t0_0.mul(acc_mul_g0.0[c]));
    }
    for i in 0..T {
        n_sel[i] = n_sel[i].add(s_t0_0);
    }
    n_rhs[15] = n_rhs[15].add(s_t0_0.scale(DOMAIN_LEAF));
    n_rhs[16] = n_rhs[16].add(s_t0_0.scale(F(34)));

    // T1_START_0 next updates
    n_sel[0] = n_sel[0].add(s_t1_0);
    n_rhs[0] = n_rhs[0].add(s_t1_0.mul(cur[16]));
    n_sel[1] = n_sel[1].add(s_t1_0);
    n_rhs[1] = n_rhs[1].add(s_t1_0.mul(cur[24]));
    for c in 25..28 {
        n_sel[c] = n_sel[c].add(s_t1_0);
        n_rhs[c] = n_rhs[c].add(s_t1_0.mul(cur[c]));
    }

    // T1_START_1 af_eval & next updates
    let s_t1_1 = b_t01.mul(eq8[123]);
    let u = cur[0];
    let mut af_eval = E3::from_inner_ef(ch.a_final_in[0])
        .add(E3::from_inner_ef(ch.a_final_in[1]).scale_ef(u));
    for k in 2..FINAL_LEN_IN {
        af_eval = af_eval.add(E3::from_inner_ef(ch.a_final_in[k]).scale_ef(cur[k]));
    }
    for c in 0..3 {
        n_sel[29 + c] = n_sel[29 + c].add(s_t1_1);
        n_rhs[29 + c] = n_rhs[29 + c].sub(s_t1_1.mul(af_eval.0[c]));
    }
    n_sel[20] = n_sel[20].add(s_t1_1);
    n_rhs[20] = n_rhs[20].add(s_t1_1.mul(cur[1]));
    for j in 0..3 {
        n_sel[21 + j] = n_sel[21 + j].add(s_t1_1);
        n_rhs[21 + j] = n_rhs[21 + j].add(s_t1_1.mul(cur[16 + j]));
    }
    for i in 0..T {
        n_sel[i] = n_sel[i].add(s_t1_1);
    }
    n_rhs[15] = n_rhs[15].add(s_t1_1.scale(DOMAIN_LEAF));
    n_rhs[16] = n_rhs[16].add(s_t1_1.scale(F(50)));
    for c in 25..29 {
        n_sel[c] = n_sel[c].add(s_t1_1);
        n_rhs[c] = n_rhs[c].add(s_t1_1.mul(cur[c]));
    }

    // --- Sec 2b: T0_LEAF_0/1/2 merged 32-element linear fold ---
    {
        let y5 = [cur[20], cur[21], cur[22], cur[23], cur[24]];
        let s0 = sel_t0_off(1);
        let s1 = sel_t0_off(11);
        let s2 = sel_t0_off(21);
        let s01 = s0.add(s1);
        let s012 = s01.add(s2);
        cap_cur_sel = cap_cur_sel.add(s0);
        cap_me_sel = cap_me_sel.add(s1).add(s2);
        for i in 4..15 {
            dme_zero_sel[i] = dme_zero_sel[i].add(s2);
        }
        let fold_t0 = fold_t0_merged_e3(s0, s1, s2, d_cur, d_me, &y5, alphas0);
        for c in 0..3 {
            n_sel[25 + c] = n_sel[25 + c].add(s012);
            n_rhs[25 + c] = n_rhs[25 + c].add(s012.mul(cur[25 + c])).add(fold_t0.0[c]);
        }
        for c in 20..25 {
            n_sel[c] = n_sel[c].add(s012);
            n_rhs[c] = n_rhs[c].add(s01.mul(cur[c]));
        }
        n_sel[28] = n_sel[28].add(s012);
        n_rhs[28] = n_rhs[28].add(s012.mul(cur[28]));
    }

    // --- Sec 3c: T1_LEAF_0/1/2/3 merged 16-element linear fold ---
    {
        let y4 = [cur[20], cur[21], cur[22], cur[23]];
        let s0 = b_t01.mul(eq8[124]);
        let s1 = b_t01.mul(eq8[134]);
        let s2 = b_t01.mul(eq8[144]);
        let s3 = b_t01.mul(eq8[154]);
        let s012 = s0.add(s1).add(s2);
        let s0123 = s012.add(s3);
        cap_cur_sel = cap_cur_sel.add(s0);
        cap_me_sel = cap_me_sel.add(s1).add(s2).add(s3);
        for i in 5..15 {
            dme_zero_sel[i] = dme_zero_sel[i].add(s3);
        }
        let fold_t1 = fold_t1_merged_e3(s0, s1, s2, s3, d_cur, d_me, &y4, alphas1);
        let cur_w = s012.sub(s3);
        for c in 0..3 {
            n_sel[29 + c] = n_sel[29 + c].add(s012);
            n_rhs[29 + c] = n_rhs[29 + c].add(cur_w.mul(cur[29 + c])).add(fold_t1.0[c]);
        }
        for c in 20..24 {
            n_sel[c] = n_sel[c].add(s0123);
            n_rhs[c] = n_rhs[c].add(s012.mul(cur[c]));
        }
        n_sel[24] = n_sel[24].add(s3);
        for c in 25..29 {
            n_sel[c] = n_sel[c].add(s0123);
            n_rhs[c] = n_rhs[c].add(s0123.mul(cur[c]));
        }
    }

    // --- Sec 2c (T0_ROOT, T0_DONE, s_pad) + Sec 3d (T1_ROOT) + Sec 4 (Merkle) ---
    {
        let s_rt0 = sel_t0_off(121);
        let s_rt1 = b_t01.mul(eq8[254]);
        let mut lo_mk_t01 = EF::ZERO;
        for &o in T0_MERKLE_LOAD_OFFS.iter().chain(T1_MERKLE_LOAD_OFFS.iter()) {
            lo_mk_t01 = lo_mk_t01.add(eq8[o]);
        }
        let mut lo_mk_t00 = EF::ZERO;
        for &base in &[0usize, 128usize] {
            for &o in &T0_MERKLE_LOAD_OFFS {
                lo_mk_t00 = lo_mk_t00.add(eq8[base + o]);
            }
        }
        let s_mk = b_t01.mul(lo_mk_t01).add(b_t00.mul(lo_mk_t00));

        // Merged Row 0 acc_s0 == 0 and T0_DONE acc_s0 * gamma_0^2 == sum_s0
        let s_row0 = at(0);
        let s_t0_done = at((BLK_T00_START + 2) * 256 + 249);
        let acc_fin_diff = E3::from_slice(&cur[25..28]).mul(gamma_0_sq).sub(sum_s0);
        for c in 0..3 {
            ca.push(s_row0.mul(cur[25 + c]).add(s_t0_done.mul(acc_fin_diff.0[c])));
        }

        // Merkle b0, b1 boolean + idx_rem/4 update + merged T0_ROOT/T1_ROOT/Merkle parent checks
        let b0 = cur[29];
        let b1 = cur[30];
        ca.push(s_mk.mul(b0.mul(b0.sub(EF::ONE))));
        ca.push(s_mk.mul(b1.mul(b1.sub(EF::ONE))));
        let inv4 = F(4).inv();
        n_sel[28] = n_sel[28].add(s_mk);
        n_rhs[28] = n_rhs[28].add(s_mk.mul(cur[28].sub(b0).sub(b1.add(b1)).scale(inv4)));

        let m11 = b0.mul(b1);
        let m10 = b0.sub(m11);
        let m01 = b1.sub(m11);
        let m00 = EF::ONE.sub(b0).sub(m01);
        let s_rt_all = s_rt0.add(s_rt1).add(s_mk);
        for i in 0..5 {
            let chosen_i = m00
                .mul(raw_in[i])
                .add(m10.mul(raw_in[5 + i]))
                .add(m01.mul(raw_in[10 + i]))
                .add(m11.mul(raw_in[15 + i]));
            let parent_i = me_full[i].add(cur[20 + i]);
            ca.push(
                s_rt_all
                    .mul(parent_i)
                    .sub(s_rt0.scale(ch.rt0_in[i]))
                    .sub(s_rt1.scale(ch.rt1_in[i]))
                    .sub(s_mk.mul(chosen_i)),
            );
            n_sel[20 + i] = n_sel[20 + i].add(s_mk);
            n_rhs[20 + i] = n_rhs[20 + i].add(s_mk.mul(raw_in[i]));
        }

        // Preserve acc_s0 across T0_ROOT, s_pad, T1_ROOT, s_mk
        let mut lo_pad_t00 = EF::ZERO;
        for o in 122..128 {
            lo_pad_t00 = lo_pad_t00.add(eq8[o]);
        }
        for o in 250..256 {
            lo_pad_t00 = lo_pad_t00.add(eq8[o]);
        }
        let s_pad = b_t01
            .mul(eq8[255])
            .add(b_t00.mul(lo_pad_t00))
            .sub(at((BLK_T00_START + 2) * 256 + 255));
        let s_acc_pres = s_rt0.add(s_pad).add(s_rt1).add(s_mk);
        for c in 25..28 {
            n_sel[c] = n_sel[c].add(s_acc_pres);
            n_rhs[c] = n_rhs[c].add(s_acc_pres.mul(cur[c]));
        }
    }

    // --- Flush Part A accumulators (32 + 5 + 11 = 48 pushes; total Part A = 135 pushes!) ---
    for i in 0..OUTER_N_NEXT {
        ca.push(n_sel[i].mul(next[i]).sub(n_rhs[i]));
    }
    let cap_all = cap_cur_sel.add(cap_me_sel);
    for i in 15..T {
        ca.push(cap_all.mul(raw_in[i]).sub(cap_cur_sel.mul(cur[i])).sub(cap_me_sel.mul(me_full[i])));
    }
    for i in 4..15 {
        ca.push(dme_zero_sel[i].mul(d_me[i]));
    }
}

/// Part B0 split (`67 + 35 = 102` constraints):
///   `ca_a` (Part B0a, `67` pushes): `s_tr_p0 cur[0..20]` (20) + `Sec 5 cap` (5) + `dme/dcur` (30) + `me` (12) — ZERO CRT!
///   `ca_b` (Part B0b, `35` pushes): `zc_term/sh_term` (3) + `Sec 7a CRT + 32 next` (32)!
#[inline(never)]
fn eval_part_b0_split(ctx: &AirCtx<'_>, ca_a: &mut AirAcc, ca_b: &mut AirAcc) {
    let (cur, next, me_full, raw_in, d_me, d_cur) =
        (ctx.cur, ctx.next, &ctx.me_full, &ctx.raw_in, &ctx.d_me, &ctx.d_cur);
    let (ch, header, stmt) = (&ctx.p.ch, &ctx.p.header, &ctx.p.stmt);
    let (gamma_0, sum_s0) = (ctx.p.gamma_0, ctx.p.sum_s0);
    let (alphas0, alphas1, alphas_fin) =
        (&ctx.p.alphas0, &ctx.p.alphas1, &ctx.p.alphas_fin);
    let (t_shift_pub, air_eval_pub, sig_col_pub, sig_next_pub) = (
        ctx.p.t_shift_pub,
        ctx.p.air_eval_pub,
        ctx.p.sig_col_pub,
        ctx.p.sig_next_pub,
    );
    let at = |r: usize| ctx.at(r);
    let s_tr_p0 = at(ROW_TR_BASE);
    let perm_exit = |prev_p: usize| -> EF { at(TR_PERM_ROW[prev_p] + 9) };
    let tr_absorb_row_p1 = |p: usize| -> usize {
        if p == 0 {
            ROW_TR_BASE
        } else if has_post_pow_or_qchk(p - 1) {
            TR_PERM_ROW[p] - 1
        } else {
            TR_PERM_ROW[p - 1] + 9
        }
    };

    let mut n_sel = [EF::ZERO; OUTER_N_NEXT];
    let mut n_rhs = [EF::ZERO; OUTER_N_NEXT];
    let mut dme_sel = [EF::ZERO; 15];
    let mut dme_rhs = [EF::ZERO; 15];
    let mut dcur_sel = [EF::ZERO; 15];
    let mut dcur_rhs = [EF::ZERO; 15];
    let mut me_sel = [EF::ZERO; 12];
    let mut me_rhs = [EF::ZERO; 12];

    // --- Sec 5: Pass 1 Transcript Init (cur[0..20]) + Capacity Preservation + Header/Squeeze ---
    for i in 0..T {
        let rhs_p0 = if i < 4 { s_tr_p0.scale(DOMAIN_FS_IN[i]) } else { EF::ZERO };
        ca_a.push(s_tr_p0.mul(cur[i]).sub(rhs_p0));
    }
    for i in 0..15 {
        dcur_sel[i] = dcur_sel[i].add(s_tr_p0);
    }
    let mut s_cap_me = EF::ZERO;
    let mut s_cap_cur = EF::ZERO;
    for p in 1..57 {
        if has_post_pow_or_qchk(p - 1) {
            s_cap_cur = s_cap_cur.add(at(TR_PERM_ROW[p] - 1));
        } else {
            s_cap_me = s_cap_me.add(at(TR_PERM_ROW[p - 1] + 9));
        }
    }
    let cap_all = s_cap_me.add(s_cap_cur).add(s_tr_p0);
    for i in 15..T {
        ca_a.push(cap_all.mul(raw_in[i]).sub(s_cap_cur.mul(cur[i])).sub(s_cap_me.mul(me_full[i])));
    }

    // Perm 1, 2, 3, 4, 5, ZC rounds, Perm 27 exit
    let s_p1 = perm_exit(0);
    for i in 0..10 {
        dme_sel[i] = dme_sel[i].add(s_p1);
        dme_rhs[i] = dme_rhs[i].add(s_p1.scale(header[i]));
    }
    for i in 0..5 {
        dme_sel[10 + i] = dme_sel[10 + i].add(s_p1);
        dme_rhs[10 + i] = dme_rhs[10 + i].add(s_p1.scale(stmt[i]));
    }
    let s_p2 = perm_exit(1);
    for i in 0..15 {
        dme_sel[i] = dme_sel[i].add(s_p2);
        dme_rhs[i] = dme_rhs[i].add(s_p2.scale(stmt[5 + i]));
    }
    let s_p3 = perm_exit(2);
    for i in 0..5 {
        dme_sel[i] = dme_sel[i].add(s_p3);
        dme_rhs[i] = dme_rhs[i].add(s_p3.scale(ch.rt0_in[i]));
    }
    for i in 8..15 {
        dme_sel[i] = dme_sel[i].add(s_p3);
    }
    let s_p4 = perm_exit(3);
    for c in 0..3 {
        me_sel[c] = me_sel[c].add(s_p4);
        me_rhs[c] = me_rhs[c].add(s_p4.scale(ch.alpha_air.0[c]));
    }
    for i in 0..15 {
        dme_sel[i] = dme_sel[i].add(s_p4);
    }
    let s_p5 = perm_exit(4);
    for c in 0..3 {
        me_sel[6 + c] = me_sel[6 + c].add(s_p5);
        me_rhs[6 + c] = me_rhs[6 + c].add(s_p5.scale(ch.rho_zc.0[c]));
    }
    let mut s_zcb_pad = EF::ZERO;
    for round in 0..IN_LOG_ROWS {
        s_zcb_pad = s_zcb_pad.add(perm_exit(5 + 2 * round));
        let s_ex = perm_exit(6 + 2 * round);
        for c in 0..3 {
            me_sel[c] = me_sel[c].add(s_ex);
            me_rhs[c] = me_rhs[c].add(s_ex.scale(ch.r_zc[round].0[c]));
        }
    }
    for i in 9..15 {
        dme_sel[i] = dme_sel[i].add(s_zcb_pad);
    }
    let s_p27_ex = perm_exit(27);
    for c in 0..3 {
        me_sel[c] = me_sel[c].add(s_p27_ex);
        me_rhs[c] = me_rhs[c].add(s_p27_ex.scale(ch.beta_sh.0[c]));
        me_sel[3 + c] = me_sel[3 + c].add(s_p27_ex);
        me_rhs[3 + c] = me_rhs[3 + c].add(s_p27_ex.scale(ch.rho_sh.0[c]));
    }

    // --- Sec 7a: Pass 1 Transcript ---
    {
        let rho_zc = E3::from_inner_ef(ch.rho_zc);
        let rho_sh = E3::from_inner_ef(ch.rho_sh);
        let eta = E3::from_inner_ef(ch.eta);
        let eta2 = eta.square();
        let eta3 = eta2.mul(eta);
        let eta4 = eta3.mul(eta);
        let eta5 = eta4.mul(eta);

        // Stride-16 copy rows l=10..15 for p=0..34 preserve carry cols[20..29] (eq/zc/wa/sh)!
        let mut s_copy_c20_29 = EF::ZERO;
        for p in 0..34 {
            for off in 10..16 {
                s_copy_c20_29 = s_copy_c20_29.add(at(TR_PERM_ROW[p] + off));
            }
        }
        let mut s_pres_eq = s_copy_c20_29;
        for p in 6..25 {
            s_pres_eq = s_pres_eq.add(at(TR_PERM_ROW[p - 1] + 9));
        }
        for c in 20..23 {
            n_sel[c] = n_sel[c].add(s_pres_eq);
            n_rhs[c] = n_rhs[c].add(s_pres_eq.mul(cur[c]));
        }
        let mut s_pres_zc = s_copy_c20_29.add(at(TR_PERM_ROW[3] + 9)).add(at(TR_PERM_ROW[25] + 9));
        for p in 19..25 {
            s_pres_zc = s_pres_zc.add(at(TR_PERM_ROW[p - 1] + 9));
        }
        for c in 23..26 {
            n_sel[c] = n_sel[c].add(s_pres_zc);
            n_rhs[c] = n_rhs[c].add(s_pres_zc.mul(cur[c]));
        }
        let mut s_pres_wa = s_copy_c20_29.add(at(TR_PERM_ROW[25] + 9));
        for p in 4..25 {
            s_pres_wa = s_pres_wa.add(at(TR_PERM_ROW[p - 1] + 9));
        }
        for p in 28..35 {
            s_pres_wa = s_pres_wa.add(at(TR_PERM_ROW[p - 1] + 9));
        }
        for c in 26..29 {
            n_sel[c] = n_sel[c].add(s_pres_wa);
            n_rhs[c] = n_rhs[c].add(s_pres_wa.mul(cur[c]));
        }

        // Perm 3 entry: zc_claim = rho_zc * h_zc, whir_acc = eta^2 * h_zc
        let s3 = at(TR_PERM_ROW[2] + 9);
        let h_zc = E3::from_slice(&d_me[5..8]);
        let r3_zc = rho_zc.mul(h_zc);
        let r3_wa = eta2.mul(h_zc);
        for c in 0..3 {
            n_sel[23 + c] = n_sel[23 + c].add(s3);
            n_rhs[23 + c] = n_rhs[23 + c].add(s3.mul(r3_zc.0[c]));
            n_sel[26 + c] = n_sel[26 + c].add(s3);
            n_rhs[26 + c] = n_rhs[26 + c].add(s3.mul(r3_wa.0[c]));
        }

        // Perm 4 entry: eq_acc = eval_eq(tau[0..4], r_zc[0..4])
        let s4 = at(TR_PERM_ROW[3] + 9);
        let tau04 = [
            E3::from_slice(&me_full[3..6]),
            E3::from_slice(&me_full[6..9]),
            E3::from_slice(&me_full[9..12]),
            E3::from_slice(&me_full[12..15]),
        ];
        let rzc04 = [
            E3::from_inner_ef(ch.r_zc[0]),
            E3::from_inner_ef(ch.r_zc[1]),
            E3::from_inner_ef(ch.r_zc[2]),
            E3::from_inner_ef(ch.r_zc[3]),
        ];
        let eq04 = eval_eq_e3(&tau04, &rzc04);
        for c in 0..3 {
            n_sel[20 + c] = n_sel[20 + c].add(s4);
            n_rhs[20 + c] = n_rhs[20 + c].add(s4.mul(eq04.0[c]));
        }

        // Perm 5 entry: eq_acc *= eval_eq(tau[4..6], r_zc[4..6])
        let s5 = at(TR_PERM_ROW[4] + 9);
        let tau46 = [E3::from_slice(&me_full[0..3]), E3::from_slice(&me_full[3..6])];
        let rzc46 = [E3::from_inner_ef(ch.r_zc[4]), E3::from_inner_ef(ch.r_zc[5])];
        let eq_full = E3::from_slice(&cur[20..23]).mul(eval_eq_e3(&tau46, &rzc46));
        for c in 0..3 {
            n_sel[20 + c] = n_sel[20 + c].add(s5);
            n_rhs[20 + c] = n_rhs[20 + c].add(s5.mul(eq_full.0[c]));
        }

        let zc_c = E3::from_slice(&cur[23..26]);
        let sh_c = E3::from_slice(&cur[20..23]);
        let wa_c = E3::from_slice(&cur[26..29]);
        let cl_c = E3::from_slice(&cur[29..32]);

        // 7 ZC rounds (Perms 5..18)
        for round in 0..IN_LOG_ROWS {
            let r = E3::from_inner_ef(ch.r_zc[round]);
            let mut rp = [E3::ONE; 9];
            for d in 1..9 {
                rp[d] = rp[d - 1].mul(r);
            }
            let sa = at(TR_PERM_ROW[4 + 2 * round] + 9);
            let sb = at(TR_PERM_ROW[5 + 2 * round] + 9);
            let upd_a = r
                .mul(zc_c)
                .add(E3::ONE.sub(r.add(r)).mul(E3::from_slice(&d_me[0..3])))
                .add(rp[2].sub(r).mul(E3::from_slice(&d_me[3..6])))
                .add(rp[3].sub(r).mul(E3::from_slice(&d_me[6..9])))
                .add(rp[4].sub(r).mul(E3::from_slice(&d_me[9..12])))
                .add(rp[5].sub(r).mul(E3::from_slice(&d_me[12..15])));
            let upd_b = zc_c
                .add(rp[6].sub(r).mul(E3::from_slice(&d_me[0..3])))
                .add(rp[7].sub(r).mul(E3::from_slice(&d_me[3..6])))
                .add(rp[8].sub(r).mul(E3::from_slice(&d_me[6..9])));
            let sab = sa.add(sb);
            for c in 0..3 {
                n_sel[23 + c] = n_sel[23 + c].add(sab);
                n_rhs[23 + c] = n_rhs[23 + c].add(sa.mul(upd_a.0[c])).add(sb.mul(upd_b.0[c]));
            }
        }

        // Perms 19..24: bind d_me[0..15] == ch.col_eval[5*(p-19) .. 5*(p-19)+5]!
        for p in 19..=24 {
            let sp = at(TR_PERM_ROW[p - 1] + 9);
            let base_c = (p - 19) * 5;
            for k in 0..5 {
                let v = ch.col_eval[base_c + k];
                for c in 0..3 {
                    dme_sel[3 * k + c] = dme_sel[3 * k + c].add(sp);
                    dme_rhs[3 * k + c] = dme_rhs[3 * k + c].add(sp.scale(v.0[c]));
                }
            }
        }

        // Perm 25 entry (exit 24): bind col_eval[30..32] + next_eval[0..3], jump whir_acc += sig_col_pub, zc_claim -= eq_acc * air_eval_pub!
        {
            let s25 = at(TR_PERM_ROW[24] + 9);
            let vals25 = [
                ch.col_eval[30],
                ch.col_eval[31],
                ch.next_eval[0],
                ch.next_eval[1],
                ch.next_eval[2],
            ];
            for k in 0..5 {
                for c in 0..3 {
                    dme_sel[3 * k + c] = dme_sel[3 * k + c].add(s25);
                    dme_rhs[3 * k + c] = dme_rhs[3 * k + c].add(s25.scale(vals25[k].0[c]));
                }
            }
            let wa_new = wa_c.add(sig_col_pub);
            let zc_rem = zc_c.sub(sh_c.mul(air_eval_pub));
            for c in 0..3 {
                n_sel[26 + c] = n_sel[26 + c].add(s25);
                n_rhs[26 + c] = n_rhs[26 + c].add(s25.mul(wa_new.0[c]));
                n_sel[23 + c] = n_sel[23 + c].add(s25);
                n_rhs[23 + c] = n_rhs[23 + c].add(s25.mul(zc_rem.0[c]));
            }
        }

        // Perm 26 entry (exit 25): bind next_eval[3..8]!
        {
            let s26 = at(TR_PERM_ROW[25] + 9);
            for k in 0..5 {
                let v = ch.next_eval[3 + k];
                for c in 0..3 {
                    dme_sel[3 * k + c] = dme_sel[3 * k + c].add(s26);
                    dme_rhs[3 * k + c] = dme_rhs[3 * k + c].add(s26.scale(v.0[c]));
                }
            }
        }

        // Perm 27 entry (exit 26) + Perm 35 entry (exit 34) — bind next_eval[8..11], jump sh_claim = sig_next_pub + rho_sh * h_sh, merged inner ZC & SH terminal checks!
        let s27 = at(TR_PERM_ROW[26] + 9);
        let zc_term_diff = {
            for k in 0..3 {
                let v = ch.next_eval[8 + k];
                for c in 0..3 {
                    dme_sel[3 * k + c] = dme_sel[3 * k + c].add(s27);
                    dme_rhs[3 * k + c] = dme_rhs[3 * k + c].add(s27.scale(v.0[c]));
                }
            }
            let v_g_zc = E3::from_slice(&d_me[9..12]);
            let h_sh = E3::from_slice(&d_me[12..15]);
            let sh_new = sig_next_pub.add(rho_sh.mul(h_sh));
            let wa_new = wa_c.add(eta3.mul(v_g_zc)).add(eta4.mul(h_sh));
            for c in 0..3 {
                n_sel[20 + c] = n_sel[20 + c].add(s27);
                n_rhs[20 + c] = n_rhs[20 + c].add(s27.mul(sh_new.0[c]));
                n_sel[26 + c] = n_sel[26 + c].add(s27);
                n_rhs[26 + c] = n_rhs[26 + c].add(s27.mul(wa_new.0[c]));
            }
            zc_c.sub(rho_zc.mul(v_g_zc))
        };

        // 7 SH rounds (Perms 28..34)
        {
            let c0 = E3::from_slice(&d_me[0..3]);
            let c2 = E3::from_slice(&d_me[3..6]);
            let c1 = sh_c.sub(c0.add(c0)).sub(c2);
            for round in 0..IN_LOG_ROWS {
                let sp = at(TR_PERM_ROW[27 + round] + 9);
                for i in 6..15 {
                    dme_sel[i] = dme_sel[i].add(sp);
                }
                let r = E3::from_inner_ef(ch.r_sh[round]);
                let sh_n = c0.add(r.mul(c1.add(r.mul(c2))));
                for c in 0..3 {
                    n_sel[20 + c] = n_sel[20 + c].add(sp);
                    n_rhs[20 + c] = n_rhs[20 + c].add(sp.mul(sh_n.0[c]));
                }
                let s_ex = at(TR_PERM_ROW[28 + round] + 9);
                for c in 0..3 {
                    me_sel[c] = me_sel[c].add(s_ex);
                    me_rhs[c] = me_rhs[c].add(s_ex.scale(ch.r_sh[round].0[c]));
                }
            }
        }

        // Perm 35 entry (exit 34) + exit 35
        {
            let s35 = at(TR_PERM_ROW[34] + 9);
            for i in 6..15 {
                dme_sel[i] = dme_sel[i].add(s35);
            }
            let sig_sh = E3::from_slice(&d_me[0..3]);
            let v_g_sh = E3::from_slice(&d_me[3..6]);
            let sh_term_diff = sh_c.sub(t_shift_pub.mul(sig_sh).add(rho_sh.mul(v_g_sh)));
            for c in 0..3 {
                ca_b.push(s27.mul(zc_term_diff.0[c]).add(s35.mul(sh_term_diff.0[c])));
            }
            let w_init = wa_c.add(eta.mul(sig_sh)).add(eta5.mul(v_g_sh));
            for c in 0..3 {
                n_sel[29 + c] = n_sel[29 + c].add(s35);
                n_rhs[29 + c] = n_rhs[29 + c].add(s35.mul(w_init.0[c]));
            }
            let s35_ex = at(TR_PERM_ROW[35] + 9);
            for c in 0..3 {
                me_sel[c] = me_sel[c].add(s35_ex);
                me_rhs[c] = me_rhs[c].add(s35_ex.scale(ch.gamma_col.0[c]));
                me_sel[3 + c] = me_sel[3 + c].add(s35_ex);
                me_rhs[3 + c] = me_rhs[3 + c].add(s35_ex.scale(ch.eta.0[c]));
            }
        }

        let dme_c0 = E3::from_slice(&d_me[0..3]);
        let dme_c2 = E3::from_slice(&d_me[3..6]);
        let dme_c1 = cl_c.sub(dme_c0.add(dme_c0)).sub(dme_c2);
        let dcur_c0 = E3::from_slice(&d_cur[0..3]);
        let dcur_c2 = E3::from_slice(&d_cur[3..6]);
        let dcur_c1 = cl_c.sub(dcur_c0.add(dcur_c0)).sub(dcur_c2);

        let mut s_ex_copy_me = EF::ZERO;
        let mut s_pres_cl = EF::ZERO;

        // R0 fold rounds (Perms 36..40)
        for s in 0..K0_IN {
            let sp = at(tr_absorb_row_p1(36 + s));
            let (c0, c1, c2) = if s == 0 {
                dme_sel[6] = dme_sel[6].add(sp);
                dme_rhs[6] = dme_rhs[6].add(sp.scale(TAG_POW));
                for i in 8..15 {
                    dme_sel[i] = dme_sel[i].add(sp);
                }
                (dme_c0, dme_c1, dme_c2)
            } else {
                dcur_sel[6] = dcur_sel[6].add(sp);
                dcur_rhs[6] = dcur_rhs[6].add(sp.scale(TAG_POW));
                for i in 8..15 {
                    dcur_sel[i] = dcur_sel[i].add(sp);
                }
                (dcur_c0, dcur_c1, dcur_c2)
            };
            let cl_n = c0.add(alphas0[s].mul(c1.add(alphas0[s].mul(c2))));
            for c in 0..3 {
                n_sel[29 + c] = n_sel[29 + c].add(sp);
                n_rhs[29 + c] = n_rhs[29 + c].add(sp.mul(cl_n.0[c]));
            }
            let s_ex = at(TR_PERM_ROW[36 + s] + 9);
            for c in 0..3 {
                me_sel[1 + c] = me_sel[1 + c].add(s_ex);
                me_rhs[1 + c] = me_rhs[1 + c].add(s_ex.scale(ch.alphas_0[s].0[c]));
            }
            s_ex_copy_me = s_ex_copy_me.add(s_ex);
            s_pres_cl = s_pres_cl.add(s_ex);
        }

        // Perms 41, 42, 43
        {
            let s41 = at(tr_absorb_row_p1(41));
            for i in 0..5 {
                dcur_sel[i] = dcur_sel[i].add(s41);
                dcur_rhs[i] = dcur_rhs[i].add(s41.scale(ch.rt1_in[i]));
            }
            for i in 5..15 {
                dcur_sel[i] = dcur_sel[i].add(s41);
            }
            let comb = cl_c.add(gamma_0.mul(E3::from_inner_ef(ch.ood_y1))).add(sum_s0);
            for c in 0..3 {
                n_sel[29 + c] = n_sel[29 + c].add(s41);
                n_rhs[29 + c] = n_rhs[29 + c].add(s41.mul(comb.0[c]));
            }

            let s42 = at(TR_PERM_ROW[41] + 9);
            for c in 0..3 {
                me_sel[c] = me_sel[c].add(s42);
                me_rhs[c] = me_rhs[c].add(s42.scale(ch.ood_z1.0[c]));
                dme_sel[c] = dme_sel[c].add(s42);
                dme_rhs[c] = dme_rhs[c].add(s42.scale(ch.ood_y1.0[c]));
            }
            dme_sel[3] = dme_sel[3].add(s42);
            dme_rhs[3] = dme_rhs[3].add(s42.scale(TAG_POW));
            for i in 5..15 {
                dme_sel[i] = dme_sel[i].add(s42);
            }
            s_pres_cl = s_pres_cl.add(s42);

            let s42_ex = at(TR_PERM_ROW[42] + 9);
            s_ex_copy_me = s_ex_copy_me.add(s42_ex);
            s_pres_cl = s_pres_cl.add(s42_ex);

            let s43 = at(tr_absorb_row_p1(43));
            for i in 0..15 {
                dcur_sel[i] = dcur_sel[i].add(s43);
            }
            s_pres_cl = s_pres_cl.add(s43);

            let s43_ex = at(TR_PERM_ROW[43] + 9);
            for c in 0..3 {
                me_sel[9 + c] = me_sel[9 + c].add(s43_ex);
                me_rhs[9 + c] = me_rhs[9 + c].add(s43_ex.scale(ch.gamma_0.0[c]));
            }
            s_ex_copy_me = s_ex_copy_me.add(s43_ex);
            s_pres_cl = s_pres_cl.add(s43_ex);
        }

        // R1 fold rounds (Perms 44..47)
        for s in 0..K1_IN {
            let sp = at(tr_absorb_row_p1(44 + s));
            dcur_sel[6] = dcur_sel[6].add(sp);
            dcur_rhs[6] = dcur_rhs[6].add(sp.scale(TAG_POW));
            for i in 8..15 {
                dcur_sel[i] = dcur_sel[i].add(sp);
            }
            let cl_n = dcur_c0.add(alphas1[s].mul(dcur_c1.add(alphas1[s].mul(dcur_c2))));
            for c in 0..3 {
                n_sel[29 + c] = n_sel[29 + c].add(sp);
                n_rhs[29 + c] = n_rhs[29 + c].add(sp.mul(cl_n.0[c]));
            }
            let s_ex = at(TR_PERM_ROW[44 + s] + 9);
            for c in 0..3 {
                me_sel[1 + c] = me_sel[1 + c].add(s_ex);
                me_rhs[1 + c] = me_rhs[1 + c].add(s_ex.scale(ch.alphas_1[s].0[c]));
            }
            s_ex_copy_me = s_ex_copy_me.add(s_ex);
            s_pres_cl = s_pres_cl.add(s_ex);
        }

        // Perms 48..54 (a_final_in + fin_sc)
        {
            for chunk in 0..3 {
                let sp = at(tr_absorb_row_p1(48 + chunk));
                for k in 0..5 {
                    let v = ch.a_final_in[5 * chunk + k];
                    for c in 0..3 {
                        if chunk == 0 {
                            dcur_sel[3 * k + c] = dcur_sel[3 * k + c].add(sp);
                            dcur_rhs[3 * k + c] = dcur_rhs[3 * k + c].add(sp.scale(v.0[c]));
                        } else {
                            dme_sel[3 * k + c] = dme_sel[3 * k + c].add(sp);
                            dme_rhs[3 * k + c] = dme_rhs[3 * k + c].add(sp.scale(v.0[c]));
                        }
                    }
                }
                s_pres_cl = s_pres_cl.add(sp);
            }
            let s51 = at(TR_PERM_ROW[50] + 9);
            for c in 0..3 {
                dme_sel[c] = dme_sel[c].add(s51);
                dme_rhs[c] = dme_rhs[c].add(s51.scale(ch.a_final_in[15].0[c]));
            }
            for i in 9..15 {
                dme_sel[i] = dme_sel[i].add(s51);
            }
            let c0_51 = E3::from_slice(&d_me[3..6]);
            let c2_51 = E3::from_slice(&d_me[6..9]);
            let c1_51 = cl_c.sub(c0_51.add(c0_51)).sub(c2_51);
            let cl_51 = c0_51.add(alphas_fin[0].mul(c1_51.add(alphas_fin[0].mul(c2_51))));
            for c in 0..3 {
                n_sel[29 + c] = n_sel[29 + c].add(s51);
                n_rhs[29 + c] = n_rhs[29 + c].add(s51.mul(cl_51.0[c]));
            }
            let s51_ex = at(TR_PERM_ROW[51] + 9);
            for c in 0..3 {
                me_sel[c] = me_sel[c].add(s51_ex);
                me_rhs[c] = me_rhs[c].add(s51_ex.scale(ch.alphas_fin[0].0[c]));
            }
            for s in 1..M_FINAL_IN {
                let sp = at(TR_PERM_ROW[50 + s] + 9);
                for i in 6..15 {
                    dme_sel[i] = dme_sel[i].add(sp);
                }
                let cl_n = dme_c0.add(alphas_fin[s].mul(dme_c1.add(alphas_fin[s].mul(dme_c2))));
                for c in 0..3 {
                    n_sel[29 + c] = n_sel[29 + c].add(sp);
                    n_rhs[29 + c] = n_rhs[29 + c].add(sp.mul(cl_n.0[c]));
                }
                let s_ex = at(TR_PERM_ROW[51 + s] + 9);
                for c in 0..3 {
                    me_sel[c] = me_sel[c].add(s_ex);
                    me_rhs[c] = me_rhs[c].add(s_ex.scale(ch.alphas_fin[s].0[c]));
                }
            }
        }

        // Perms 55 & 56
        {
            let s55 = at(TR_PERM_ROW[54] + 9);
            dme_sel[0] = dme_sel[0].add(s55);
            dme_rhs[0] = dme_rhs[0].add(s55.scale(TAG_POW));
            for i in 2..15 {
                dme_sel[i] = dme_sel[i].add(s55);
            }
            s_pres_cl = s_pres_cl.add(s55);

            let s55_ex = at(TR_PERM_ROW[55] + 9);
            s_ex_copy_me = s_ex_copy_me.add(s55_ex);
            s_pres_cl = s_pres_cl.add(s55_ex);

            let s56 = at(tr_absorb_row_p1(56));
            for i in 0..15 {
                dcur_sel[i] = dcur_sel[i].add(s56);
            }
            s_pres_cl = s_pres_cl.add(s56);

            let s56_ex = at(TR_PERM_ROW[56] + 9);
            s_ex_copy_me = s_ex_copy_me.add(s56_ex);
            s_pres_cl = s_pres_cl.add(s56_ex);
        }

        for i in 0..T {
            n_sel[i] = n_sel[i].add(s_ex_copy_me);
            n_rhs[i] = n_rhs[i].add(s_ex_copy_me.mul(me_full[i]));
        }
        for c in 29..32 {
            n_sel[c] = n_sel[c].add(s_pres_cl);
            n_rhs[c] = n_rhs[c].add(s_pres_cl.mul(cur[c]));
        }
    }

    // --- Flush Part B0a (30 + 12 = 42 -> 67 total) & Part B0b (32 -> 35 total) ---
    for i in 0..15 {
        ca_a.push(dme_sel[i].mul(d_me[i]).sub(dme_rhs[i]));
        ca_a.push(dcur_sel[i].mul(d_cur[i]).sub(dcur_rhs[i]));
    }
    for i in 0..12 {
        ca_a.push(me_sel[i].mul(me_full[i]).sub(me_rhs[i]));
    }
    for i in 0..OUTER_N_NEXT {
        ca_b.push(n_sel[i].mul(next[i]).sub(n_rhs[i]));
    }
}

/// Part B1 (`54` constraints): Sec 7b (11 PoW + 40 qidx) + `ROW_POST_TR` terminal claim check (6 pushes) + 26 next flushes!
#[inline(never)]
fn eval_part_b1(ctx: &AirCtx<'_>, ca: &mut AirAcc) {
    let (cur, next) = (ctx.cur, ctx.next);
    let (ch, outer_pub) = (&ctx.p.ch, &ctx.p.outer_pub);
    let cl_expected_pub = ctx.p.cl_expected_pub;
    let at = |r: usize| ctx.at(r);

    let mut n_sel = [EF::ZERO; OUTER_N_NEXT];
    let mut n_rhs = [EF::ZERO; OUTER_N_NEXT];

    // --- Sec 7b: 11 PoW + 40 qidx Canonical Range Checks ---
    {
        let pow_bits_list: [u32; 11] = [
            outer_pub.inner_cfg.fold_pow[0],
            outer_pub.inner_cfg.fold_pow[0],
            outer_pub.inner_cfg.fold_pow[0],
            outer_pub.inner_cfg.fold_pow[0],
            outer_pub.inner_cfg.fold_pow[0],
            outer_pub.inner_cfg.query_pow[0],
            outer_pub.inner_cfg.fold_pow[1],
            outer_pub.inner_cfg.fold_pow[1],
            outer_pub.inner_cfg.fold_pow[1],
            outer_pub.inner_cfg.fold_pow[1],
            outer_pub.inner_cfg.query_pow[1],
        ];
        let mut s_r0 = EF::ZERO;
        let mut s_r1 = EF::ZERO;
        let mut s_r2 = EF::ZERO;
        let mut s_r3 = EF::ZERO;
        let mut s_pow_scale = EF::ZERO;
        let mut s_limb_zero = [EF::ZERO; 8];
        let mut s_limb_bool = [EF::ZERO; 8];
        for (idx_p, &rb) in TR_POW_ROW.iter().enumerate() {
            s_r0 = s_r0.add(at(rb));
            s_r1 = s_r1.add(at(rb + 1));
            let sr2 = at(rb + 2);
            s_r2 = s_r2.add(sr2);
            let sr3 = at(rb + 3);
            s_r3 = s_r3.add(sr3);
            s_pow_scale = s_pow_scale.add(sr3.scale(F(1u64 << pow_bits_list[idx_p])));
            let rem_bits = 32 - pow_bits_list[idx_p];
            for l in 0..12u32 {
                let lo_bit = 2 * l;
                let col_off = if l < 8 { l as usize } else { (l - 8) as usize };
                let row_l = if l < 8 { sr2 } else { sr3 };
                if lo_bit >= rem_bits {
                    s_limb_zero[col_off] = s_limb_zero[col_off].add(row_l);
                } else if lo_bit + 1 == rem_bits {
                    s_limb_bool[col_off] = s_limb_bool[col_off].add(row_l);
                }
            }
        }
        // Merged s_limb_zero + s_limb_bool on cur[20..28] (disjoint rows per col_off!)
        for k in 0..8 {
            let ck = cur[20 + k];
            ca.push(s_limb_zero[k].mul(ck).add(s_limb_bool[k].mul(ck.mul(ck.sub(EF::ONE)))));
        }

        let mut s_q0 = EF::ZERO;
        let mut s_q1 = EF::ZERO;
        let mut s_q2 = EF::ZERO;
        // Stride-16 copy rows preserving state[0..20] & whir_claim[29..32]:
        //   - All PoW rows r0, r1, r2, r3 (r3 now transitions into l=14 copy row for ALL 11 PoWs!)
        //   - Non-PoW perms p=0..56: l=10..15 (6 rows)
        //   - PoW-only perms (36..40, 44..47): l=14 (1 row; l=15 is absorb!)
        //   - PoW+qChk perms (42, 55): l=14..15 + 14 x (+3) + 7 pad rows (56..62; 63 is absorb!)
        //   - qChk-only perm 43: l=10..15 + 9 x (+3) + 11 pad rows (36..46; 47 is absorb!)
        //   - qChk-only perm 56: l=10..15 + 3 x (+3) + 4 pad rows (12..15 -> last row 6,239 preserves cl ONLY!)
        //   - ROW_SUM_W0 (6,240..6,331): all 92 rows preserve cl ONLY!
        let mut s_pres_st = s_r0.add(s_r1).add(s_r2).add(s_r3);
        let mut s_pres_cl = s_pres_st;
        for p in 0..57 {
            let st = TR_PERM_ROW[p];
            if (p >= 36 && p <= 40) || (p >= 44 && p <= 47) {
                let s14 = at(st + 14);
                s_pres_st = s_pres_st.add(s14);
                s_pres_cl = s_pres_cl.add(s14);
            } else if p == 42 || p == 55 {
                for off in 14..16 {
                    let sr = at(st + off);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
                let q_base = st + 16;
                for k in 0..14 {
                    let s3 = at(q_base + 4 * k + 3);
                    s_pres_st = s_pres_st.add(s3);
                    s_pres_cl = s_pres_cl.add(s3);
                }
                for r in (q_base + 56)..(q_base + 63) {
                    let sr = at(r);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
            } else if p == 43 {
                for off in 10..16 {
                    let sr = at(st + off);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
                let q_base = st + 16;
                for i in 0..9 {
                    let s3 = at(q_base + 4 * i + 3);
                    s_pres_st = s_pres_st.add(s3);
                    s_pres_cl = s_pres_cl.add(s3);
                }
                for r in (q_base + 36)..(q_base + 47) {
                    let sr = at(r);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
            } else if p == 56 {
                for off in 10..16 {
                    let sr = at(st + off);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
                let q_base = st + 16;
                for i in 0..3 {
                    let s3 = at(q_base + 4 * i + 3);
                    s_pres_st = s_pres_st.add(s3);
                    s_pres_cl = s_pres_cl.add(s3);
                }
                for r in (q_base + 12)..(q_base + 15) {
                    let sr = at(r);
                    s_pres_st = s_pres_st.add(sr);
                    s_pres_cl = s_pres_cl.add(sr);
                }
                s_pres_cl = s_pres_cl.add(at(q_base + 15)); // row 6,239 -> ROW_SUM_W0 (preserves cl ONLY!)
            } else {
                for off in 10..16 {
                    let sr = at(st + off);
                    s_pres_st = s_pres_st.add(sr);
                    if p >= 34 {
                        s_pres_cl = s_pres_cl.add(sr);
                    }
                }
            }
        }
        for r in ROW_SUM_W0..ROW_TERMINAL {
            s_pres_cl = s_pres_cl.add(at(r));
        }
        let mut lane_val_sum = EF::ZERO;
        let mut idx_val_sum = EF::ZERO;

        for k in 0..Q0_IN {
            let rb = TR_Q0_CHK_ROW[k];
            let lane = if k < 14 { 1 + k } else { k - 14 };
            let sr0 = at(rb);
            let sr1 = at(rb + 1);
            let sr2 = at(rb + 2);
            s_q0 = s_q0.add(sr0);
            s_q1 = s_q1.add(sr1);
            s_q2 = s_q2.add(sr2);
            lane_val_sum = lane_val_sum.add(sr2.mul(cur[lane]));
            idx_val_sum = idx_val_sum.add(sr2.scale(F(ch.q0_idx[k] as u64)));
            let s012 = sr0.add(sr1).add(sr2);
            s_pres_st = s_pres_st.add(s012);
            s_pres_cl = s_pres_cl.add(s012);
        }
        for k in 0..Q1_IN {
            let rb = TR_Q1_CHK_ROW[k];
            let lane = if k < 14 { 1 + k } else { k - 14 };
            let sr0 = at(rb);
            let sr1 = at(rb + 1);
            let sr2 = at(rb + 2);
            s_q0 = s_q0.add(sr0);
            s_q1 = s_q1.add(sr1);
            s_q2 = s_q2.add(sr2);
            lane_val_sum = lane_val_sum.add(sr2.mul(cur[lane]));
            idx_val_sum = idx_val_sum.add(sr2.scale(F(ch.q1_idx[k] as u64)));
            let s012 = sr0.add(sr1).add(sr2);
            s_pres_st = s_pres_st.add(s012);
            s_pres_cl = s_pres_cl.add(s012);
        }

        for i in 0..T {
            n_sel[i] = n_sel[i].add(s_pres_st);
            n_rhs[i] = n_rhs[i].add(s_pres_st.mul(cur[i]));
        }
        for c in 29..32 {
            n_sel[c] = n_sel[c].add(s_pres_cl);
            n_rhs[c] = n_rhs[c].add(s_pres_cl.mul(cur[c]));
        }

        let s_8limbs = s_r0.add(s_r1).add(s_r2).add(s_q0).add(s_q1);
        let mut sum8 = EF::ZERO;
        let mut sum7 = EF::ZERO;
        let mut p4 = F::ONE;
        for k in 0..8 {
            let dk = cur[20 + k];
            let d2 = dk.square();
            let d3 = d2.mul(dk);
            let d4 = d2.square();
            let q4 = d4.sub(d3.scale(F(6))).add(d2.scale(F(11))).sub(dk.scale(F(6)));
            let mut sk = s_8limbs;
            if k < 4 {
                sk = sk.add(s_r3);
            }
            if k < 7 {
                sk = sk.add(s_q2);
                sum7 = sum7.add(dk.scale(p4));
            }
            ca.push(sk.mul(q4));
            sum8 = sum8.add(dk.scale(p4));
            p4 = p4.mul(F(4));
        }
        let sum4 = cur[20]
            .add(cur[21].scale(F(4)))
            .add(cur[22].scale(F(16)))
            .add(cur[23].scale(F(64)));

        let s_hi0 = s_r0.add(s_q0);
        let s_hi1 = s_r1.add(s_q1);
        n_sel[28] = n_sel[28].add(s_hi0).add(s_hi1);
        n_rhs[28] = n_rhs[28]
            .add(s_hi0.mul(sum8))
            .add(s_hi1.mul(cur[28].add(sum8.scale(F(1 << 16)))));
        n_sel[26] = n_sel[26].add(s_r2);
        n_rhs[26] = n_rhs[26].add(s_r2.mul(sum8));
        n_sel[27] = n_sel[27].add(s_r2);
        n_rhs[27] = n_rhs[27].add(s_r2.mul(cur[28]));

        // Merged 6 PoW Row 3 checks + 6 qidx Row 2 checks (disjoint rows -> 6 pushes!)
        let q_lo = cur[26].add(sum4.scale(F(1 << 16)));
        let is_max_p = cur[24];
        let inv_hi_p = cur[25];
        let diff_max_p = cur[27].sub(EF::from_base(F(0xFFFF_FFFF)));

        let is_max_q = cur[27];
        let inv_hi_q = cur[63];
        let diff_max_q = cur[28].sub(EF::from_base(F(0xFFFF_FFFF)));
        let lhs_recomp = cur[28].scale(F(1u64 << 32)).add(sum7.scale(F(1u64 << 18)));

        ca.push(s_r3.mul(cur[28].sub(q_lo)).add(idx_val_sum.mul(is_max_q)));
        ca.push(
            s_r3.mul(is_max_p.mul(is_max_p.sub(EF::ONE)))
                .add(s_q2.mul(is_max_q.mul(is_max_q.sub(EF::ONE)))),
        );
        ca.push(
            s_r3.mul(diff_max_p.mul(is_max_p))
                .add(s_q2.mul(diff_max_q.mul(is_max_q))),
        );
        ca.push(
            s_r3.mul(diff_max_p.mul(inv_hi_p).sub(EF::ONE.sub(is_max_p)))
                .add(s_q2.mul(diff_max_q.mul(inv_hi_q).sub(EF::ONE.sub(is_max_q)))),
        );
        ca.push(s_r3.mul(is_max_p.mul(q_lo)).add(s_q2.mul(is_max_q.mul(sum7))));
        ca.push(
            s_r3.mul(cur[0].sub(cur[27].scale(F(1u64 << 32))))
                .sub(s_pow_scale.mul(q_lo))
                .add(lane_val_sum.sub(s_q2.mul(lhs_recomp)).sub(idx_val_sum)),
        );
    }

    // --- Sec 8: ROW_TERMINAL claim check (3 pushes: cur[29..32] == cl_expected_pub; sum_w0 verified in Part A1a!) ---
    {
        let s_term = at(ROW_TERMINAL);
        let cl_fin = E3::from_slice(&cur[29..32]);
        ca.push_e3(s_term, cl_fin.sub(cl_expected_pub));
    }

    // --- Flush Part B1 accumulators (cols 0..20 and 26..32 = 26 pushes; total Part B1 = 22 + 3 + 26 = 51 pushes!) ---
    for i in 0..20 {
        ca.push(n_sel[i].mul(next[i]).sub(n_rhs[i]));
    }
    for i in 26..OUTER_N_NEXT {
        ca.push(n_sel[i].mul(next[i]).sub(n_rhs[i]));
    }
}

fn build_air_ctx<'a>(
    cur: &'a [EF; OUTER_N_COLS],
    next: &'a [EF; OUTER_N_NEXT],
    eq5: &'a [EF; 32],
    eq8: &'a [EF; 256],
    precomp: &'a OuterAirPrecomp,
) -> AirCtx<'a> {
    let mut b_t01 = EF::ZERO;
    for b in BLK_T01_START..(BLK_T01_START + BLK_T01_COUNT) {
        b_t01 = b_t01.add(eq5[b]);
    }
    let mut b_t00 = EF::ZERO;
    for b in BLK_T00_START..(BLK_T00_START + BLK_T00_COUNT) {
        b_t00 = b_t00.add(eq5[b]);
    }
    let mut me_full: [EF; T] = cur[32..52].try_into().unwrap();
    apply_me_ef(&mut me_full);
    let next_s: [EF; T] = next[0..T].try_into().unwrap();
    let raw_in = apply_me_inv_ef(&next_s);
    let mut d_me = [EF::ZERO; 15];
    let mut d_cur = [EF::ZERO; 15];
    for i in 0..15 {
        d_me[i] = raw_in[i].sub(me_full[i]);
        d_cur[i] = raw_in[i].sub(cur[i]);
    }
    AirCtx { cur, next, eq5, eq8, b_t01, b_t00, me_full, raw_in, d_me, d_cur, p: precomp }
}

/// Evaluate the 6 independent CashVM CODE_AIR parts `(a0, a1a, a1b, b0a, b0b, b1)` and their exact constraint counts!
pub fn eval_outer_air_parts_precomp(
    cur: &[EF; OUTER_N_COLS],
    next: &[EF; OUTER_N_NEXT],
    r_row: &[EF; OUTER_LOG_ROWS],
    precomp: &OuterAirPrecomp,
    alpha: EF,
) -> ([EF; 6], [usize; 6]) {
    let eq8_vec = expand_eq_bits(&r_row[0..8]);
    let eq5_vec = expand_eq_bits(&r_row[8..13]);
    let eq8: &[EF; 256] = eq8_vec.as_slice().try_into().unwrap();
    let eq5: &[EF; 32] = eq5_vec.as_slice().try_into().unwrap();
    let ctx = build_air_ctx(cur, next, eq5, eq8, precomp);

    let mut ca0 = AirAcc { val: EF::ZERO, alpha, count: 0 };
    eval_part_a0(&ctx, &mut ca0);
    let mut ca1a = AirAcc { val: EF::ZERO, alpha, count: 0 };
    eval_part_a1a(&ctx, &mut ca1a);
    let mut ca1b = AirAcc { val: EF::ZERO, alpha, count: 0 };
    eval_part_a1b(&ctx, &mut ca1b);
    let mut cb0a = AirAcc { val: EF::ZERO, alpha, count: 0 };
    let mut cb0b = AirAcc { val: EF::ZERO, alpha, count: 0 };
    eval_part_b0_split(&ctx, &mut cb0a, &mut cb0b);
    let mut cb1 = AirAcc { val: EF::ZERO, alpha, count: 0 };
    eval_part_b1(&ctx, &mut cb1);
    (
        [ca0.val, ca1a.val, ca1b.val, cb0a.val, cb0b.val, cb1.val],
        [ca0.count, ca1a.count, ca1b.count, cb0a.count, cb0b.count, cb1.count],
    )
}

/// Evaluate ALL batched outer recursive AIR constraints using precomputed `OuterAirPrecomp`,
/// returning `(batched_value, constraint_count)`.
pub fn eval_outer_air_precomp_with_count(
    cur: &[EF; OUTER_N_COLS],
    next: &[EF; OUTER_N_NEXT],
    r_row: &[EF; OUTER_LOG_ROWS],
    precomp: &OuterAirPrecomp,
    alpha: EF,
) -> (EF, usize) {
    let (parts, counts) = eval_outer_air_parts_precomp(cur, next, r_row, precomp, alpha);
    let mut comb = parts[0];
    for idx in 1..6 {
        let mut ap = EF::ONE;
        for _ in 0..counts[idx] {
            ap = ap.mul(alpha);
        }
        comb = comb.mul(ap).add(parts[idx]);
    }
    let total: usize = counts.iter().sum();
    debug_assert_eq!(total, OUTER_AIR_TOTAL_COUNT);
    (comb, total)
}

#[inline]
pub fn eval_outer_air_precomp(
    cur: &[EF; OUTER_N_COLS],
    next: &[EF; OUTER_N_NEXT],
    r_row: &[EF; OUTER_LOG_ROWS],
    precomp: &OuterAirPrecomp,
    alpha: EF,
) -> EF {
    eval_outer_air_precomp_with_count(cur, next, r_row, precomp, alpha).0
}

/// Evaluate ALL batched outer recursive AIR constraints at arbitrary point `r_row in F_{p^3}^13`!
/// Every individual constraint has degree `<= 7` in EVERY `r_row[k]` (`k = 0..12`), so
/// `eq(tau, r_row) * eval_outer_air(...)` has degree `<= 8 == OUTER_DEG_ZC`!
pub fn eval_outer_air(
    cur: &[EF; OUTER_N_COLS],
    next: &[EF; OUTER_N_NEXT],
    r_row: &[EF; OUTER_LOG_ROWS],
    outer_pub: &OuterPubInputs,
    inner_chal_elems: &[F; INNER_CHAL_ELEMS],
    alpha: EF,
) -> EF {
    let precomp = OuterAirPrecomp::new(outer_pub, inner_chal_elems);
    eval_outer_air_precomp(cur, next, r_row, &precomp, alpha)
}

/// Per-part exact constraint count breakdown (for auditing CashVM `CODE_AIR` complexity).
pub fn outer_air_constraint_breakdown(
    outer_pub: &OuterPubInputs,
    inner_chal: &[F; INNER_CHAL_ELEMS],
) -> (usize, [(&'static str, usize); 6]) {
    let precomp = OuterAirPrecomp::new(outer_pub, inner_chal);
    let cur = [EF::ZERO; OUTER_N_COLS];
    let next = [EF::ZERO; OUTER_N_NEXT];
    let r_row = [EF::ZERO; OUTER_LOG_ROWS];
    let (_, counts) = eval_outer_air_parts_precomp(&cur, &next, &r_row, &precomp, EF::ONE);
    (
        counts.iter().sum(),
        [
            ("part_a0_poseidon2", counts[0]),
            ("part_a1a_t0_t1_start", counts[1]),
            ("part_a1b_fold_merkle", counts[2]),
            ("part_b0a_tr_linear", counts[3]),
            ("part_b0b_tr_crt_next", counts[4]),
            ("part_b1_pow_qidx_end", counts[5]),
        ],
    )
}

/// Direct parallel row-by-row check of `eval_outer_air` across ALL `8,192` rows!
pub fn verify_outer_trace_direct(
    tr: &OuterTrace,
    outer_pub: &OuterPubInputs,
    inner_chal: &[F; INNER_CHAL_ELEMS],
    alpha: EF,
) -> Result<(), String> {
    let precomp = OuterAirPrecomp::new(outer_pub, inner_chal);
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
    let chunk = (OUTER_N_ROWS + n_threads - 1) / n_threads;
    let mut results: Vec<Result<(), String>> = vec![Ok(()); n_threads];
    std::thread::scope(|s| {
        for (tid, slot) in results.iter_mut().enumerate() {
            let start = tid * chunk;
            let end = ((tid + 1) * chunk).min(OUTER_N_ROWS);
            let precomp_ref = &precomp;
            s.spawn(move || {
                for row in start..end {
                    let mut r_row = [EF::ZERO; OUTER_LOG_ROWS];
                    for b in 0..OUTER_LOG_ROWS {
                        if ((row >> b) & 1) == 1 {
                            r_row[b] = EF::ONE;
                        }
                    }
                    let mut cur = [EF::ZERO; OUTER_N_COLS];
                    for c in 0..OUTER_N_COLS {
                        cur[c] = EF::from_base(tr.get(row, c));
                    }
                    let nrow = shift_row_outer(row);
                    let mut next = [EF::ZERO; OUTER_N_NEXT];
                    for c in 0..OUTER_N_NEXT {
                        next[c] = EF::from_base(tr.get(nrow, c));
                    }
                    let v = eval_outer_air_precomp(&cur, &next, &r_row, precomp_ref, alpha);
                    if v != EF::ZERO {
                        *slot = Err(format!(
                            "outer AIR non-zero at row {} (blk={}, off={})",
                            row,
                            row >> 8,
                            row & 255
                        ));
                        return;
                    }
                }
            });
        }
    });
    for r in results {
        r?;
    }
    Ok(())
}

// ===================================================================== Tests & Strict Soundness Audits

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_minivm::{
        make_program_instance, prove_inner, verify_inner_proof, CHAL_OFF_ALPHAS0, CHAL_OFF_A_FINAL,
        CHAL_OFF_COL_EVAL, CHAL_OFF_NEXT_EVAL, CHAL_OFF_Q0_IDX, CHAL_OFF_Q1_IDX, CHAL_OFF_RT0,
        CHAL_OFF_RT1, CHAL_OFF_SC_CHALS, CHAL_OFF_SUM_S0, CHAL_OFF_SUM_W0,
    };
    use crate::minivm::{ctx_lanes_from_hash, execute_trace};
    use crate::sha256::hex_decode;

    fn test_ctx() -> [F; 4] {
        let ctx_h: [u8; 32] =
            hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
                .try_into()
                .unwrap();
        ctx_lanes_from_hash(&ctx_h)
    }

    #[test]
    fn test_apply_me_inv_roundtrip() {
        let mut x = [EF::ZERO; T];
        for i in 0..T {
            x[i] = EF([F(17 * i as u64 + 3), F(991 * i as u64 + 7), F(1234567 + i as u64)]);
        }
        let mut y = x;
        apply_me_ef(&mut y);
        let z = apply_me_inv_ef(&y);
        assert_eq!(z, x, "apply_me_inv_ef(apply_me_ef(x)) != x");
    }

    #[test]
    fn test_outer_air_rollup_and_fib_and_degree_and_mutations() {
        let cfg = InnerWhirConfig::DEV_POW8;
        let ctx = test_ctx();
        let alpha = EF([F(0x1234_5678_9abc), F(0xfeed_face_cafe), F(0x0102_0304_0506)]);

        for prog_key in ["rollup", "fib"] {
            let (prog, state_in, witnesses) = make_program_instance(prog_key);
            let (trace, state_out, _) = execute_trace(&prog, state_in, &witnesses).unwrap();
            let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
            let proof = prove_inner(&trace, &prog, &pub_in, 146965675547963, cfg);
            let vt = verify_inner_proof(&proof, &prog, &pub_in, cfg).unwrap();

            let outer_pub = OuterPubInputs { prog: prog.clone(), pub_in: pub_in.clone(), inner_cfg: cfg };
            let inner_chal_elems = vt.inner_chal.to_elems();
            let outer_tr = build_outer_trace(&proof, &vt, &prog, &pub_in, cfg);

            // 1. All 8,192 rows vanish!
            verify_outer_trace_direct(&outer_tr, &outer_pub, &inner_chal_elems, alpha)
                .unwrap_or_else(|e| panic!("[{}] honest outer AIR failed: {}", prog_key, e));

            // 2. Exact univariate degree test: for EVERY coordinate k in 0..13,
            //    verify deg_{r_row[k]}(eval_outer_air) <= 7 via 8th finite difference == 0!
            if prog_key == "rollup" {
                let mut r_base = [EF::ZERO; OUTER_LOG_ROWS];
                for b in 0..OUTER_LOG_ROWS {
                    r_base[b] = EF([F(100 + b as u64 * 37), F(200 + b as u64 * 53), F(300 + b as u64 * 71)]);
                }
                let mut cur0 = [EF::ZERO; OUTER_N_COLS];
                let mut cur1 = [EF::ZERO; OUTER_N_COLS];
                for c in 0..OUTER_N_COLS {
                    cur0[c] = EF([F(11 + c as u64 * 3), F(19 + c as u64 * 5), F(29 + c as u64 * 7)]);
                    cur1[c] = EF([F(41 + c as u64 * 11), F(59 + c as u64 * 13), F(71 + c as u64 * 17)]);
                }
                let mut nxt0 = [EF::ZERO; OUTER_N_NEXT];
                let mut nxt1 = [EF::ZERO; OUTER_N_NEXT];
                for c in 0..OUTER_N_NEXT {
                    nxt0[c] = EF([F(83 + c as u64 * 19), F(97 + c as u64 * 23), F(101 + c as u64 * 29)]);
                    nxt1[c] = EF([F(107 + c as u64 * 31), F(113 + c as u64 * 37), F(127 + c as u64 * 41)]);
                }
                for k in 0..OUTER_LOG_ROWS {
                    // Evaluate at t = 0..=8 (9 points): 8th finite difference vanishes iff deg <= 7!
                    let mut vals = [EF::ZERO; 9];
                    for t in 0..9 {
                        let tf = F(t as u64);
                        let mut r = r_base;
                        r[k] = EF::from_base(tf);
                        let mut cur_t = [EF::ZERO; OUTER_N_COLS];
                        for c in 0..OUTER_N_COLS {
                            cur_t[c] = cur0[c].add(cur1[c].sub(cur0[c]).scale(tf));
                        }
                        let mut nxt_t = [EF::ZERO; OUTER_N_NEXT];
                        for c in 0..OUTER_N_NEXT {
                            nxt_t[c] = nxt0[c].add(nxt1[c].sub(nxt0[c]).scale(tf));
                        }
                        vals[t] = eval_outer_air(&cur_t, &nxt_t, &r, &outer_pub, &inner_chal_elems, alpha);
                    }
                    let mut diff = vals;
                    for order in 1..=8 {
                        for i in (order..9).rev() {
                            diff[i] = diff[i].sub(diff[i - 1]);
                        }
                    }
                    assert_eq!(
                        diff[8],
                        EF::ZERO,
                        "DEGREE OVERFLOW: deg_{{r_row[{}]}} > 7 (8th diff != 0)!",
                        k
                    );
                }
                eprintln!("[OUTER-AIR] Exact univariate degree <= 7 verified on ALL 13 r_row coordinates!");

                // 2b. Verify 6-part Horner composition matches eval_outer_air bit-exact!
                {
                    let precomp = OuterAirPrecomp::new(&outer_pub, &inner_chal_elems);
                    let (parts, counts) =
                        eval_outer_air_parts_precomp(&cur0, &nxt0, &r_base, &precomp, alpha);
                    assert_eq!(counts, [
                        OUTER_AIR_PART_A0_COUNT, OUTER_AIR_PART_A1A_COUNT, OUTER_AIR_PART_A1B_COUNT,
                        OUTER_AIR_PART_B0A_COUNT, OUTER_AIR_PART_B0B_COUNT, OUTER_AIR_PART_B1_COUNT,
                    ]);
                    let mut comb = parts[0];
                    for idx in 1..6 {
                        let mut ap = EF::ONE;
                        for _ in 0..counts[idx] {
                            ap = ap.mul(alpha);
                        }
                        comb = comb.mul(ap).add(parts[idx]);
                    }
                    let full = eval_outer_air_precomp(&cur0, &nxt0, &r_base, &precomp, alpha);
                    assert_eq!(comb, full, "6-part Horner composition mismatch!");
                }

                // 3. Critical cell mutation audit across every subsystem!
                let mutations: &[(&str, usize, usize)] = &[
                    ("Tree0_start_limb", 0, 0),
                    ("Tree0_leaf_sbox", 2, 32),
                    ("Tree0_leaf_part_sbox", 6, 52),
                    ("Tree0_merkle_slot_bit", 31, 29),
                    ("Tree0_merkle_dm_carry", 42, 20),
                    ("Tree0_root_acc", (BLK_T00_START + 2) * 256 + 249, 25),
                    ("Tree1_start_u_prod", 122, 16),
                    ("Tree1_afinal_pow", 123, 5),
                    ("Tree1_leaf_fold_acc", 125, 29),
                    ("Tree1_merkle_sbox", 165, 35),
                    ("Pass1_tr_init", ROW_TR_BASE, 0),
                    ("Pass1_tr_col_eval_abs", TR_PERM_ROW[19], 0),
                    ("Pass1_tr_p25_zc_rem", TR_PERM_ROW[25], 23),
                    ("Pass1_tr_p27_sh_init", TR_PERM_ROW[27], 20),
                    ("Pass1_tr_sbox", TR_PERM_ROW[10] + 2, 33),
                    ("Pass1_pow_limb", TR_POW_ROW[0], 20),
                    ("Pass1_pow_qlo", TR_POW_ROW[0] + 3, 28),
                    ("Pass1_q0_chk_limb", TR_Q0_CHK_ROW[0], 20),
                    ("Pass1_q1_chk_limb", TR_Q1_CHK_ROW[0] + 2, 22),
                    ("PostTr_claim", ROW_TERMINAL, 29),
                    ("SumW0_r0_limb", ROW_SUM_W0, 0),
                    ("SumW0_r2_eq", ROW_SUM_W0 + 2, 17),
                    ("SumW0_term_acc", ROW_TERMINAL, 25),
                ];
                for &(name, row, col) in mutations {
                    let mut bad = outer_tr.clone();
                    bad.set(row, col, bad.get(row, col).add(F::ONE));
                    assert!(
                        verify_outer_trace_direct(&bad, &outer_pub, &inner_chal_elems, alpha).is_err(),
                        "MUTATION NOT CAUGHT: {} (row={}, col={})",
                        name,
                        row,
                        col
                    );
                }
                // Mutating INNER_CHAL directly must also fail!
                let chal_muts = [
                    CHAL_OFF_RT0,
                    CHAL_OFF_RT1,
                    CHAL_OFF_A_FINAL,
                    CHAL_OFF_ALPHAS0,
                    CHAL_OFF_SUM_S0,
                    CHAL_OFF_SUM_W0,
                    CHAL_OFF_Q0_IDX,
                    CHAL_OFF_Q1_IDX,
                    CHAL_OFF_SC_CHALS,
                    CHAL_OFF_COL_EVAL,
                    CHAL_OFF_NEXT_EVAL,
                ];
                for &idx_mut in &chal_muts {
                    let mut bad_chal = inner_chal_elems;
                    bad_chal[idx_mut] = bad_chal[idx_mut].add(F::ONE);
                    assert!(
                        verify_outer_trace_direct(&outer_tr, &outer_pub, &bad_chal, alpha).is_err(),
                        "INNER_CHAL mutation at idx {} not caught!",
                        idx_mut
                    );
                }
                eprintln!(
                    "[OUTER-AIR] {}/{} trace mutations + {}/{} INNER_CHAL mutations CAUGHT!",
                    mutations.len(),
                    mutations.len(),
                    chal_muts.len(),
                    chal_muts.len()
                );
            }
        }
        eprintln!("[OUTER-AIR] rollup + fib 8,192/8,192 rows ZERO, used_rows={}!", ROW_USED_END);
    }

    #[test]
    fn test_outer_air_12_inner_defects_and_counts() {
        let cfg = InnerWhirConfig::DEV_POW8;
        let ctx = test_ctx();
        let alpha = EF([F(0x1111_2222_3333), F(0x4444_5555_6666), F(0x7777_8888_9999)]);

        let (prog, state_in, witnesses) = make_program_instance("rollup");
        let (trace, state_out, _) = execute_trace(&prog, state_in, &witnesses).unwrap();
        let pub_in = PublicInputs { prog_hash: prog.hash, state_in, state_out, ctx };
        let proof = prove_inner(&trace, &prog, &pub_in, 146965675547963, cfg);
        let vt = verify_inner_proof(&proof, &prog, &pub_in, cfg).unwrap();
        let outer_pub = OuterPubInputs { prog: prog.clone(), pub_in: pub_in.clone(), inner_cfg: cfg };
        let inner_chal_elems = vt.inner_chal.to_elems();
        let outer_tr = build_outer_trace(&proof, &vt, &prog, &pub_in, cfg);

        // Print exact per-section constraint counts!
        let (total_c, breakdown) = outer_air_constraint_breakdown(&outer_pub, &inner_chal_elems);
        eprintln!("[OUTER-AIR] Total constraints = {} (max deg <= 7, deg_zc <= 8):", total_c);
        for (name, cnt) in &breakdown {
            eprintln!("   {:26}: {}", name, cnt);
        }

        // Verify ALL 12 inner defect classes fail!
        let mut caught = 0usize;
        // (1) Mutated Tree 0 leaf
        {
            let mut p = proof.clone();
            p.tree0_openings[0].leaf[0] = p.tree0_openings[0].leaf[0].add(F::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (2) Mutated Tree 1 leaf
        {
            let mut p = proof.clone();
            p.tree1_openings[0].leaf[0] = p.tree1_openings[0].leaf[0].add(EF::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (3) Mutated Tree 0 Merkle sibling
        {
            let mut p = proof.clone();
            p.tree0_openings[3].sibs[4][1][2] = p.tree0_openings[3].sibs[4][1][2].add(F::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (4) Mutated Tree 1 Merkle sibling
        {
            let mut p = proof.clone();
            p.tree1_openings[5].sibs[7][2][0] = p.tree1_openings[5].sibs[7][2][0].add(F::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (5) Bad R0 fold PoW
        {
            let mut p = proof.clone();
            p.r0_pow[K0_IN - 1] = p.r0_pow[K0_IN - 1].wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.r0_pow[K0_IN - 1] = p.r0_pow[K0_IN - 1].wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (6) Bad R1 fold PoW
        {
            let mut p = proof.clone();
            p.r1_pow[0] = p.r1_pow[0].wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.r1_pow[0] = p.r1_pow[0].wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (7) Bad Q0/Q1 query PoW
        {
            let mut p = proof.clone();
            p.q0_pow = p.q0_pow.wrapping_add(1);
            if verify_inner_proof(&p, &prog, &pub_in, cfg).is_ok() {
                p.q0_pow = p.q0_pow.wrapping_add(1);
            }
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            let mut p2 = proof.clone();
            p2.q1_pow = p2.q1_pow.wrapping_add(1);
            if verify_inner_proof(&p2, &prog, &pub_in, cfg).is_ok() {
                p2.q1_pow = p2.q1_pow.wrapping_add(1);
            }
            assert!(verify_inner_proof(&p2, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (8) Bad OOD eval
        {
            let mut p = proof.clone();
            p.ood_y1 = p.ood_y1.add(EF::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (9) Bad a_final
        {
            let mut p = proof.clone();
            p.a_final_in[0] = p.a_final_in[0].add(EF::ONE);
            assert!(verify_inner_proof(&p, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        // (10) Bad STATE_OUT -> caught by BOTH verify_inner_proof AND direct outer AIR!
        {
            let mut bad_pub = pub_in.clone();
            bad_pub.state_out[0] = bad_pub.state_out[0].add(F::ONE);
            assert!(verify_inner_proof(&proof, &prog, &bad_pub, cfg).is_err());
            let bad_outer_pub = OuterPubInputs { prog: prog.clone(), pub_in: bad_pub, inner_cfg: cfg };
            assert!(verify_outer_trace_direct(&outer_tr, &bad_outer_pub, &inner_chal_elems, alpha).is_err());
            caught += 1;
        }
        // (11) Bad CTX / PROG_HASH / PROG320 -> caught by BOTH verify_inner_proof AND direct outer AIR!
        {
            let mut bad_pub = pub_in.clone();
            bad_pub.ctx[0] = bad_pub.ctx[0].add(F::ONE);
            assert!(verify_inner_proof(&proof, &prog, &bad_pub, cfg).is_err());
            let bad_outer_pub = OuterPubInputs { prog: prog.clone(), pub_in: bad_pub, inner_cfg: cfg };
            assert!(verify_outer_trace_direct(&outer_tr, &bad_outer_pub, &inner_chal_elems, alpha).is_err());

            let mut bad_pub2 = pub_in.clone();
            bad_pub2.prog_hash[0] ^= 1;
            assert!(verify_inner_proof(&proof, &prog, &bad_pub2, cfg).is_err());
            let bad_outer_pub2 = OuterPubInputs { prog: prog.clone(), pub_in: bad_pub2, inner_cfg: cfg };
            assert!(verify_outer_trace_direct(&outer_tr, &bad_outer_pub2, &inner_chal_elems, alpha).is_err());

            let mut bad_prog = prog.clone();
            bad_prog.imm[0] = bad_prog.imm[0].add(F::ONE);
            let bad_outer_pub3 = OuterPubInputs { prog: bad_prog, pub_in: pub_in.clone(), inner_cfg: cfg };
            assert!(verify_outer_trace_direct(&outer_tr, &bad_outer_pub3, &inner_chal_elems, alpha).is_err());
            caught += 1;
        }
        // (12) Bad inner MiniVM witness trace (corrupted clk at row 0)
        {
            let mut bad_trace = trace.clone();
            bad_trace[9 * (1 << IN_LOG_ROWS)] = bad_trace[9 * (1 << IN_LOG_ROWS)].add(F::ONE);
            let bad_wit_proof = prove_inner(&bad_trace, &prog, &pub_in, 146965675547963, cfg);
            assert!(verify_inner_proof(&bad_wit_proof, &prog, &pub_in, cfg).is_err());
            caught += 1;
        }
        assert_eq!(caught, 12);
        eprintln!("[OUTER-AIR] 12/12 inner defect classes CAUGHT (incl. STATE_OUT, CTX, PROG_HASH, PROG320 direct AIR rejections)!");
    }
}
