#![allow(dead_code)]
//! Clean-sheet compressed M1 arithmetization (`D13-d7-3ph`, M0 = 13):
//!   - 32 Poseidon2-Goldilocks-8 permutations (slot 0 = NF, slot 1 = leaf, slots 2..31 = depth-30 Merkle)
//!   - 3 witness phases + 1 uniform random blinding phase (B2) = 4 phases x 32 slots = 128 rows (log_rows = 7)
//!   - 32 columns (2^5) -> 4,096 cells total (including B2 row blinding!)
//!   - 109 degree-7 constraints (Zerocheck degree 8, 40 S-boxes in EVAL_AIR via phase-interpolated round constants)
//!   - 12 shifted columns (s_in[0..8] + prev_out[0..4]) via cyclic phase/slot bijection T on {0,1}^7.

use crate::field::{EF, F, P};
use crate::poseidon2::{
    apply_me, apply_mi, compress2, me_entry, nullifier, sbox7, IV_NF, MATRIX_DIAG_8, RC_FINAL,
    RC_INIT, RC_INT,
};
use crate::sha256::sha256;

pub const LOG_SLOTS: usize = 5;
pub const N_SLOTS: usize = 1 << LOG_SLOTS; // 32
pub const LOG_ROWS: usize = 7;
pub const N_ROWS: usize = 1 << LOG_ROWS; // 128 (96 witness + 32 B2 random blinding)
pub const N_WIT_ROWS: usize = 96;        // phases 0, 1, 2
pub const LOG_COLS: usize = 5;
pub const N_COLS: usize = 1 << LOG_COLS; // 32
pub const N_NEXT: usize = 12;            // cols 0..8 (s_in') + cols 24..28 (prev_out')
pub const NEXT_COLS: [usize; N_NEXT] = [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27];
pub const TREE_DEPTH: usize = 30;
pub const NUM_NOTES: usize = 1024;
pub const NUM_CONSTRAINTS: usize = 109;

pub const T0_ROOT: [u64; 4] = [
    3641507207672338212,
    14608417632614513423,
    15668533551871998608,
    13199674436785279574,
];

pub const T1_ROOT: [u64; 4] = [
    3864705153946630960,
    5014541645508684053,
    16523995606452703434,
    824584088006278072,
];

#[derive(Clone, Debug)]
pub struct Witness {
    pub nk: [F; 4],
    pub r: [F; 4],
    pub leaf_index: u32,
    pub siblings: [[F; 4]; TREE_DEPTH],
    pub nf: [F; 4],
    pub root: [F; 4],
}

#[derive(Clone, Debug)]
pub struct PublicInputs {
    pub root: [F; 4],
    pub nf: [F; 4],
    pub ctx: [F; 4],
}

impl PublicInputs {
    pub fn to_lanes(&self) -> [F; 12] {
        [
            self.root[0], self.root[1], self.root[2], self.root[3],
            self.nf[0],   self.nf[1],   self.nf[2],   self.nf[3],
            self.ctx[0],  self.ctx[1],  self.ctx[2],  self.ctx[3],
        ]
    }
}

pub fn ctx_lanes_from_hash(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let mut v = 0u64;
        for i in (0..7).rev() {
            v = (v << 8) | (h[7 * k + i] as u64);
        }
        out[k] = F(v);
    }
    out
}

fn lanes_from_sha256(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let v = u64::from_le_bytes(h[8 * k..8 * k + 8].try_into().unwrap());
        out[k] = F(v % P);
    }
    out
}

/// Build benchmark tree T_t (0 = T0, 1 = T1) per spec/TREE.md and return witness for `note_idx`.
pub fn build_tree_witness(tree_id: u32, note_idx: usize) -> Witness {
    assert!(note_idx < NUM_NOTES);
    let mut seed_in = Vec::from(&b"verifier.cash/stark/private-spend/tree/v1"[..]);
    seed_in.extend_from_slice(&tree_id.to_le_bytes());
    let s_t = sha256(&seed_in);

    let mut empty = [[F::ZERO; 4]; 21];
    for d in 0..20 {
        empty[d + 1] = compress2(empty[d], empty[d]);
    }

    let mut subtree_roots = [[F::ZERO; 4]; NUM_NOTES];
    let mut target_nk = [F::ZERO; 4];
    let mut target_r = [F::ZERO; 4];
    let mut target_nf = [F::ZERO; 4];
    let mut target_index = 0u32;

    for i in 0..NUM_NOTES {
        let i_bytes = (i as u32).to_le_bytes();
        let mut buf = Vec::with_capacity(39);

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"nk");
        buf.extend_from_slice(&i_bytes);
        let nk = lanes_from_sha256(&sha256(&buf));

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"r");
        buf.extend_from_slice(&i_bytes);
        let r = lanes_from_sha256(&sha256(&buf));

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"pos");
        buf.extend_from_slice(&i_bytes);
        let pos_h = sha256(&buf);
        let low = u32::from_le_bytes(pos_h[0..4].try_into().unwrap()) & ((1u32 << 20) - 1);

        let nf = nullifier(nk);
        let mut cur = compress2(nf, r);
        for d in 0..20 {
            let bit = (low >> d) & 1;
            cur = if bit == 0 {
                compress2(cur, empty[d])
            } else {
                compress2(empty[d], cur)
            };
        }
        subtree_roots[i] = cur;

        if i == note_idx {
            target_nk = nk;
            target_r = r;
            target_nf = nf;
            target_index = ((i as u32) << 20) | low;
        }
    }

    let mut siblings = [[F::ZERO; 4]; TREE_DEPTH];
    for d in 0..20 {
        siblings[d] = empty[d];
    }

    let mut layer = subtree_roots.to_vec();
    let mut pos = note_idx;
    for lvl in 0..10 {
        siblings[20 + lvl] = layer[pos ^ 1];
        let mut next = Vec::with_capacity(layer.len() / 2);
        for j in (0..layer.len()).step_by(2) {
            next.push(compress2(layer[j], layer[j + 1]));
        }
        layer = next;
        pos >>= 1;
    }
    let root = layer[0];

    Witness {
        nk: target_nk,
        r: target_r,
        leaf_index: target_index,
        siblings,
        nf: target_nf,
        root,
    }
}

/// Shift bijection T on rows 0..128 (row = (phase << 5) | slot):
///   (slot, 0) -> (slot, 1)
///   (slot, 1) -> (slot, 2)
///   (slot, 2) -> ((slot + 1) & 31, 0)
///   (slot, 3) -> ((slot + 1) & 31, 3)
#[inline(always)]
pub fn shift_row(row: usize) -> usize {
    let slot = row & 31;
    let phase = row >> 5;
    match phase {
        0 => (1 << 5) | slot,
        1 => (2 << 5) | slot,
        2 => (slot + 1) & 31,
        3 => (3 << 5) | ((slot + 1) & 31),
        _ => unreachable!(),
    }
}

/// Phase-indexed round constants table `rc_phase[phase][col]` for phases 0, 1, 2 (32 cols).
/// In v2 (32-S-box AIR): Phase 0 stores `s0 = M_E · s_in` in `col[0..8]`, so `t[0][0..8] = RC_INIT[0]`!
pub fn rc_phase_table() -> [[F; N_COLS]; 3] {
    let mut t = [[F::ZERO; N_COLS]; 3];
    // Phase 0: cols 0..7 = RC_INIT[0], cols 8..15 = RC_INIT[1], cols 16..23 = RC_INIT[2]
    for i in 0..8 {
        t[0][i] = F(RC_INIT[0][i]);
        t[0][8 + i] = F(RC_INIT[1][i]);
        t[0][16 + i] = F(RC_INIT[2][i]);
    }
    // Phase 1: cols 0..7 = RC_INIT[3], cols 8..29 = RC_INT[0..22]
    for i in 0..8 {
        t[1][i] = F(RC_INIT[3][i]);
    }
    for r in 0..22 {
        t[1][8 + r] = F(RC_INT[r]);
    }
    // Phase 2: cols 0..7 = RC_FINAL[0], 8..15 = RC_FINAL[1], 16..23 = RC_FINAL[2], 24..31 = RC_FINAL[3]
    for i in 0..8 {
        t[2][i] = F(RC_FINAL[0][i]);
        t[2][8 + i] = F(RC_FINAL[1][i]);
        t[2][16 + i] = F(RC_FINAL[2][i]);
        t[2][24 + i] = F(RC_FINAL[3][i]);
    }
    t
}

/// Build the 32-column x 128-row compact M1 trace in column-major layout `trace[col * 128 + row]`.
/// Rows 0..96 hold phases 0..2 of all 32 permutations; rows 96..127 (phase 3) are initialized to 0
/// (and filled with uniform random Goldilocks blinding values during Tree 0 construction for B2 ZK).
pub fn build_trace_compact(w: &Witness) -> Vec<F> {
    let mut trace = vec![F::ZERO; N_COLS * N_ROWS];
    let mut set = |phase: usize, slot: usize, col: usize, val: F| {
        let row = (phase << 5) | slot;
        trace[col * N_ROWS + row] = val;
    };

    let mut cur_in: [F; 8] = [
        w.nk[0], w.nk[1], w.nk[2], w.nk[3],
        IV_NF[0], IV_NF[1], IV_NF[2], IV_NF[3],
    ];
    let mut prev_out = w.root; // slot 0 receives slot 31's output (ROOT) via wrap-around!
    let mut prev_bit = F::ZERO;

    for slot in 0..N_SLOTS {
        // Phase 0 (v2 32-S-box): store s0 = M_E · s_in in cols 0..8, then f1, f2, prev_out, bit!
        let s_in = cur_in;
        let s0 = apply_me(s_in);
        for i in 0..8 {
            set(0, slot, i, s0[i]);
        }
        let mut y0 = [F::ZERO; 8];
        for i in 0..8 {
            y0[i] = sbox7(s0[i].add(F(RC_INIT[0][i])));
        }
        let f1 = apply_me(y0);
        for i in 0..8 {
            set(0, slot, 8 + i, f1[i]);
        }
        let mut y1 = [F::ZERO; 8];
        for i in 0..8 {
            y1[i] = sbox7(f1[i].add(F(RC_INIT[1][i])));
        }
        let f2 = apply_me(y1);
        for i in 0..8 {
            set(0, slot, 16 + i, f2[i]);
        }
        for i in 0..4 {
            set(0, slot, 24 + i, prev_out[i]);
        }
        set(0, slot, 28, prev_bit);
        // cols 29..31 stay 0

        let mut y2 = [F::ZERO; 8];
        for i in 0..8 {
            y2[i] = sbox7(f2[i].add(F(RC_INIT[2][i])));
        }
        let f3 = apply_me(y2);

        // Phase 1: f3 + all 22 partial rounds
        for i in 0..8 {
            set(1, slot, i, f3[i]);
        }
        let mut y3 = [F::ZERO; 8];
        for i in 0..8 {
            y3[i] = sbox7(f3[i].add(F(RC_INIT[3][i])));
        }
        let mut st = apply_me(y3);
        for r in 0..22 {
            set(1, slot, 8 + r, st[0]);
            st[0] = sbox7(st[0].add(F(RC_INT[r])));
            st = apply_mi(st);
        }
        // cols 30..31 stay 0
        let pf0 = st;

        // Phase 2: 4 final full rounds
        for i in 0..8 {
            set(2, slot, i, pf0[i]);
        }
        let mut yf0 = [F::ZERO; 8];
        for i in 0..8 {
            yf0[i] = sbox7(pf0[i].add(F(RC_FINAL[0][i])));
        }
        let pf1 = apply_me(yf0);
        for i in 0..8 {
            set(2, slot, 8 + i, pf1[i]);
        }
        let mut yf1 = [F::ZERO; 8];
        for i in 0..8 {
            yf1[i] = sbox7(pf1[i].add(F(RC_FINAL[1][i])));
        }
        let pf2 = apply_me(yf1);
        for i in 0..8 {
            set(2, slot, 16 + i, pf2[i]);
        }
        let mut yf2 = [F::ZERO; 8];
        for i in 0..8 {
            yf2[i] = sbox7(pf2[i].add(F(RC_FINAL[2][i])));
        }
        let pf3 = apply_me(yf2);
        for i in 0..8 {
            set(2, slot, 24 + i, pf3[i]);
        }
        let mut yf3 = [F::ZERO; 8];
        for i in 0..8 {
            yf3[i] = sbox7(pf3[i].add(F(RC_FINAL[3][i])));
        }
        let out_full = apply_me(yf3);
        let out4 = [out_full[0], out_full[1], out_full[2], out_full[3]];

        // Prepare next slot input & prev_out/prev_bit
        if slot == 0 {
            assert_eq!(out4, w.nf);
            prev_out = out4;
            prev_bit = F::ZERO;
            cur_in = [out4[0], out4[1], out4[2], out4[3], w.r[0], w.r[1], w.r[2], w.r[3]];
        } else if slot <= 30 {
            let lvl = slot - 1;
            let sib = w.siblings[lvl];
            let bit = (w.leaf_index >> lvl) & 1;
            prev_out = out4;
            prev_bit = F(bit as u64);
            cur_in = if bit == 0 {
                [out4[0], out4[1], out4[2], out4[3], sib[0], sib[1], sib[2], sib[3]]
            } else {
                [sib[0], sib[1], sib[2], sib[3], out4[0], out4[1], out4[2], out4[3]]
            };
        } else {
            assert_eq!(out4, w.root);
        }
    }

    trace
}

#[inline(always)]
pub fn ef_pow(mut base: EF, mut exp: u64) -> EF {
    let mut acc = EF::ONE;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = acc.mul(base);
        }
        base = base.square();
        exp >>= 1;
    }
    acc
}

#[inline(always)]
pub fn sbox7_ef(x: EF) -> EF {
    let x2 = x.square();
    let x3 = x2.mul(x);
    let x6 = x3.square();
    x6.mul(x)
}

#[inline(always)]
fn apply_me_ef(x: &[EF; 8]) -> [EF; 8] {
    let mut out = [EF::ZERO; 8];
    for j in 0..8 {
        let mut acc = EF::ZERO;
        for i in 0..8 {
            acc = acc.add(x[i].scale(me_entry(j, i)));
        }
        out[j] = acc;
    }
    out
}

/// Exact inverse of Poseidon2 8x8 external matrix `M_E`:
/// `105 * M_E^{-1} = [[2, -1], [-1, 2]] ⊗ (35 * M4^{-1})`, where
/// `35 * M4^{-1} = circ(-4, 3, -11, 17)`.
#[inline(always)]
pub fn apply_me_inv_ef(x: &[EF; 8]) -> [EF; 8] {
    const M4_INV35: [[i64; 4]; 4] = [
        [-4, 3, -11, 17],
        [17, -4, 3, -11],
        [-11, 17, -4, 3],
        [3, -11, 17, -4],
    ];
    let inv105 = F(105).inv();
    let f_signed = |c: i64| -> F {
        if c >= 0 { F(c as u64) } else { F(P - ((-c) as u64)) }
    };
    let mut u = [EF::ZERO; 4];
    let mut v = [EF::ZERO; 4];
    for j in 0..4 {
        u[j] = x[j].add(x[j]).sub(x[j + 4]);
        v[j] = x[j + 4].add(x[j + 4]).sub(x[j]);
    }
    let mut out = [EF::ZERO; 8];
    for r in 0..4 {
        let mut a = EF::ZERO;
        let mut b = EF::ZERO;
        for c in 0..4 {
            let coeff = f_signed(M4_INV35[r][c]);
            a = a.add(u[c].scale(coeff));
            b = b.add(v[c].scale(coeff));
        }
        out[r] = a.scale(inv105);
        out[4 + r] = b.scale(inv105);
    }
    out
}

#[inline(always)]
fn apply_mi_ef(x: &[EF; 8]) -> [EF; 8] {
    let mut sum = EF::ZERO;
    for i in 0..8 {
        sum = sum.add(x[i]);
    }
    let mut out = [EF::ZERO; 8];
    for j in 0..8 {
        out[j] = x[j].scale(F(MATRIX_DIAG_8[j])).add(sum);
    }
    out
}

/// Evaluate all 109 compressed M1 degree-7 AIR constraints at `r` in F_{p^3}^7,
/// folded with Horner `acc = acc * alpha + C_k`, gated by phase selectors (vanishing on Phase 3).
/// Notice: uses phase-interpolated round constants so only 40 S-boxes are evaluated!
pub fn eval_air_compact(
    r: &[EF; LOG_ROWS],
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    root: &[F; 4],
    nf: &[F; 4],
    alpha: EF,
) -> EF {
    let one_m_r5 = EF::ONE.sub(r[5]);
    let one_m_r6 = EF::ONE.sub(r[6]);
    let sel0 = one_m_r5.mul(one_m_r6);
    let sel1 = r[5].mul(one_m_r6);
    let sel2 = one_m_r5.mul(r[6]);

    // Slot selectors on r[0..5]
    let mut tail0 = EF::ONE;
    for i in 1..5 {
        tail0 = tail0.mul(EF::ONE.sub(r[i]));
    }
    let is_slot0 = EF::ONE.sub(r[0]).mul(tail0);
    let is_slot1 = r[0].mul(tail0);
    let not_slot0 = EF::ONE.sub(is_slot0);

    // Phase-interpolated round constants rc[0..32] (multilinear in r[5], r[6])
    // In v2: ONLY 32 S-boxes total (-20% vs 40 in v1)!
    let rct = rc_phase_table();
    let mut y = [EF::ZERO; N_COLS];
    for c in 0..N_COLS {
        let rc = sel0
            .scale(rct[0][c])
            .add(sel1.scale(rct[1][c]))
            .add(sel2.scale(rct[2][c]));
        y[c] = sbox7_ef(col[c].add(rc));
    }

    // Recover s_in = M_E^{-1} · col[0..8] linearly (zero extra S-boxes!)
    let s0_col: [EF; 8] = col[0..8].try_into().unwrap();
    let s_in = apply_me_inv_ef(&s0_col);

    let mut acc: EF;

    // === Phase 0 (49 constraints) ===
    {
        let mut p0_acc = EF::ZERO;
        let mut p0 = |c: EF| {
            p0_acc = p0_acc.mul(alpha).add(c);
        };
        let y_0_8: [EF; 8] = y[0..8].try_into().unwrap();
        let me_y0 = apply_me_ef(&y_0_8);
        for j in 0..8 {
            p0(col[8 + j].sub(me_y0[j]));
        }
        let y_8_16: [EF; 8] = y[8..16].try_into().unwrap();
        let me_y1 = apply_me_ef(&y_8_16);
        for j in 0..8 {
            p0(col[16 + j].sub(me_y1[j]));
        }
        let y_16_24: [EF; 8] = y[16..24].try_into().unwrap();
        let me_y2 = apply_me_ef(&y_16_24);
        for j in 0..8 {
            p0(next[j].sub(me_y2[j]));
        }
        // Chaining on slots 1..31 (over s_in = M_E^{-1} · col[0..8])
        let bit = col[28];
        let one_m_bit = EF::ONE.sub(bit);
        let gate0 = not_slot0.mul(one_m_bit);
        let gate1 = not_slot0.mul(bit);
        for j in 0..4 {
            p0(gate0.mul(s_in[j].sub(col[24 + j])));
        }
        for j in 0..4 {
            p0(gate1.mul(s_in[4 + j].sub(col[24 + j])));
        }
        // Booleanity & boundaries
        p0(bit.mul(bit.sub(EF::ONE)));
        p0(is_slot0.add(is_slot1).mul(bit));
        for k in 0..4 {
            p0(is_slot0.mul(s_in[4 + k].sub(EF::from_base(IV_NF[k]))));
        }
        for j in 0..4 {
            p0(is_slot0.mul(col[24 + j].sub(EF::from_base(root[j]))));
        }
        for j in 0..4 {
            p0(is_slot1.mul(col[24 + j].sub(EF::from_base(nf[j]))));
        }
        // Unused phase-0 cells
        p0(col[29]);
        p0(col[30]);
        p0(col[31]);

        acc = sel0.mul(p0_acc);
    }

    // === Phase 1 (32 constraints) ===
    {
        let mut p1_acc = EF::ZERO;
        let mut p1 = |c: EF| {
            p1_acc = p1_acc.mul(alpha).add(c);
        };
        let y_0_8: [EF; 8] = y[0..8].try_into().unwrap();
        let mut st = apply_me_ef(&y_0_8);
        for r_idx in 0..22 {
            p1(col[8 + r_idx].sub(st[0]));
            st[0] = y[8 + r_idx];
            st = apply_mi_ef(&st);
        }
        for j in 0..8 {
            p1(next[j].sub(st[j]));
        }
        p1(col[30]);
        p1(col[31]);

        let a32 = ef_pow(alpha, 32);
        acc = acc.mul(a32).add(sel1.mul(p1_acc));
    }

    // === Phase 2 (28 constraints) ===
    {
        let mut p2_acc = EF::ZERO;
        let mut p2 = |c: EF| {
            p2_acc = p2_acc.mul(alpha).add(c);
        };
        let y_0_8: [EF; 8] = y[0..8].try_into().unwrap();
        let me_f0 = apply_me_ef(&y_0_8);
        for j in 0..8 {
            p2(col[8 + j].sub(me_f0[j]));
        }
        let y_8_16: [EF; 8] = y[8..16].try_into().unwrap();
        let me_f1 = apply_me_ef(&y_8_16);
        for j in 0..8 {
            p2(col[16 + j].sub(me_f1[j]));
        }
        let y_16_24: [EF; 8] = y[16..24].try_into().unwrap();
        let me_f2 = apply_me_ef(&y_16_24);
        for j in 0..8 {
            p2(col[24 + j].sub(me_f2[j]));
        }
        let y_24_32: [EF; 8] = y[24..32].try_into().unwrap();
        let me_f3 = apply_me_ef(&y_24_32);
        for j in 0..4 {
            p2(next[8 + j].sub(me_f3[j]));
        }

        let a28 = ef_pow(alpha, 28);
        acc = acc.mul(a28).add(sel2.mul(p2_acc));
    }

    acc
}

/// Evaluate exact MLE of cyclic successor `y = (x + 1) mod 32` over `{0,1}^5`.
pub fn eval_next5(x: &[EF; 5], y: &[EF; 5]) -> EF {
    let mut carry = EF::ONE;
    let mut eq_so_far = EF::ZERO;
    for i in 0..5 {
        let xi = x[i];
        let yi = y[i];
        let eq_i = xi.mul(yi).add(EF::ONE.sub(xi).mul(EF::ONE.sub(yi)));
        let term_no_carry = EF::ONE.sub(xi).mul(yi);
        let term_carry = xi.mul(EF::ONE.sub(yi));
        eq_so_far = eq_so_far.mul(eq_i).add(carry.mul(term_no_carry));
        carry = carry.mul(term_carry);
    }
    eq_so_far.add(carry)
}

/// Evaluate exact MLE of eq_5(x, y) over `{0,1}^5`.
pub fn eval_eq5_pair(x: &[EF; 5], y: &[EF; 5]) -> EF {
    let mut acc = EF::ONE;
    for i in 0..5 {
        let term = x[i].mul(y[i]).add(EF::ONE.sub(x[i]).mul(EF::ONE.sub(y[i])));
        acc = acc.mul(term);
    }
    acc
}

/// Evaluate exact MLE of our 128-row shift bijection T(x, y) over `{0,1}^7`:
///   (k, 0) -> (k, 1), (k, 1) -> (k, 2), (k, 2) -> ((k+1)%32, 0), (k, 3) -> ((k+1)%32, 3).
pub fn eval_shift_t(x: &[EF; LOG_ROWS], y: &[EF; LOG_ROWS]) -> EF {
    let xs: [EF; 5] = x[0..5].try_into().unwrap();
    let ys: [EF; 5] = y[0..5].try_into().unwrap();
    let eq5 = eval_eq5_pair(&xs, &ys);
    let nx5 = eval_next5(&xs, &ys);

    let x00 = EF::ONE.sub(x[5]).mul(EF::ONE.sub(x[6]));
    let x10 = x[5].mul(EF::ONE.sub(x[6]));
    let x01 = EF::ONE.sub(x[5]).mul(x[6]);
    let x11 = x[5].mul(x[6]);

    let y00 = EF::ONE.sub(y[5]).mul(EF::ONE.sub(y[6]));
    let y10 = y[5].mul(EF::ONE.sub(y[6]));
    let y01 = EF::ONE.sub(y[5]).mul(y[6]);
    let y11 = y[5].mul(y[6]);

    let same_slot = x00.mul(y10).add(x10.mul(y01));
    let next_slot = x01.mul(y00).add(x11.mul(y11));
    eq5.mul(same_slot).add(nx5.mul(next_slot))
}

/// Build table `T_vals[y] = eval_shift_T(r, y)` for all `y in 0..128`.
pub fn build_shift_t_table(r: &[EF; LOG_ROWS]) -> Vec<EF> {
    // Precompute eq5(r[0..5])[0..32]
    let mut eq5 = [EF::ZERO; 32];
    eq5[0] = EF::ONE;
    for b in 0..5 {
        let rb = r[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = eq5[i];
            eq5[i] = v.mul(om);
            eq5[i + half] = v.mul(rb);
        }
    }
    let r00 = EF::ONE.sub(r[5]).mul(EF::ONE.sub(r[6]));
    let r10 = r[5].mul(EF::ONE.sub(r[6]));
    let r01 = EF::ONE.sub(r[5]).mul(r[6]);
    let r11 = r[5].mul(r[6]);

    let mut out = vec![EF::ZERO; N_ROWS];
    for k in 0..32 {
        // y = (k, 0) receives from x = ((k-1)&31, 2)
        out[k] = eq5[(k + 31) & 31].mul(r01);
        // y = (k, 1) receives from x = (k, 0)
        out[32 + k] = eq5[k].mul(r00);
        // y = (k, 2) receives from x = (k, 1)
        out[64 + k] = eq5[k].mul(r10);
        // y = (k, 3) receives from x = ((k-1)&31, 3)
        out[96 + k] = eq5[(k + 31) & 31].mul(r11);
    }
    out
}

/// Verify all 109 constraints vanish on all 128 rows (including phase 3 gated to 0)
/// AND run full 3,072/3,072 single-cell witness mutation completeness test!
pub fn self_test() {
    let w0 = build_tree_witness(0, 318);
    let r0_u64 = [w0.root[0].0, w0.root[1].0, w0.root[2].0, w0.root[3].0];
    assert_eq!(r0_u64, T0_ROOT, "T0 root mismatch");

    let w1 = build_tree_witness(1, 570);
    let r1_u64 = [w1.root[0].0, w1.root[1].0, w1.root[2].0, w1.root[3].0];
    assert_eq!(r1_u64, T1_ROOT, "T1 root mismatch");

    let mut trace = build_trace_compact(&w0);
    // Fill phase 3 (rows 96..127) with non-zero pseudo-random values to prove B2 phase-3 gating!
    for col in 0..N_COLS {
        for row in 96..N_ROWS {
            trace[col * N_ROWS + row] = F(((col as u64 + 1) * 0x9e37_79b9_7f4a_7c15u64).wrapping_add(row as u64) % P);
        }
    }

    let alpha = EF([F(123456789), F(987654321), F(42424242)]);

    let eval_row = |tr: &[F], row: usize| -> EF {
        let mut r_pt = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 {
                r_pt[b] = EF::ONE;
            }
        }
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col[c] = EF::from_base(tr[c * N_ROWS + row]);
        }
        let nrow = shift_row(row);
        let mut next = [EF::ZERO; N_NEXT];
        for (idx, &c) in NEXT_COLS.iter().enumerate() {
            next[idx] = EF::from_base(tr[c * N_ROWS + nrow]);
        }
        eval_air_compact(&r_pt, &col, &next, &w0.root, &w0.nf, alpha)
    };

    for row in 0..N_ROWS {
        let v = eval_row(&trace, row);
        assert_eq!(v, EF::ZERO, "Honest compact M1 trace failed at row {} (phase={}, slot={})", row, row >> 5, row & 31);
    }

    // Verify shift bijection MLE matches build_shift_T_table at a random point!
    let r_test = [
        EF([F(11), F(22), F(33)]), EF([F(44), F(55), F(66)]), EF([F(77), F(88), F(99)]),
        EF([F(101), F(202), F(303)]), EF([F(404), F(505), F(606)]),
        EF([F(707), F(808), F(909)]), EF([F(111), F(222), F(333)]),
    ];
    let tab = build_shift_t_table(&r_test);
    for y in 0..N_ROWS {
        let mut y_pt = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((y >> b) & 1) == 1 { y_pt[b] = EF::ONE; }
        }
        assert_eq!(eval_shift_t(&r_test, &y_pt), tab[y], "shift_T mismatch at y={}", y);
    }

    // Full 3,072 / 3,072 single-cell mutation completeness test across all 96 witness rows x 32 cols!
    let mut caught = 0usize;
    for row in 0..N_WIT_ROWS {
        // Determine predecessor row whose `next` points to `row`
        let prev_row = match row >> 5 {
            0 => (2 << 5) | (((row & 31) + 31) & 31),
            1 => row & 31,
            2 => (1 << 5) | (row & 31),
            _ => unreachable!(),
        };
        for c in 0..N_COLS {
            let orig = trace[c * N_ROWS + row];
            trace[c * N_ROWS + row] = orig.add(F::ONE);
            let bad = eval_row(&trace, row) != EF::ZERO || eval_row(&trace, prev_row) != EF::ZERO;
            trace[c * N_ROWS + row] = orig;
            if bad {
                caught += 1;
            } else {
                panic!("Uncaught mutation at phase={} slot={} col={}", row >> 5, row & 31, c);
            }
        }
    }
    assert_eq!(caught, N_WIT_ROWS * N_COLS);
    println!("  [OK] m1_compact: T0/T1 roots exact, 128/128 rows pass (incl. B2 phase 3), {}/{} single-cell mutations CAUGHT!", caught, N_WIT_ROWS * N_COLS);
}
