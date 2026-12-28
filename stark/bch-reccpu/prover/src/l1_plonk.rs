#![allow(dead_code)]
//! On-Chain **`L1_PLONK` (`32,768 × 32w + 8p`, `M_w = 20`, `M_pre = 18`, `N_NEXT_W = 16`, `DEG_ZC = 9`)**:
//! Ultra-compact 1-hop preprocessed Plonkish + `DM-GL16` + 3-word tuple 4-frac GKR-LogUp circuit
//! verifying arbitrary `L0a` (`RV32IM M16`, `130.96 b` Full-ZK) proofs directly on Bitcoin Cash in a
//! single `<= 98.4 KB` transaction (`pow <= 28`, `128.21 b` E2E conservative `[BCIKS20]` Johnson).
//!
//! ## Exact Locked `32w + 8p` Geometry
//! - `L1P_LOG_ROWS = 15` (`32,768` rows = `2 × 4^7`, reuses `gkr4_cashvm.mjs` `7,344 B` UNCHANGED!).
//! - Witness `w[0..32]` (`M_w = 20`, `N_NEXT_W = 16`):
//!   - `w[0..16]`: `DM-GL16` state `S[0..15]` (carries via `w_next[0..16]`), OR `m[0..4]` dynamic `T_U12`
//!     multiplicities on `MODE_TBL`, OR `w[0..3] = (0, 1, 1)` on `MODE_U12`/`MODE_PUB` / `(1, -1, -1)` on `MODE_CONST`.
//!   - `w[16..28]`: 4 LogUp 3-word tuple ports `P0=w[16..19]`, `P1=w[19..22]`, `P2=w[22..25]`, `P3=w[25..28]`
//!     (reused as `f_0..f_7` on `q_fr` and `y[0..12]` on `q_pr13` where LogUp numerators are 0).
//!   - `w[28..32]`: `4` boolean mode bits `(b0, b1, b2, b3)` on `q_other` rows (and `w[28] = y[12]` on `q_pr13`).
//! - Preprocessed `p[0..8]` (`M_pre = 18`, `N_NEXT_PRE = 0`, fixed `RT_PRE` for all `L0a` ELFs!):
//!   - `p[7] = q_fr` (`{0,1}`, deg 1): `DM-GL16` full round; `p[0] ∈ 0..7` pins 1-hot `w[16..24] = f_0..f_7`.
//!   - `p[6] = q_pr13` (`{0,1}`, deg 1): `DM-GL16` 13 partial rounds; `p[0] = p_hi ∈ {0,1}` selects `RC_INT[0..13]` vs `[13..26]`.
//!   - On `q_other = 1 - p[7] - p[6]` rows:
//!     - `p[5]` = integer mode code `b0 + 2*b1 + 4*b2 + 8*b3 ∈ {0,1,2,3,4,5,6,7,8,12,13,14}`:
//!       - `0  (0000)`: `MODE_BF` (`d = (a+b) + (c*p[4])*(a-b)` in `EF`; preserves `S`; `num=[-1,-1,-1,+1]`)
//!       - `1  (0001)`: `MODE_IO_LO` (`p[4]=0`: reset `wn=[p0..p3[0..11], 0..0]`; `p[4]=1`: fused `wn=M_E(S + [p0..p3[0..11], 0..0])`; `num=[-1,-1,-1,-1]`)
//!       - `2  (0010)`: `MODE_SQZ_WIT4` (`p[4]=1` squeeze `w[16..28]==w[0..12]`, `p[4]=0` 4-wire witness; preserves `S`; `num=[+2,+1,+1,+2]`)
//!       - `3  (0011)`: `MODE_IO_HI` (`p[4]=0`: reset `wn=[0..0, p0[0..3], p1[0..2]]`; `p[4]=1`: fused Merkle3 trit-mux + `DOMAIN_NODE_3` + `M_E`; `num=[-1,-1,-1,-1]`)
//!       - `4  (0100)`: `MODE_DM_ADD` (`a=S[0..3]+b`, `d=[S[3]+c[0], S[4]+c[1], 0]`; preserves `S`; `num=[+1,-1,-1,p4]`)
//!       - `5  (0101)`: `MODE_EF` (`d = a*b + c` in `EF`; preserves `S`; `num=[-1,-1,-1,p4]`)
//!       - `6  (0110)`: `MODE_UNPACK` (`b=(a0,0,0), c=(a1,0,0), d=(a2,0,0)`; preserves `S`; `num=[-1,+1,+1,p4]`)
//!       - `7  (0111)`: `MODE_LANE` (`d[t] = a[t]*b[t] + c[t]`; preserves `S`; `num=[-1,-1,-1,p4]`)
//!       - `8  (1000)`: `MODE_TBL` (rows `0..511`, `w[0..4]=[m0+1,m1+1,m2+1,m3-1]`, `w[16+3s]=4*row_lo9+s`; `tag=[2,2,2,2]`, `num=[m0,m1,m2,m3]`)
//!       - `12 (1100)`: `MODE_U11` (`d==a`, `w[0..3]=(-2,1,1)`, `p[0]=0`, `p[3]=id3`, `p[4]=mult3`; `tag0=2, tag3=1`, `num=[-1,0,0,p4]`)
//!       - `13 (1101)`: `MODE_PUB` (`d==a`, `w[0..3]=(0,1,1)`, `p[0]=pub_idx`, `p[3]=id3`, `p[4]=fan3`; `tag0=3, tag3=1`, `num=[-1,0,0,p4]`)
//!       - `14 (1110)`: `MODE_CONST` (`d==p[0..3]`, `w[0..3]=(1,-1,-1)`, `p[3]=id3`, `p[4]=fan3`; `tag3=1`, `num=[0,0,0,p4]`)
//!       - `15 (1111)`: `MODE_PAD` (`w[0..3]=(1,1,1)`, `p[4]=0`; `num=[0,0,0,0]`, no `w_next` constraint)
//! - **160 AIR constraints (`max deg 8`, `+ eq_tau = 9 == L1P_DEG_ZC`)** + **4-frac GKR-LogUp leaf (`deg(Q_leaf)=6`, `deg(P_leaf)=8`, `+ eq_leaf = 9 == L1P_DEG_ZC`)**.
//! - Exact `gkr4_cashvm.mjs` bridge: `gamma = betaLu`, `beta = -(gammaLu + 1)`, `lam = -lam_gkr`,
//!   `p_gkr = -P_leaf`, `q_gkr = Q_leaf`, Zerocheck target `-alpha_lu * gkr_final_claim`.

use crate::dm_gl16::{apply_me_ef, apply_mi_ef, permute, DIAG_16, DOMAIN_NODE_3, RC_FINAL, RC_INIT, RC_INT, T};
use crate::field::{EF, F, W};

pub const L1P_LOG_ROWS: usize = 15;
pub const L1P_N_ROWS: usize = 1usize << L1P_LOG_ROWS; // 32,768
pub const L1P_LOG_COLS_W: usize = 5;
pub const L1P_N_COLS_W: usize = 1usize << L1P_LOG_COLS_W; // 32
pub const L1P_LOG_COLS_P: usize = 3;
pub const L1P_N_COLS_P: usize = 1usize << L1P_LOG_COLS_P; // 8
pub const L1P_LOG_NEXT_W: usize = 4;
pub const L1P_N_NEXT_W: usize = 1usize << L1P_LOG_NEXT_W; // 16
pub const L1P_M_W: usize = L1P_LOG_ROWS + L1P_LOG_COLS_W; // 20
pub const L1P_M_PRE: usize = L1P_LOG_ROWS + L1P_LOG_COLS_P; // 18
pub const L1P_DEG_ZC: usize = 9;
pub const L1P_N_CONSTRAINTS: usize = 160;
pub const L1P_U11_ROWS: usize = 512; // rows 0..512 hold 2,048 U11 values (4 per row)
pub const L1P_U11_MAX: u64 = 2048;

pub const L1P_TAG_WIRE: u64 = 1;
pub const L1P_TAG_U11: u64 = 2;
pub const L1P_TAG_PUB: u64 = 3;

// Preprocessed column indices `p[0..8]`
pub const P_ID0: usize = 0;
pub const P_ID1: usize = 1;
pub const P_ID2: usize = 2;
pub const P_ID3: usize = 3;
pub const P_AUX4: usize = 4; // `mult_3` on `b2=1` modes; `rot` on `MODE_BF`; sub-flag on `IO`/`SQZ`
pub const P_MODE: usize = 5; // integer mode code `0..15` on `q_other` rows
pub const P_Q_PR13: usize = 6;
pub const P_Q_FR: usize = 7;

// Mode codes on `q_other = 1 - p[7] - p[6]` rows (`b0 + 2*b1 + 4*b2 + 8*b3`)
pub const MODE_BF: u64 = 0;       // (0,0,0,0)
pub const MODE_IO_LO: u64 = 1;    // (0,0,0,1)
pub const MODE_SQZ_WIT4: u64 = 2; // (0,0,1,0)
pub const MODE_IO_HI: u64 = 3;    // (0,0,1,1)
pub const MODE_DM_ADD: u64 = 4;   // (0,1,0,0)
pub const MODE_EF: u64 = 5;       // (0,1,0,1)
pub const MODE_UNPACK: u64 = 6;   // (0,1,1,0)
pub const MODE_LANE: u64 = 7;     // (0,1,1,1)
pub const MODE_TBL: u64 = 8;      // (1,0,0,0)
pub const MODE_U11: u64 = 12;     // (1,1,0,0)
pub const MODE_PUB: u64 = 13;     // (1,1,0,1)
pub const MODE_CONST: u64 = 14;   // (1,1,1,0)
pub const MODE_PAD: u64 = 15;     // (1,1,1,1)

// ========================================================================= Core AIR & Leaf Evaluators

#[inline(always)]
fn sbox7_ef(x: EF) -> EF {
    let x2 = x.square();
    let x4 = x2.square();
    let x6 = x4.mul(x2);
    x6.mul(x)
}

#[inline(always)]
fn push_c(acc: &mut EF, alpha_pow: &mut EF, alpha: EF, val: EF) {
    *acc = acc.add(alpha_pow.mul(val));
    *alpha_pow = alpha_pow.mul(alpha);
}

/// Compute `row_lo9 = sum_{k=0..9} 2^k * r[k]` (exact degree `1` in `r_zc`).
#[inline]
pub fn eval_row_lo9(r: &[EF]) -> EF {
    let mut acc = EF::ZERO;
    let mut pow2 = 1u64;
    for k in 0..9 {
        acc = acc.add(r[k].scale(F(pow2)));
        pow2 <<= 1;
    }
    acc
}

/// Evaluate all `160` `L1_PLONK` (`32w + 8p`) AIR constraints at `(w, w_next, p, row_lo9)`
/// and return `sum_{k=0..160} alpha^k * c_k`.
///
/// Exact max total degree in `(w, w_next, p, r)` is `8` (`+ eq_tau = 9 == L1P_DEG_ZC`).
pub fn eval_l1p_air(
    w: &[EF; L1P_N_COLS_W],
    w_next: &[EF; L1P_N_NEXT_W],
    p: &[EF; L1P_N_COLS_P],
    row_lo9: EF,
    alpha: EF,
) -> EF {
    let mut acc = EF::ZERO;
    let mut ap = EF::ONE;

    let q_fr = p[P_Q_FR];
    let q_pr13 = p[P_Q_PR13];
    let q_other = EF::ONE.sub(q_fr).sub(q_pr13);

    let b0 = w[28];
    let b1 = w[29];
    let b2 = w[30];
    let b3 = w[31];
    let om_b0 = EF::ONE.sub(b0);
    let om_b1 = EF::ONE.sub(b1);
    let om_b2 = EF::ONE.sub(b2);
    let om_b3 = EF::ONE.sub(b3);

    // 1. Mode decode (`5` constraints, deg <= 3)
    let mode_sum = b0
        .add(b1.scale(F(2)))
        .add(b2.scale(F(4)))
        .add(b3.scale(F(8)));
    push_c(&mut acc, &mut ap, alpha, q_other.mul(mode_sum.sub(p[P_MODE])));
    push_c(&mut acc, &mut ap, alpha, q_other.mul(b0.mul(om_b0)));
    push_c(&mut acc, &mut ap, alpha, q_other.mul(b1.mul(om_b1)));
    push_c(&mut acc, &mut ap, alpha, q_other.mul(b2.mul(om_b2)));
    push_c(&mut acc, &mut ap, alpha, q_other.mul(b3.mul(om_b3)));

    // Mode selectors (all mutually exclusive on honest rows)
    let q_lo = q_other.mul(om_b3); // deg 2
    let q_lo_b20 = q_lo.mul(om_b2); // deg 3
    let q_lo_b21 = q_lo.mul(b2); // deg 3

    let aux4 = p[P_AUX4];
    let om_aux4 = EF::ONE.sub(aux4);

    let m_bf = q_lo_b20.mul(om_b1).mul(om_b0); // deg 5 (mode 0, p4 = rot!)
    let m_io = q_lo_b20.mul(b0); // deg 4 (mode 1 IO_LO, mode 3 IO_HI)
    let m_io_reset = m_io.mul(om_aux4); // deg 5 (p4=0)
    let m_io_me = m_io.mul(aux4); // deg 5 (p4=1, fused M_E!)
    let m_io_lo_me = m_io_me.mul(om_b1); // deg 6 (mode 1, p4=1)
    let m_io_hi_me = m_io_me.mul(b1); // deg 6 (mode 3, p4=1: Merkle3 compress3 + M_E!)
    let m_sqz = q_lo_b20.mul(b1).mul(om_b0).mul(aux4); // deg 6 (mode 2, p4=1)
    let q_keep_s = q_lo_b21.add(q_lo_b20.mul(om_b0)); // deg 4 (modes 0, 2, 4, 5, 6, 7 preserve S[0..16]!)

    let m_dm_add = q_lo_b21.mul(om_b1).mul(om_b0); // deg 5 (mode 4)
    let m_ef = q_lo_b21.mul(om_b1).mul(b0); // deg 5 (mode 5)
    let m_unpack = q_lo_b21.mul(b1).mul(om_b0); // deg 5 (mode 6)
    let m_lane = q_lo_b21.mul(b1).mul(b0); // deg 5 (mode 7)

    let q_tbl = q_other.mul(b3).mul(om_b2); // deg 3 (mode 8)
    let q_hi_b21 = q_other.mul(b3).mul(b2); // deg 3 (modes 12, 13, 14, 15)
    let q_u11_or_pub = q_hi_b21.mul(om_b1); // deg 4 (modes 12 U11, 13 PUB)
    let q_const_or_pad = q_hi_b21.mul(b1); // deg 4 (modes 14 CONST, 15 PAD)
    let m_const = q_const_or_pad.mul(om_b0); // deg 5 (mode 14 CONST)

    // 2. Group A (`10 + 16 = 26` constraints, deg <= 8): fused `q_fr` + `m_io_lo_me` + `m_io_hi_me` sharing ONE `M_E`!
    let mut f_sum = EF::ZERO;
    let mut f_idx_sum = EF::ZERO;
    for k in 0..8 {
        let fk = w[16 + k];
        f_sum = f_sum.add(fk);
        f_idx_sum = f_idx_sum.add(fk.scale(F(k as u64)));
        push_c(&mut acc, &mut ap, alpha, q_fr.mul(fk.mul(EF::ONE.sub(fk))));
    }
    push_c(&mut acc, &mut ap, alpha, q_fr.mul(f_sum.sub(EF::ONE)));
    push_c(&mut acc, &mut ap, alpha, q_fr.mul(f_idx_sum.sub(p[0])));

    let q_me_all = q_fr.add(m_io_me);
    let mut t_me = [EF::ZERO; T];
    for j in 0..T {
        let mut rc_j = EF::ZERO;
        for k in 0..4 {
            rc_j = rc_j.add(w[16 + k].scale(RC_INIT[k][j]));
            rc_j = rc_j.add(w[20 + k].scale(RC_FINAL[k][j]));
        }
        let sb = sbox7_ef(w[j].add(rc_j));
        let s_lo_j = if j < 11 { w[j].add(w[16 + j]) } else { w[j] };
        let s_hi_j = if j < 11 {
            w[j]
        } else if j < 15 {
            w[16 + (j - 11)]
        } else {
            EF::from_base(DOMAIN_NODE_3)
        };
        t_me[j] = q_fr
            .mul(sb)
            .add(m_io_lo_me.mul(s_lo_j))
            .add(m_io_hi_me.mul(s_hi_j));
    }
    apply_me_ef(&mut t_me);
    for j in 0..T {
        push_c(&mut acc, &mut ap, alpha, q_me_all.mul(w_next[j]).sub(t_me[j]));
    }

    // 3. Group B (`29` constraints, deg <= 8): `q_pr13` (13 partial rounds in 1 row)
    let p_hi = p[0];
    let p_lo = EF::ONE.sub(p_hi);
    let mut s = [EF::ZERO; T];
    s.copy_from_slice(&w[0..T]);
    for k in 0..13 {
        let y_k = w[16 + k];
        let rc_k = p_lo.scale(RC_INT[k]).add(p_hi.scale(RC_INT[13 + k]));
        let sb = sbox7_ef(s[0].add(rc_k));
        push_c(&mut acc, &mut ap, alpha, q_pr13.mul(y_k.sub(sb)));
        s[0] = y_k;
        apply_mi_ef(&mut s);
    }
    for j in 0..T {
        push_c(&mut acc, &mut ap, alpha, q_pr13.mul(w_next[j].sub(s[j])));
    }

    // 4. Group C (`16 + 8 = 24` constraints, deg <= 8):
    //    - `m_io_reset` (`p4=0` on IO_LO/IO_HI): state load without `M_E`
    //    - `m_io_hi_me` (`p4=1` on IO_HI): fused 3-ary Merkle trit-mux (`t1=w[20], t2=w[21]`, `cur=w[22..27]`)!
    for j in 0..11 {
        let rhs = om_b1.mul(w[16 + j]);
        push_c(&mut acc, &mut ap, alpha, m_io_reset.mul(w_next[j].sub(rhs)));
    }
    for j in 0..5 {
        let rhs = b1.mul(w[16 + j]);
        push_c(&mut acc, &mut ap, alpha, m_io_reset.mul(w_next[11 + j].sub(rhs)));
    }
    let t1 = w[20];
    let t2 = w[21];
    let t0 = EF::ONE.sub(t1).sub(t2);
    push_c(&mut acc, &mut ap, alpha, m_io_hi_me.mul(t1.mul(EF::ONE.sub(t1))));
    push_c(&mut acc, &mut ap, alpha, m_io_hi_me.mul(t2.mul(EF::ONE.sub(t2))));
    push_c(&mut acc, &mut ap, alpha, m_io_hi_me.mul(t1.mul(t2)));
    for j in 0..5 {
        let ch0 = w[j];
        let ch1 = w[5 + j];
        let ch2 = if j == 0 { w[10] } else { w[15 + j] };
        let cur = w[22 + j];
        let sel = t0.mul(ch0).add(t1.mul(ch1)).add(t2.mul(ch2));
        push_c(&mut acc, &mut ap, alpha, m_io_hi_me.mul(sel.sub(cur)));
    }

    // 5. Group D (`12 + 16 = 28` constraints, deg <= 7): `MODE_SQZ` (`p4=1`) + `q_keep_s` (`S_next == S` on modes 0,2,4,5,6,7!)
    for j in 0..12 {
        push_c(&mut acc, &mut ap, alpha, m_sqz.mul(w[16 + j].sub(w[j])));
    }
    for j in 0..T {
        push_c(&mut acc, &mut ap, alpha, q_keep_s.mul(w_next[j].sub(w[j])));
    }

    // 6. Group E (`3 + 3 + 6 = 12` constraints, deg <= 8): `MODE_EF`, `MODE_BF (p4 = rot!)`, `MODE_DM_ADD`!
    let a = [w[16], w[17], w[18]];
    let b = [w[19], w[20], w[21]];
    let c = [w[22], w[23], w[24]];
    let d = [w[25], w[26], w[27]];
    let w7 = F(W);
    let ab = [
        a[0].mul(b[0]).add(a[1].mul(b[2]).add(a[2].mul(b[1])).scale(w7)),
        a[0].mul(b[1]).add(a[1].mul(b[0])).add(a[2].mul(b[2]).scale(w7)),
        a[0].mul(b[2]).add(a[1].mul(b[1])).add(a[2].mul(b[0])),
    ];
    for t in 0..3 {
        push_c(&mut acc, &mut ap, alpha, m_ef.mul(d[t].sub(ab[t].add(c[t]))));
    }
    let amb = [a[0].sub(b[0]), a[1].sub(b[1]), a[2].sub(b[2])];
    let c_amb = [
        c[0].mul(amb[0]).add(c[1].mul(amb[2]).add(c[2].mul(amb[1])).scale(w7)),
        c[0].mul(amb[1]).add(c[1].mul(amb[0])).add(c[2].mul(amb[2]).scale(w7)),
        c[0].mul(amb[2]).add(c[1].mul(amb[1])).add(c[2].mul(amb[0])),
    ];
    for t in 0..3 {
        // `d = (a + b) + (c * p[4]) * (a - b)` (deg 5 + 3 = 8, `+ eq_tau = 9 == DEG_ZC`!)
        push_c(&mut acc, &mut ap, alpha, m_bf.mul(d[t].sub(a[t].add(b[t]).add(c_amb[t].mul(aux4)))));
    }
    // `MODE_DM_ADD` (`mode 4`): `a = S[0..3] + b`, `d = [S[3]+c[0], S[4]+c[1], 0]`
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(a[0].sub(w[0].add(b[0]))));
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(a[1].sub(w[1].add(b[1]))));
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(a[2].sub(w[2].add(b[2]))));
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(d[0].sub(w[3].add(c[0]))));
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(d[1].sub(w[4].add(c[1]))));
    push_c(&mut acc, &mut ap, alpha, m_dm_add.mul(d[2]));

    // 7. Group F (`3` constraints, deg <= 7): `MODE_LANE` (`d[t] = a[t]*b[t] + c[t]`)
    for t in 0..3 {
        push_c(&mut acc, &mut ap, alpha, m_lane.mul(d[t].sub(a[t].mul(b[t]).add(c[t]))));
    }

    // 8. Group G (`9` constraints, deg <= 6): `MODE_UNPACK`
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(b[0].sub(a[0])));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(c[0].sub(a[1])));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(d[0].sub(a[2])));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(b[1]));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(b[2]));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(c[1]));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(c[2]));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(d[1]));
    push_c(&mut acc, &mut ap, alpha, m_unpack.mul(d[2]));

    // 9. Group H (`6` constraints, deg <= 6): `MODE_CONST` (`14`) & `MODE_PAD` (`15`)
    //    `CONST (b0=0)`: `d==p[0..3]`, `w[0..3]=(1,-1,-1)`; `PAD (b0=1)`: `w[0..3]=(1,1,1)`
    for t in 0..3 {
        push_c(&mut acc, &mut ap, alpha, m_const.mul(d[t].sub(p[t])));
    }
    push_c(&mut acc, &mut ap, alpha, q_const_or_pad.mul(w[0].sub(EF::ONE)));
    push_c(&mut acc, &mut ap, alpha, q_const_or_pad.mul(w[1].add(EF::ONE).sub(b0.scale(F(2)))));
    push_c(&mut acc, &mut ap, alpha, q_const_or_pad.mul(w[2].add(EF::ONE).sub(b0.scale(F(2)))));

    // 10. Group I (`6` constraints, deg <= 5): `MODE_U11` (`12`) & `MODE_PUB` (`13`):
    //     `d == a`, `w[0] == -2*(1-b0)`, `w[1] == 1`, `w[2] == 1`
    for t in 0..3 {
        push_c(&mut acc, &mut ap, alpha, q_u11_or_pub.mul(d[t].sub(a[t])));
    }
    push_c(&mut acc, &mut ap, alpha, q_u11_or_pub.mul(w[0].add(om_b0.scale(F(2)))));
    push_c(&mut acc, &mut ap, alpha, q_u11_or_pub.mul(w[1].sub(EF::ONE)));
    push_c(&mut acc, &mut ap, alpha, q_u11_or_pub.mul(w[2].sub(EF::ONE)));

    // 11. Group J (`12` constraints, deg <= 4): `MODE_TBL` (`rows 0..511`, `4*row_lo9 + s`)
    let r4 = row_lo9.scale(F(4));
    for s_idx in 0..4 {
        let base = 16 + 3 * s_idx;
        let expected = r4.add_base(F(s_idx as u64));
        push_c(&mut acc, &mut ap, alpha, q_tbl.mul(w[base].sub(expected)));
        push_c(&mut acc, &mut ap, alpha, q_tbl.mul(w[base + 1]));
        push_c(&mut acc, &mut ap, alpha, q_tbl.mul(w[base + 2]));
    }

    acc
}

/// Evaluate the unified 4-frac GKR-LogUp leaf `(P_leaf, Q_leaf)` at `(w, p)`.
///
/// Exact degrees: `deg(Q_leaf) = 6` (`+ eq_leaf = 7`), `deg(P_leaf) = 8` (`+ eq_leaf = 9 == L1P_DEG_ZC`).
pub fn eval_l1p_leaf(
    w: &[EF; L1P_N_COLS_W],
    p: &[EF; L1P_N_COLS_P],
    beta: EF,
    gamma: EF,
) -> (EF, EF) {
    let g2 = gamma.square();
    let g3 = g2.mul(gamma);
    let g4 = g3.mul(gamma);

    let q_other = EF::ONE.sub(p[P_Q_FR]).sub(p[P_Q_PR13]);
    let b0 = w[28];
    let b1 = w[29];
    let b2 = w[30];
    let b3 = w[31];
    let om_b0 = EF::ONE.sub(b0);
    let om_b1 = EF::ONE.sub(b1);
    let om_b2 = EF::ONE.sub(b2);

    // Tags: deg = [2, 1, 1, 2] -> deg(Q_leaf) = 6
    let tag = [
        EF::ONE.add(b3).add(b3.mul(b0)),
        EF::ONE.add(b3),
        EF::ONE.add(b3),
        EF::ONE.add(b3.mul(om_b2)),
    ];

    // Numerators: deg = [4, 3, 3, 4] -> deg(P_leaf) = 8 (`+ eq_leaf = 9 == L1P_DEG_ZC`)
    let b1_omb0 = b1.mul(om_b0);
    let f0 = b1_omb0
        .mul(om_b2)
        .scale(F(3))
        .add(b2.mul(om_b1).mul(om_b0).scale(F(2)))
        .sub(EF::ONE);
    let f1 = b1_omb0.scale(F(2)).sub(EF::ONE);
    let f2 = b1_omb0.scale(F(2)).sub(EF::ONE);
    let f3_lo = EF::ONE.sub(b0.scale(F(2))).add(b1_omb0);
    let num = [
        q_other.mul(b3.mul(w[0]).add(f0)),
        q_other.mul(b3.mul(w[1]).add(f1)),
        q_other.mul(b3.mul(w[2]).add(f2)),
        q_other.mul(b2.mul(p[P_AUX4]).add(om_b2.mul(b3.mul(w[3]).add(f3_lo)))),
    ];

    let mut den = [EF::ZERO; 4];
    for s in 0..4 {
        let base = 16 + 3 * s;
        let tup = tag[s]
            .add(gamma.mul(p[s]))
            .add(g2.mul(w[base]))
            .add(g3.mul(w[base + 1]))
            .add(g4.mul(w[base + 2]));
        den[s] = beta.sub(tup);
    }

    let d01 = den[0].mul(den[1]);
    let d23 = den[2].mul(den[3]);
    let q_leaf = d01.mul(d23);
    let p_leaf = num[0]
        .mul(den[1])
        .add(num[1].mul(den[0]))
        .mul(d23)
        .add(num[2].mul(den[3]).add(num[3].mul(den[2])).mul(d01));
    (p_leaf, q_leaf)
}

/// Evaluate combined `L1_PLONK` Zerocheck integrand at `(w, w_next, p, r_zc)` matching `outer_gkr4.rs`
/// & `gkr4_cashvm.mjs` bit-for-bit!
///
/// Bridge: `gamma = betaLu`, `beta = -(gammaLu + 1)`, `lam_lu = -lam_gkr`,
/// `p_gkr = -P_leaf`, `q_gkr = Q_leaf` -> `p_gkr + lam_gkr * q_gkr = -(P_leaf + lam_lu * Q_leaf)`.
pub fn eval_l1p_combined(
    w: &[EF; L1P_N_COLS_W],
    w_next: &[EF; L1P_N_NEXT_W],
    p: &[EF; L1P_N_COLS_P],
    r_zc: &[EF],
    eq_tau: EF,
    eq_leaf: EF,
    alpha: EF,
    alpha_lu: EF,
    beta: EF,
    gamma: EF,
    lam_lu: EF,
) -> EF {
    let row_lo9 = eval_row_lo9(r_zc);
    let air = eval_l1p_air(w, w_next, p, row_lo9, alpha);
    let (pl, ql) = eval_l1p_leaf(w, p, beta, gamma);
    eq_tau
        .mul(air)
        .add(alpha_lu.mul(eq_leaf.mul(pl.add(lam_lu.mul(ql)))))
}

pub fn pub_stmt_16_to_bytes(words: &[F; 16]) -> [u8; 128] {
    let mut out = [0u8; 128];
    for i in 0..16 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].0.to_le_bytes());
    }
    out
}

/// Public-statement fraction matching `eval_l1p_leaf` (`TAG_PUB = 3`, `d_i = beta - (3 + gamma*i + gamma^2*w_i)`).
pub fn eval_l1p_pub_pq(pub_words: &[F; 16], beta: EF, gamma: EF) -> (EF, EF) {
    let g2 = gamma.square();
    let mut p_acc = EF::ZERO;
    let mut q_acc = EF::ONE;
    for i in 0..16 {
        let tup = EF::from_base(F(L1P_TAG_PUB))
            .add(gamma.scale(F(i as u64)))
            .add(g2.scale(pub_words[i]));
        let d = beta.sub(tup);
        p_acc = p_acc.mul(d).add(q_acc);
        q_acc = q_acc.mul(d);
    }
    (p_acc, q_acc)
}

/// Build the `N = w_rows.len()` concrete `(P_leaf, Q_leaf)` leaves from `(w_rows, p_rows)`.
/// Note: for `outer_gkr4.rs` (`gkr4_cashvm.mjs`), negate `p_out` (`p_gkr[r] = p_out[r].neg()`).
pub fn build_l1p_gkr_leaves(
    w_rows: &[[F; L1P_N_COLS_W]],
    p_rows: &[[F; L1P_N_COLS_P]],
    beta: EF,
    gamma: EF,
) -> (Vec<EF>, Vec<EF>) {
    let n_rows = w_rows.len();
    assert!(n_rows.is_power_of_two() && n_rows >= L1P_U11_ROWS);
    assert_eq!(p_rows.len(), n_rows);
    let g2 = gamma.square();
    let g3 = g2.mul(gamma);
    let g4 = g3.mul(gamma);
    let mut p_out = vec![EF::ZERO; n_rows];
    let mut q_out = vec![EF::ZERO; n_rows];
    for r in 0..n_rows {
        let w = &w_rows[r];
        let p = &p_rows[r];
        let q_other = F::ONE.sub(p[P_Q_FR]).sub(p[P_Q_PR13]);
        let b0 = w[28];
        let b1 = w[29];
        let b2 = w[30];
        let b3 = w[31];
        let om_b0 = F::ONE.sub(b0);
        let om_b1 = F::ONE.sub(b1);
        let om_b2 = F::ONE.sub(b2);

        let tag = [
            F::ONE.add(b3).add(b3.mul(b0)),
            F::ONE.add(b3),
            F::ONE.add(b3),
            F::ONE.add(b3.mul(om_b2)),
        ];
        let b1_omb0 = b1.mul(om_b0);
        let f0 = b1_omb0
            .mul(om_b2)
            .mul(F(3))
            .add(b2.mul(om_b1).mul(om_b0).mul(F(2)))
            .sub(F::ONE);
        let f1 = b1_omb0.mul(F(2)).sub(F::ONE);
        let f2 = b1_omb0.mul(F(2)).sub(F::ONE);
        let f3_lo = F::ONE.sub(b0.add(b0)).add(b1_omb0);
        let num = [
            q_other.mul(b3.mul(w[0]).add(f0)),
            q_other.mul(b3.mul(w[1]).add(f1)),
            q_other.mul(b3.mul(w[2]).add(f2)),
            q_other.mul(b2.mul(p[P_AUX4]).add(om_b2.mul(b3.mul(w[3]).add(f3_lo)))),
        ];

        let mut den = [EF::ZERO; 4];
        for s in 0..4 {
            let base = 16 + 3 * s;
            let tup = EF::from_base(tag[s])
                .add(gamma.scale(p[s]))
                .add(g2.scale(w[base]))
                .add(g3.scale(w[base + 1]))
                .add(g4.scale(w[base + 2]));
            den[s] = beta.sub(tup);
        }
        let d01 = den[0].mul(den[1]);
        let d23 = den[2].mul(den[3]);
        q_out[r] = d01.mul(d23);
        p_out[r] = den[1]
            .scale(num[0])
            .add(den[0].scale(num[1]))
            .mul(d23)
            .add(den[3].scale(num[2]).add(den[2].scale(num[3])).mul(d01));
    }
    (p_out, q_out)
}

// ========================================================================= Static Circuit + Witness Builder

/// Handle to a 3-word tuple wire `(F, F, F)` inside an `L1_PLONK` circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Wire3(pub u32);

/// Prover trace (`Tree_w` = `32,768 × 32` + `Tree_pre` = `32,768 × 8` + `PubStmt16`).
#[derive(Clone)]
pub struct L1PlonkTrace {
    pub log_rows: usize,
    pub w_rows: Vec<[F; L1P_N_COLS_W]>,
    pub p_rows: Vec<[F; L1P_N_COLS_P]>,
    pub pub_words: [F; 16],
    pub used_rows: usize,
    pub num_wires: usize,
}

/// Wire definition metadata tracked during circuit construction.
#[derive(Clone, Copy, Debug)]
struct WireMeta {
    def_row: usize,
    def_slot: usize,
    /// `0`: `p[P_AUX4]` at `def_row` is backpatched with exact arbitrary `fanout`.
    /// `1`: fixed `+1` fanout (`UNPACK` ports 1, 2).
    /// `2`: fixed `+2` fanout (`SQZ_WIT4` ports 0..3).
    fixed_fanout: u8,
    val: [F; 3],
    fanout: u64,
}

// Test-only: record mismatching values instead of stopping in the builder, so that
// `verify_l1_plonk_trace_direct` (the circuit constraints) gives the verdict on a changed trace.
#[cfg(test)]
thread_local! {
    static RECORD_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with the builder's own value checks switched off (tests only).
#[cfg(test)]
pub(crate) fn with_record_only<R>(f: impl FnOnce() -> R) -> R {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            RECORD_ONLY.with(|c| c.set(false));
        }
    }
    let _reset = Reset;
    RECORD_ONLY.with(|c| c.set(true));
    f()
}

/// `true` outside `with_record_only`; always `true` in non-test builds.
#[inline]
pub(crate) fn host_checks() -> bool {
    #[cfg(test)]
    {
        !RECORD_ONLY.with(|c| c.get())
    }
    #[cfg(not(test))]
    {
        true
    }
}

/// Simultaneous circuit + witness builder for `32w + 8p` `L1_PLONK`.
///
/// **Static-Topology Invariant:** `p_rows` (`Tree_pre`, `RT_PRE`) depends ONLY on the circuit
/// topology and NEVER on witness values (`fib` and `rollup` produce bit-for-bit identical `p_rows`!).
pub struct L1PlonkBuilder {
    log_rows: usize,
    n_rows: usize,
    w_rows: Vec<[F; L1P_N_COLS_W]>,
    p_rows: Vec<[F; L1P_N_COLS_P]>,
    pub_words: [F; 16],
    wires: Vec<WireMeta>,
    u11_counts: [u64; 2048],
    cur_state: [F; T],
    sponge_live: bool,
    last_row_kept_s: bool,
    pub zero: Wire3,
    pub one: Wire3,
    pub neg_one: Wire3,
    pub ef_x: Wire3,
    pub ef_x2: Wire3,
    w012_const: Wire3,
    w012_u11: Wire3,
    w012_pub: Wire3,
    w012_pad: Wire3,
}

#[inline]
fn set_mode_bits(w: &mut [F; L1P_N_COLS_W], p: &mut [F; L1P_N_COLS_P], code: u64) {
    p[P_MODE] = F(code);
    w[28] = F(code & 1);
    w[29] = F((code >> 1) & 1);
    w[30] = F((code >> 2) & 1);
    w[31] = F((code >> 3) & 1);
}

impl L1PlonkBuilder {
    pub fn new(pub_words: [F; 16]) -> Self {
        Self::new_with_log_rows(L1P_LOG_ROWS, pub_words)
    }

    pub fn new_with_log_rows(log_rows: usize, pub_words: [F; 16]) -> Self {
        assert!(log_rows >= 10 && log_rows <= 20);
        let n_rows = 1usize << log_rows;
        let mut w_rows = Vec::with_capacity(n_rows);
        let mut p_rows = Vec::with_capacity(n_rows);
        // Rows 0..512: `MODE_TBL` (`2,048` `T_U11` values `0..2047`)
        for r in 0..L1P_U11_ROWS {
            let mut w = [F::ZERO; L1P_N_COLS_W];
            let mut p = [F::ZERO; L1P_N_COLS_P];
            set_mode_bits(&mut w, &mut p, MODE_TBL);
            for s in 0..4 {
                w[16 + 3 * s] = F((4 * r + s) as u64);
            }
            w_rows.push(w);
            p_rows.push(p);
        }
        let mut b = Self {
            log_rows,
            n_rows,
            w_rows,
            p_rows,
            pub_words,
            wires: Vec::with_capacity(n_rows * 2),
            u11_counts: [0u64; 2048],
            cur_state: [F::ZERO; T],
            sponge_live: false,
            last_row_kept_s: false,
            zero: Wire3(0),
            one: Wire3(0),
            neg_one: Wire3(0),
            ef_x: Wire3(0),
            ef_x2: Wire3(0),
            w012_const: Wire3(0),
            w012_u11: Wire3(0),
            w012_pub: Wire3(0),
            w012_pad: Wire3(0),
        };
        b.zero = b.const3([F::ZERO, F::ZERO, F::ZERO]);
        b.one = b.const3([F::ONE, F::ZERO, F::ZERO]);
        b.neg_one = b.const3([F::ONE.neg(), F::ZERO, F::ZERO]);
        b.ef_x = b.const3([F::ZERO, F::ONE, F::ZERO]);
        b.ef_x2 = b.const3([F::ZERO, F::ZERO, F::ONE]);
        b.w012_const = b.const3([F::ONE, F::ONE.neg(), F::ONE.neg()]);
        b.w012_u11 = b.const3([F(2).neg(), F::ONE, F::ONE]);
        b.w012_pub = b.const3([F::ZERO, F::ONE, F::ONE]);
        b.w012_pad = b.const3([F::ONE, F::ONE, F::ONE]);
        b
    }

    #[inline]
    pub fn used_rows(&self) -> usize {
        self.w_rows.len()
    }

    #[inline]
    pub fn val(&self, w: Wire3) -> [F; 3] {
        self.wires[w.0 as usize].val
    }

    #[inline]
    pub fn val_f(&self, w: Wire3) -> F {
        self.wires[w.0 as usize].val[0]
    }

    #[inline]
    pub fn val_ef(&self, w: Wire3) -> EF {
        EF(self.wires[w.0 as usize].val)
    }

    fn alloc_row(&mut self, keeps_s: bool) -> usize {
        let r = self.w_rows.len();
        assert!(
            r < self.n_rows - 1,
            "L1_PLONK row overflow: used {} >= max {} (last row reserved for padding)",
            r,
            self.n_rows - 1
        );
        let mut w = [F::ZERO; L1P_N_COLS_W];
        w[0..T].copy_from_slice(&self.cur_state);
        self.w_rows.push(w);
        self.p_rows.push([F::ZERO; L1P_N_COLS_P]);
        self.last_row_kept_s = keeps_s;
        r
    }

    fn emit_pad_row(&mut self) {
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_PAD);
        self.w_rows[r][0] = F::ONE;
        self.w_rows[r][1] = F::ONE;
        self.w_rows[r][2] = F::ONE;
    }

    /// Before any `b3 = 1` row (`MODE_CONST`, `MODE_U11`, `MODE_PUB`, `MODE_PAD`) that sets `w[0..3]`
    /// to `target_w012` (and `w[3..16] = 0`), if the previous row constrained `w_next[0..16]` (`q_keep_s`
    /// or `dm_io_lo`), insert one `MODE_IO_LO(false, [target_w012, 0, 0, 0])` row to bridge `w_next` cleanly!
    fn break_s_chain_for_b3(&mut self, target_w012: Wire3) {
        assert!(!self.sponge_live, "b3=1 row (const3/u11/pub/pad) called while sponge state is live!");
        if self.last_row_kept_s {
            let z = self.zero;
            let r = self.alloc_row(false);
            set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_IO_LO);
            self.p_rows[r][P_AUX4] = F::ZERO;
            self.use_wire(r, 0, target_w012);
            self.use_wire(r, 1, z);
            self.use_wire(r, 2, z);
            self.use_wire(r, 3, z);
            let mut next_s = [F::ZERO; T];
            next_s[0..3].copy_from_slice(&self.val(target_w012));
            self.cur_state = next_s;
        }
    }

    /// Mark sponge state as idle (safe to emit `b3=1` rows: `const3`, `witness_u12`, `range_u12`, `pub_consume`).
    #[inline]
    pub fn end_sponge(&mut self) {
        self.sponge_live = false;
    }

    #[inline]
    pub fn cur_state(&self) -> [F; T] {
        self.cur_state
    }

    /// Define a wire at `(row, slot)`. `fixed_fanout == 0` -> arbitrary `p[4]` fanout;
    /// `fixed_fanout == 1` -> fixed `+1` (`UNPACK` ports 1..2); `fixed_fanout == 2` -> fixed `+2` (`SQZ_WIT4`).
    fn def_wire(&mut self, row: usize, slot: usize, val: [F; 3], fixed_fanout: u8) -> Wire3 {
        let id = self.wires.len() as u32;
        self.wires.push(WireMeta {
            def_row: row,
            def_slot: slot,
            fixed_fanout,
            val,
            fanout: 0,
        });
        let base = 16 + 3 * slot;
        self.w_rows[row][base..base + 3].copy_from_slice(&val);
        self.p_rows[row][slot] = F(id as u64);
        Wire3(id)
    }

    /// Bind an existing wire as a read (`mult = -1`) at `(row, slot)`.
    fn use_wire(&mut self, row: usize, slot: usize, wire: Wire3) {
        let entry = &mut self.wires[wire.0 as usize];
        entry.fanout += 1;
        let val = entry.val;
        let base = 16 + 3 * slot;
        self.w_rows[row][base..base + 3].copy_from_slice(&val);
        self.p_rows[row][slot] = F(wire.0 as u64);
    }

    /// Promote a fixed-fanout wire (`SQZ_WIT4` `+2` or `UNPACK` `+1`) to an arbitrary-fanout wire (`1` `EF_FMA` copy row).
    pub fn promote(&mut self, w: Wire3) -> Wire3 {
        if self.wires[w.0 as usize].fixed_fanout == 0 {
            return w;
        }
        let one = self.one;
        let z = self.zero;
        self.ef_fma(w, one, z)
    }

    /// Create a preprocessed constant `Wire3 = (k0, k1, k2)` (`MODE_CONST = 14`, `1` row, arbitrary fanout!).
    /// Must be called while `sponge_live == false` (`b3 = 1` overwrites `w[0..3]`).
    pub fn const3(&mut self, k: [F; 3]) -> Wire3 {
        let tgt = self.w012_const;
        self.break_s_chain_for_b3(tgt);
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_CONST);
        self.w_rows[r][0] = F::ONE;
        self.w_rows[r][1] = F::ONE.neg();
        self.w_rows[r][2] = F::ONE.neg();
        self.p_rows[r][0] = k[0];
        self.p_rows[r][1] = k[1];
        self.p_rows[r][2] = k[2];
        self.def_wire(r, 3, k, 0)
    }

    #[inline]
    pub fn const_f(&mut self, x: F) -> Wire3 {
        self.const3([x, F::ZERO, F::ZERO])
    }

    #[inline]
    pub fn const_ef(&mut self, x: EF) -> Wire3 {
        self.const3(x.0)
    }

    /// Introduce 4 unconstrained prover witness `Wire3`s in a SINGLE row (`MODE_SQZ_WIT4`, `p[4]=0`)!
    /// Preserves `S[0..16]`. Fixed fanouts are **`[+2, +1, +1, +2]`** (slots 0,3 = `+2`; slots 1,2 = `+1`)!
    pub fn witness3_batch4(&mut self, vals: [[F; 3]; 4]) -> [Wire3; 4] {
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_SQZ_WIT4);
        self.p_rows[r][P_AUX4] = F::ZERO;
        [
            self.def_wire(r, 0, vals[0], 2),
            self.def_wire(r, 1, vals[1], 1),
            self.def_wire(r, 2, vals[2], 1),
            self.def_wire(r, 3, vals[3], 2),
        ]
    }

    /// Introduce 1 witness `Wire3` (slot 0: fixed `+2` fanout; call `promote()` if read > 2 times).
    pub fn witness_ef(&mut self, val: EF) -> Wire3 {
        let [w0, _, _, _] = self.witness3_batch4([val.0, [F::ZERO; 3], [F::ZERO; 3], [F::ZERO; 3]]);
        w0
    }

    /// `MODE_BF`: WHIR butterfly `d = (a + b) + (c * rot) * (a - b)` in `EF = F[X]/(X^3 - 7)` (`1` row, `p[4] = rot`,
    /// fixed `+1` fanout on `d`, preserves `S`!).
    pub fn bf_step(&mut self, a: Wire3, b: Wire3, c: Wire3, rot: F) -> Wire3 {
        let va = self.val_ef(a);
        let vb = self.val_ef(b);
        let vc = self.val_ef(c).scale(rot);
        let out = va.add(vb).add(vc.mul(va.sub(vb)));
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_BF);
        self.p_rows[r][P_AUX4] = rot;
        self.use_wire(r, 0, a);
        self.use_wire(r, 1, b);
        self.use_wire(r, 2, c);
        self.def_wire(r, 3, out.0, 1)
    }

    /// `MODE_DM_ADD` (`mode 4`): Fused 1-row Davies-Meyer squeeze + feed-forward!
    /// Reads `p0` (Port 1, `-1`) and `p1` (Port 2, `-1`), preserves `S[0..16]`, and returns:
    /// - `cur_a = S[0..3] + p0` (Port 0, fixed `+1` fanout!)
    /// - `cur_b = [S[3] + p1[0], S[4] + p1[1], 0]` (Port 3, arbitrary `p[4]` fanout!)
    pub fn dm_add(&mut self, p0: Wire3, p1: Wire3) -> (Wire3, Wire3) {
        let vp0 = self.val(p0);
        let vp1 = self.val(p1);
        let ca = [
            self.cur_state[0].add(vp0[0]),
            self.cur_state[1].add(vp0[1]),
            self.cur_state[2].add(vp0[2]),
        ];
        let cb = [
            self.cur_state[3].add(vp1[0]),
            self.cur_state[4].add(vp1[1]),
            F::ZERO,
        ];
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_DM_ADD);
        let wa = self.def_wire(r, 0, ca, 1);
        self.use_wire(r, 1, p0);
        self.use_wire(r, 2, p1);
        let wb = self.def_wire(r, 3, cb, 0);
        (wa, wb)
    }

    /// `MODE_EF`: `d = a * b + c` in `EF = F[X]/(X^3 - 7)` (`1` row, arbitrary fanout on `d`, preserves `S`!).
    pub fn ef_fma(&mut self, a: Wire3, b: Wire3, c: Wire3) -> Wire3 {
        let out = self.val_ef(a).mul(self.val_ef(b)).add(self.val_ef(c));
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_EF);
        self.use_wire(r, 0, a);
        self.use_wire(r, 1, b);
        self.use_wire(r, 2, c);
        self.def_wire(r, 3, out.0, 0)
    }

    #[inline]
    pub fn ef_mul(&mut self, a: Wire3, b: Wire3) -> Wire3 {
        let z = self.zero;
        self.ef_fma(a, b, z)
    }

    #[inline]
    pub fn ef_add(&mut self, a: Wire3, b: Wire3) -> Wire3 {
        let one = self.one;
        self.ef_fma(a, one, b)
    }

    #[inline]
    pub fn ef_sub(&mut self, a: Wire3, b: Wire3) -> Wire3 {
        let neg = self.neg_one;
        self.ef_fma(b, neg, a)
    }

    #[inline]
    pub fn ef_neg(&mut self, a: Wire3) -> Wire3 {
        let neg = self.neg_one;
        let z = self.zero;
        self.ef_fma(a, neg, z)
    }

    /// Assert `a * b + c == d` in `EF` (`1` row, `p[4] = -1`!).
    #[track_caller]
    pub fn assert_ef_fma_eq(&mut self, a: Wire3, b: Wire3, c: Wire3, d: Wire3) {
        let lhs = self.val_ef(a).mul(self.val_ef(b)).add(self.val_ef(c));
        if host_checks() {
            assert_eq!(lhs, self.val_ef(d), "assert_ef_fma_eq failed: {:?} != {:?}", lhs, self.val_ef(d));
        }
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_EF);
        self.use_wire(r, 0, a);
        self.use_wire(r, 1, b);
        self.use_wire(r, 2, c);
        self.use_wire(r, 3, d);
        self.p_rows[r][P_AUX4] = F::ONE.neg();
    }

    #[inline]
    #[track_caller]
    pub fn assert_eq(&mut self, a: Wire3, b: Wire3) {
        let one = self.one;
        let z = self.zero;
        self.assert_ef_fma_eq(a, one, z, b);
    }

    #[inline]
    pub fn assert_zero(&mut self, a: Wire3) {
        let z = self.zero;
        self.assert_eq(a, z);
    }

    /// Verified `EF` inverse `inv = a^{-1}` (`a * inv + 0 == 1`, returns arbitrary-fanout wire!).
    pub fn ef_inv(&mut self, a: Wire3) -> Wire3 {
        let inv_raw = self.witness_ef(self.val_ef(a).inv());
        let inv = self.promote(inv_raw);
        let z = self.zero;
        let one = self.one;
        self.assert_ef_fma_eq(a, inv, z, one);
        inv
    }

    /// `MODE_LANE`: `d[t] = a[t] * b[t] + c[t]` (`t = 0, 1, 2`, `1` row, arbitrary fanout on `d`!).
    pub fn lane_fma(&mut self, a: Wire3, b: Wire3, c: Wire3) -> Wire3 {
        let va = self.val(a);
        let vb = self.val(b);
        let vc = self.val(c);
        let out: [F; 3] = std::array::from_fn(|t| va[t].mul(vb[t]).add(vc[t]));
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_LANE);
        self.use_wire(r, 0, a);
        self.use_wire(r, 1, b);
        self.use_wire(r, 2, c);
        self.def_wire(r, 3, out, 0)
    }

    /// Assert `a[t] * b[t] + c[t] == d[t]` for all 3 lanes (`1` row, `p[4] = -1`!).
    pub fn assert_lane_fma_eq(&mut self, a: Wire3, b: Wire3, c: Wire3, d: Wire3) {
        let va = self.val(a);
        let vb = self.val(b);
        let vc = self.val(c);
        let vd = self.val(d);
        for t in 0..3 {
            if host_checks() {
                assert_eq!(va[t].mul(vb[t]).add(vc[t]), vd[t], "assert_lane_fma_eq failed lane {}", t);
            }
        }
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_LANE);
        self.use_wire(r, 0, a);
        self.use_wire(r, 1, b);
        self.use_wire(r, 2, c);
        self.use_wire(r, 3, d);
        self.p_rows[r][P_AUX4] = F::ONE.neg();
    }

    /// Assert `a[t] ∈ {0, 1}` for all 3 lanes (`a*a + 0 == a`, `1` row!).
    #[inline]
    pub fn assert_bool3(&mut self, a: Wire3) {
        let z = self.zero;
        self.assert_lane_fma_eq(a, a, z, a);
    }

    /// `MODE_UNPACK`: unpack `a = (x0, x1, x2)` -> `[b=(x0,0,0), c=(x1,0,0), d=(x2,0,0)]`.
    /// Note: `b` has fixed `+1` fanout, `c` has fixed `+1` fanout, `d` has arbitrary `p[4]` fanout!
    pub fn unpack3(&mut self, a: Wire3) -> [Wire3; 3] {
        let [x0, x1, x2] = self.val(a);
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_UNPACK);
        self.use_wire(r, 0, a);
        let w0 = self.def_wire(r, 1, [x0, F::ZERO, F::ZERO], 1);
        let w1 = self.def_wire(r, 2, [x1, F::ZERO, F::ZERO], 1);
        let w2 = self.def_wire(r, 3, [x2, F::ZERO, F::ZERO], 0);
        [w0, w1, w2]
    }

    /// Pack 3 base-F wires `(x0,0,0), (x1,0,0), (x2,0,0)` into `Wire3 = (x0, x1, x2)` (`2` `EF_FMA` rows!).
    /// Caller guarantees inputs are base-field (e.g. from `pub_consume`, `witness_u11`, `unpack3`, `const_f`).
    pub fn pack3(&mut self, x0: Wire3, x1: Wire3, x2: Wire3) -> Wire3 {
        debug_assert_eq!(self.val(x0)[1], F::ZERO);
        debug_assert_eq!(self.val(x0)[2], F::ZERO);
        debug_assert_eq!(self.val(x1)[1], F::ZERO);
        debug_assert_eq!(self.val(x1)[2], F::ZERO);
        debug_assert_eq!(self.val(x2)[1], F::ZERO);
        debug_assert_eq!(self.val(x2)[2], F::ZERO);
        let ex = self.ef_x;
        let ex2 = self.ef_x2;
        let t = self.ef_fma(x1, ex, x0);
        self.ef_fma(x2, ex2, t)
    }

    /// `MODE_U11`: create a fresh range-checked base-F wire `(v, 0, 0)` with `0 <= v < 2048` (`1` row, arbitrary fanout!).
    /// Must be called while `sponge_live == false` (`b3 = 1` overwrites `w[0..3]`).
    pub fn witness_u11(&mut self, v: u64) -> Wire3 {
        let tgt = self.w012_u11;
        self.break_s_chain_for_b3(tgt);
        assert!(v < L1P_U11_MAX, "witness_u11 out of range: {}", v);
        self.u11_counts[v as usize] += 1;
        let val = [F(v), F::ZERO, F::ZERO];
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_U11);
        self.w_rows[r][0] = F(2).neg();
        self.w_rows[r][1] = F::ONE;
        self.w_rows[r][2] = F::ONE;
        self.w_rows[r][16..19].copy_from_slice(&val);
        self.p_rows[r][0] = F::ZERO; // TAG_U11 id = 0
        self.def_wire(r, 3, val, 0)
    }

    /// `MODE_U11`: range-check an EXISTING base-F wire `w = (v, 0, 0)` in `0..2047` (`1` row, `p[4] = -1`!).
    /// Must be called while `sponge_live == false`.
    pub fn range_u11_check_wire(&mut self, w: Wire3) {
        let tgt = self.w012_u11;
        self.break_s_chain_for_b3(tgt);
        let val = self.val(w);
        if host_checks() {
            assert!(val[0].0 < L1P_U11_MAX && val[1] == F::ZERO && val[2] == F::ZERO, "range_u11 failed: {:?}", val);
        }
        self.u11_counts[(val[0].0 % L1P_U11_MAX) as usize] += 1;
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_U11);
        self.w_rows[r][0] = F(2).neg();
        self.w_rows[r][1] = F::ONE;
        self.w_rows[r][2] = F::ONE;
        self.w_rows[r][16..19].copy_from_slice(&val);
        self.p_rows[r][0] = F::ZERO;
        self.use_wire(r, 3, w);
        self.p_rows[r][P_AUX4] = F::ONE.neg();
    }

    /// `MODE_PUB`: consume `PubStmt16[idx]` via `TAG_PUB` LogUp (`1` row, arbitrary fanout!).
    /// Must be called while `sponge_live == false`.
    pub fn pub_consume(&mut self, idx: usize) -> Wire3 {
        let tgt = self.w012_pub;
        self.break_s_chain_for_b3(tgt);
        assert!(idx < 16);
        let val = [self.pub_words[idx], F::ZERO, F::ZERO];
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_PUB);
        self.w_rows[r][0] = F::ZERO;
        self.w_rows[r][1] = F::ONE;
        self.w_rows[r][2] = F::ONE;
        self.w_rows[r][16..19].copy_from_slice(&val);
        self.p_rows[r][0] = F(idx as u64);
        self.def_wire(r, 3, val, 0)
    }

    /// `MODE_IO_LO`:
    /// - `keep_and_me == false` (`p[4]=0`): reset `S_next = [ports[0..11], 0..0]` (no `M_E`).
    /// - `keep_and_me == true`  (`p[4]=1`): add `ports[0..11]` into `S[0..11]` AND apply initial `M_E` in 1 row!
    ///   Follow immediately with `dm_permute_body()` (`10` rows total!).
    pub fn dm_io_lo(&mut self, keep_and_me: bool, ports: [Wire3; 4]) {
        self.sponge_live = true;
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_IO_LO);
        self.p_rows[r][P_AUX4] = if keep_and_me { F::ONE } else { F::ZERO };
        let mut pvals = [F::ZERO; 12];
        for s in 0..4 {
            self.use_wire(r, s, ports[s]);
            let v = self.val(ports[s]);
            pvals[3 * s..3 * s + 3].copy_from_slice(&v);
        }
        let mut next_s = [F::ZERO; T];
        for j in 0..11 {
            next_s[j] = if keep_and_me { self.cur_state[j].add(pvals[j]) } else { pvals[j] };
        }
        for j in 11..T {
            next_s[j] = if keep_and_me { self.cur_state[j] } else { F::ZERO };
        }
        if keep_and_me {
            crate::dm_gl16::apply_me(&mut next_s);
        }
        self.cur_state = next_s;
    }

    /// `MODE_IO_HI` (`p[4] = 0`): reset `S_next = [0..0, p0[0..3], p1[0..2]]` (no `M_E`, starts a fresh sponge!).
    pub fn dm_io_hi_reset(&mut self, p0: Wire3, p1: Wire3) {
        self.sponge_live = true;
        let z = self.zero;
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_IO_HI);
        self.p_rows[r][P_AUX4] = F::ZERO;
        self.use_wire(r, 0, p0);
        self.use_wire(r, 1, p1);
        self.use_wire(r, 2, z);
        self.use_wire(r, 3, z);
        let v0 = self.val(p0);
        let v1 = self.val(p1);
        let mut next_s = [F::ZERO; T];
        next_s[11] = v0[0];
        next_s[12] = v0[1];
        next_s[13] = v0[2];
        next_s[14] = v1[0];
        next_s[15] = v1[1];
        self.cur_state = next_s;
    }

    /// `MODE_IO_HI` (`p[4] = 1`): Fused Merkle3 3-way trit-mux + `DOMAIN_NODE_3` + initial `M_E` (`1` row!)!
    /// Precondition: `cur_state[0..11]` holds `[ch0[0..5], ch1[0..5], ch2[0]]` (loaded by `dm_io_lo(false, ...)`).
    /// - `h0 = [ch2[1], ch2[2], ch2[3]]`
    /// - `h1 = [ch2[4], t1, t2]` (`t1 = (trit==1)`, `t2 = (trit==2)`, `t1, t2 ∈ {0,1}`, `t1*t2 == 0`)
    /// - `cur_a = [cur[0], cur[1], cur[2]]`, `cur_b = [cur[3], cur[4], _]`
    /// Enforces `ch_{trit}[0..5] == cur[0..5]` and sets `S_next = M_E([S[0..11], ch2[1..5], DOMAIN_NODE_3])`.
    /// Follow immediately with `dm_permute_body()` (`10` rows total!).
    pub fn dm_io_hi_merkle3(&mut self, h0: Wire3, h1: Wire3, cur_a: Wire3, cur_b: Wire3) {
        self.sponge_live = true;
        let r = self.alloc_row(false);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_IO_HI);
        self.p_rows[r][P_AUX4] = F::ONE;
        self.use_wire(r, 0, h0);
        self.use_wire(r, 1, h1);
        self.use_wire(r, 2, cur_a);
        self.use_wire(r, 3, cur_b);
        let v0 = self.val(h0);
        let v1 = self.val(h1);
        let ca = self.val(cur_a);
        let cb = self.val(cur_b);
        let t1 = v1[1];
        let t2 = v1[2];
        debug_assert!(
            (t1 == F::ZERO || t1 == F::ONE)
                && (t2 == F::ZERO || t2 == F::ONE)
                && !(t1 == F::ONE && t2 == F::ONE),
            "invalid Merkle3 trit bits t1={:?} t2={:?}",
            t1,
            t2
        );
        let t0 = F::ONE.sub(t1).sub(t2);
        let cur = [ca[0], ca[1], ca[2], cb[0], cb[1]];
        for j in 0..5 {
            let ch0 = self.cur_state[j];
            let ch1 = self.cur_state[5 + j];
            let ch2 = match j {
                0 => self.cur_state[10],
                1 => v0[0],
                2 => v0[1],
                3 => v0[2],
                _ => v1[0],
            };
            let sel = t0.mul(ch0).add(t1.mul(ch1)).add(t2.mul(ch2));
            if host_checks() {
                assert_eq!(sel, cur[j], "dm_io_hi_merkle3 child[{}] mismatch!", j);
            }
        }
        let mut next_s = [F::ZERO; T];
        next_s[0..11].copy_from_slice(&self.cur_state[0..11]);
        next_s[11] = v0[0];
        next_s[12] = v0[1];
        next_s[13] = v0[2];
        next_s[14] = v1[0];
        next_s[15] = DOMAIN_NODE_3;
        crate::dm_gl16::apply_me(&mut next_s);
        self.cur_state = next_s;
    }

    /// `MODE_SQZ_WIT4` (`p[4] = 1`): squeeze `S[0..12]` into 4 `Wire3`s (`[S[0..3], S[3..6], S[6..9], S[9..12]]`)
    /// while preserving `S[0..16]` intact into `w_next[0..16]`!
    /// Fixed fanouts are **`[+2, +1, +1, +2]`**!
    pub fn dm_squeeze(&mut self) -> [Wire3; 4] {
        let r = self.alloc_row(true);
        set_mode_bits(&mut self.w_rows[r], &mut self.p_rows[r], MODE_SQZ_WIT4);
        self.p_rows[r][P_AUX4] = F::ONE;
        let caps = [2u8, 1u8, 1u8, 2u8];
        let mut out = [Wire3(0); 4];
        for s in 0..4 {
            let v = [
                self.cur_state[3 * s],
                self.cur_state[3 * s + 1],
                self.cur_state[3 * s + 2],
            ];
            out[s] = self.def_wire(r, s, v, caps[s]);
        }
        out
    }

    /// Execute the `10`-row `DM-GL16` (`R_P = 26`) body AFTER initial `M_E` has already been applied
    /// (by `dm_io_lo(true, ...)`, `dm_io_hi_merkle3(...)`, or standalone `dm_me()`):
    /// `4` `q_fr` (init) + `2` `q_pr13` (`26` PRs) + `4` `q_fr` (final).
    pub fn dm_permute_body(&mut self) {
        // Rows 0..4: 4 initial full rounds (`p[0] = 0..3`, 1-hot in `w[16..20]`)
        for fr in 0..4 {
            let r = self.alloc_row(false);
            self.p_rows[r][P_Q_FR] = F::ONE;
            self.p_rows[r][0] = F(fr as u64);
            self.w_rows[r][16 + fr] = F::ONE;
            for j in 0..T {
                let x = self.cur_state[j].add(RC_INIT[fr][j]);
                let x2 = x.square();
                let x4 = x2.square();
                self.cur_state[j] = x4.mul(x2).mul(x);
            }
            crate::dm_gl16::apply_me(&mut self.cur_state);
        }

        // Rows 4..6: 2 × 13 partial rounds (`26` total)
        for chunk in 0..2 {
            let r = self.alloc_row(false);
            self.p_rows[r][P_Q_PR13] = F::ONE;
            self.p_rows[r][0] = F(chunk as u64);
            for k in 0..13 {
                let rc = RC_INT[chunk * 13 + k];
                let x = self.cur_state[0].add(rc);
                let x2 = x.square();
                let x4 = x2.square();
                let y = x4.mul(x2).mul(x);
                self.w_rows[r][16 + k] = y;
                self.cur_state[0] = y;
                let mut sum = F::ZERO;
                for j in 0..T {
                    sum = sum.add(self.cur_state[j]);
                }
                for j in 0..T {
                    self.cur_state[j] = sum.add(self.cur_state[j].mul(DIAG_16[j]));
                }
            }
        }

        // Rows 6..10: 4 final full rounds (`p[0] = 4..7`, 1-hot in `w[20..24]`)
        for fr in 0..4 {
            let r = self.alloc_row(false);
            self.p_rows[r][P_Q_FR] = F::ONE;
            self.p_rows[r][0] = F((4 + fr) as u64);
            self.w_rows[r][20 + fr] = F::ONE;
            for j in 0..T {
                let x = self.cur_state[j].add(RC_FINAL[fr][j]);
                let x2 = x.square();
                let x4 = x2.square();
                self.cur_state[j] = x4.mul(x2).mul(x);
            }
            crate::dm_gl16::apply_me(&mut self.cur_state);
        }
    }

    /// Execute one standalone full `DM-GL16` (`R_P = 26`) permutation (`11` rows: `dm_io_lo(true, [0;4])` + `10`-row body).
    pub fn dm_permute(&mut self) {
        let expected = {
            let mut st = self.cur_state;
            permute(&mut st);
            st
        };
        let z = self.zero;
        self.dm_io_lo(true, [z, z, z, z]);
        self.dm_permute_body();
        debug_assert_eq!(self.cur_state, expected, "dm_permute mismatch!");
    }

    /// Finalize the `32,768 × (32w + 8p)` tables:
    /// - Auto-sinks any remaining fixed-fanout reads (`+1` or `+2`, 4 reads per `MODE_IO_LO(false)` row!).
    /// - Verifies no fixed-fanout wire exceeded its fixed fanout (`promote()` if read more times).
    /// - Backpatches static fanouts into `p_rows[def_row][P_AUX4]` for all arbitrary-fanout wires.
    /// - Populates dynamic `T_U12` multiplicities in `w_rows[0..1024][0..4]`.
    /// - Pads remaining rows up to `32,768` with inactive `MODE_PAD_ME (p[4]=0)` rows.
    pub fn finish(mut self) -> L1PlonkTrace {
        self.sponge_live = false;
        // 1. Collect all remaining fixed-fanout reads and sink 4 at a time via `MODE_IO_LO(false)`!
        let mut sink_reads: Vec<Wire3> = Vec::new();
        for (id, wm) in self.wires.iter().enumerate() {
            if wm.fixed_fanout > 0 {
                let cap = wm.fixed_fanout as u64;
                assert!(
                    wm.fanout <= cap,
                    "Fixed-+{} wire {} (row {}, slot {}) read {} > {} times — call promote()!",
                    cap,
                    id,
                    wm.def_row,
                    wm.def_slot,
                    wm.fanout,
                    cap
                );
                for _ in wm.fanout..cap {
                    sink_reads.push(Wire3(id as u32));
                }
            }
        }
        let mut idx = 0;
        let sink_rows = (sink_reads.len() + 3) / 4;
        while idx < sink_reads.len() {
            let p0 = sink_reads[idx];
            let p1 = if idx + 1 < sink_reads.len() { sink_reads[idx + 1] } else { self.zero };
            let p2 = if idx + 2 < sink_reads.len() { sink_reads[idx + 2] } else { self.zero };
            let p3 = if idx + 3 < sink_reads.len() { sink_reads[idx + 3] } else { self.zero };
            self.dm_io_lo(false, [p0, p1, p2, p3]);
            idx += 4;
        }

        // Ensure last active row transitions cleanly to `MODE_PAD` (`w[0..3]=(1,1,1), w[3..16]=0`)!
        self.sponge_live = false;
        if self.last_row_kept_s || sink_rows > 0 {
            self.last_row_kept_s = true;
            let tgt = self.w012_pad;
            self.break_s_chain_for_b3(tgt);
        }

        let used_rows = self.w_rows.len();
        let num_wires = self.wires.len();

        // 2. Backpatch static fanouts for all arbitrary-fanout (`fixed_fanout == 0`) wires
        for wm in &self.wires {
            if wm.fixed_fanout == 0 {
                self.p_rows[wm.def_row][P_AUX4] = F(wm.fanout);
            }
        }

        // 3. Populate `T_U11` dynamic multiplicities on rows `0..512` in `w[0..4]`:
        //    `MODE_TBL (8)`: `num = [w0-1, w1-1, w2-1, w3+1]` -> set `w = [m0+1, m1+1, m2+1, m3-1]`!
        for r in 0..L1P_U11_ROWS {
            self.w_rows[r][0] = F(self.u11_counts[4 * r]).add(F::ONE);
            self.w_rows[r][1] = F(self.u11_counts[4 * r + 1]).add(F::ONE);
            self.w_rows[r][2] = F(self.u11_counts[4 * r + 2]).add(F::ONE);
            self.w_rows[r][3] = F(self.u11_counts[4 * r + 3]).sub(F::ONE);
        }

        // 4. Pad rest of table to `self.n_rows` with inactive `MODE_PAD (15)` rows (`w[0..3]=(1,1,1)`, `p[4]=0`)
        assert!(used_rows < self.n_rows, "no room for final padding row");
        while self.w_rows.len() < self.n_rows {
            let mut pad_w = [F::ZERO; L1P_N_COLS_W];
            let mut pad_p = [F::ZERO; L1P_N_COLS_P];
            set_mode_bits(&mut pad_w, &mut pad_p, MODE_PAD);
            pad_w[0] = F::ONE;
            pad_w[1] = F::ONE;
            pad_w[2] = F::ONE;
            self.w_rows.push(pad_w);
            self.p_rows.push(pad_p);
        }

        L1PlonkTrace {
            log_rows: self.log_rows,
            w_rows: self.w_rows,
            p_rows: self.p_rows,
            pub_words: self.pub_words,
            used_rows,
            num_wires,
        }
    }
}

/// Rows whose own constraints fail (tests only; does not include the lookup sum).
#[cfg(test)]
pub(crate) fn failing_rows(trace: &L1PlonkTrace) -> Vec<usize> {
    let alpha = EF([F(0x1234_5678_9abc_def1), F(0x0fed_cba9_8765_4321), F(0x7777_1111_2222_3333)]);
    (0..L1P_N_ROWS)
        .filter(|&r| {
            let rn = (r + 1) & (L1P_N_ROWS - 1);
            let w: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[r][c]));
            let wn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[rn][c]));
            let p: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| EF::from_base(trace.p_rows[r][c]));
            eval_l1p_air(&w, &wn, &p, EF::from_base(F((r & 0x1ff) as u64)), alpha) != EF::ZERO
        })
        .collect()
}

/// Direct row-by-row AIR + 4-frac GKR-LogUp + `gkr4_cashvm.mjs` bridge verification of an `L1PlonkTrace`.
pub fn verify_l1_plonk_trace_direct(trace: &L1PlonkTrace) -> Result<(), String> {
    let n_rows = 1usize << trace.log_rows;
    if trace.w_rows.len() != n_rows || trace.p_rows.len() != n_rows {
        return Err("wrong row count".into());
    }
    let alpha = EF([F(0x1234_5678_9abc_def1), F(0x0fed_cba9_8765_4321), F(0x7777_1111_2222_3333)]);
    let beta_lu = EF([F(0x3141_5926_5358_9793), F(0x2718_2818_2845_9045), F(0x1618_0339_8874_9895)]);
    let gamma_lu = EF([F(0x5555_aaaa_1111_9999), F(0x2222_8888_4444_cccc), F(0x9999_3333_7777_eeee)]);

    // Exact `gkr4_cashvm.mjs` bridge parameters!
    let gamma = beta_lu;
    let beta = gamma_lu.add_base(F::ONE).neg();

    for r in 0..n_rows {
        let w: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[r][c]));
        let rn = (r + 1) & (n_rows - 1);
        let wn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[rn][c]));
        let p: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| EF::from_base(trace.p_rows[r][c]));
        let row_lo9 = EF::from_base(F((r & 0x1ff) as u64));
        let v = eval_l1p_air(&w, &wn, &p, row_lo9, alpha);
        if v != EF::ZERO {
            return Err(format!("L1_PLONK AIR failed at row {}: {:?}", r, v));
        }
    }

    // Verify LogUp sum matches `eval_l1p_pub_pq` AND matches `gkr4_cashvm.mjs` (`TAG_PUB = 4`)!
    let (p_leaves, q_leaves) = build_l1p_gkr_leaves(&trace.w_rows, &trace.p_rows, beta, gamma);
    let mut sum = EF::ZERO;
    for r in 0..n_rows {
        sum = sum.add(p_leaves[r].mul(q_leaves[r].inv()));
    }
    let (p_pub, q_pub) = eval_l1p_pub_pq(&trace.pub_words, beta, gamma);
    let pub_sum = p_pub.mul(q_pub.inv());
    if sum.add(pub_sum) != EF::ZERO {
        return Err(format!(
            "L1_PLONK LogUp sum failed: leaves={:?}, pub={:?}",
            sum, pub_sum
        ));
    }

    // Verify exact `gkr4_cashvm.mjs` `TAG_PUB = 4` cancellation with `p_gkr = -P_leaf`!
    let mut gkr_pub_sum = EF::ZERO;
    let b2 = beta_lu.square();
    for i in 0..16 {
        let d_cashvm = gamma_lu
            .add_base(F(4))
            .add(beta_lu.scale(F(i as u64)))
            .add(b2.scale(trace.pub_words[i]));
        gkr_pub_sum = gkr_pub_sum.add(d_cashvm.inv());
    }
    if sum.neg().add(gkr_pub_sum) != EF::ZERO {
        return Err("L1_PLONK gkr4_cashvm.mjs bridge mismatch!".into());
    }

    Ok(())
}

// ========================================================================= Tests

#[cfg(test)]
mod tests {
    use super::*;

    fn build_synthetic_trace() -> L1PlonkTrace {
        let pub_words: [F; 16] = std::array::from_fn(|i| F(1000 + 7 * i as u64));
        let mut b = L1PlonkBuilder::new(pub_words);

        // 1. Consume all 16 PubStmt words
        let mut pws = Vec::with_capacity(16);
        for i in 0..16 {
            pws.push(b.pub_consume(i));
        }

        // 2. Pack/unpack + EF FMA + BF_STEP + EF inv + lane FMA + bool + U12 range checks
        let t0 = b.pack3(pws[0], pws[1], pws[2]);
        let t1 = b.pack3(pws[3], pws[4], pws[5]);
        let t2 = b.pack3(pws[6], pws[7], pws[8]);
        let t3 = b.pack3(pws[9], pws[10], pws[11]);
        let fma = b.ef_fma(t0, t1, t2);
        let rot = F(1234567);
        let rot_w = b.const_f(rot);
        let bf = b.bf_step(t0, t1, t2, rot);
        let t01_add = b.ef_add(t0, t1);
        let t01_sub = b.ef_sub(t0, t1);
        let t2_rot = b.ef_mul(t2, rot_w);
        let bf_ref = b.ef_fma(t2_rot, t01_sub, t01_add);
        b.assert_eq(bf, bf_ref);
        let inv = b.ef_inv(fma);
        let prod = b.ef_mul(fma, inv);
        b.assert_eq(prod, b.one);

        let [u0, u1, u2] = b.unpack3(t0);
        b.assert_eq(u0, pws[0]);
        b.assert_eq(u1, pws[1]);
        b.assert_eq(u2, pws[2]);

        let bit_vec = b.const3([F::ONE, F::ZERO, F::ONE]);
        b.assert_bool3(bit_vec);

        let r0 = b.witness_u11(0);
        let r1 = b.witness_u11(2047);
        let r2 = b.witness_u11(1337);
        b.range_u11_check_wire(r2);
        let s01 = b.lane_fma(r0, b.one, r1);
        let r_sum = b.lane_fma(s01, b.one, r2);
        let expected_sum = b.const_f(F(2047 + 1337));
        b.assert_eq(r_sum, expected_sum);

        // Pre-allocate expected constants before starting sponge
        let dom_lo = b.const3([F(11), F(12), F(13)]);
        let dom_hi = b.const3([F(14), F(15), F::ZERO]);
        let mut ref_st = [F::ZERO; T];
        for j in 0..11 {
            ref_st[j] = pub_words[j];
        }
        ref_st[11..16].copy_from_slice(&[F(11), F(12), F(13), F(14), F(15)]);
        permute(&mut ref_st);
        let exp0 = b.const3([ref_st[0], ref_st[1], ref_st[2]]);
        let exp1 = b.const3([ref_st[3], ref_st[4], ref_st[5]]);
        let mut ref_st2 = ref_st;
        permute(&mut ref_st2);
        let exp2 = b.const3([ref_st2[0], ref_st2[1], ref_st2[2]]);

        // 3. Full `DM-GL16` sponge init + fused `dm_io_lo(true)` + `10`-row `dm_permute_body` + `dm_squeeze` + `EF` preserving `S` + chained perm!
        b.dm_io_hi_reset(dom_lo, dom_hi);
        b.dm_io_lo(true, [t0, t1, t2, t3]);
        b.dm_permute_body();
        let sqz = b.dm_squeeze();
        // Verify `assert_eq` (`MODE_EF`) preserves `S[0..16]` intact before chained perm!
        b.assert_eq(sqz[0], exp0);
        b.assert_eq(sqz[1], exp1);

        // Chain a second perm (`S[0..16]` stayed intact across `MODE_SQZ` + 2 `MODE_EF` rows!)
        b.dm_permute();
        let sqz2 = b.dm_squeeze();
        b.assert_eq(sqz2[0], exp2);
        b.end_sponge();

        // 4. Test fused Merkle3 `dm_io_hi_merkle3` (`trit = 1`, `ch1 == cur`) + `10`-row `dm_permute_body` + 1-row `dm_add`!
        let c0 = [F(1), F(2), F(3), F(4), F(5)];
        let c1 = [F(6), F(7), F(8), F(9), F(10)];
        let c2 = [F(11), F(12), F(13), F(14), F(15)];
        let m_parent = crate::dm_gl16::compress3([c0, c1, c2]);
        let exp_p0 = b.const3([m_parent[0], m_parent[1], m_parent[2]]);
        let exp_p1 = b.const3([m_parent[3], m_parent[4], F::ZERO]);
        let [mp0, mp2, mp3, mp1] = b.witness3_batch4([
            [c0[0], c0[1], c0[2]],
            [c1[1], c1[2], c1[3]],
            [c1[4], c2[0], F::ZERO],
            [c0[3], c0[4], c1[0]],
        ]);
        let [mh1, cur_a, mh0, cur_b] = b.witness3_batch4([
            [c2[4], F::ONE, F::ZERO], // slot 0 (+2): h1 with t1=1, t2=0 -> trit = 1
            [c1[0], c1[1], c1[2]],    // slot 1 (+1): cur_a
            [c2[1], c2[2], c2[3]],    // slot 2 (+1): h0
            [c1[3], c1[4], F::ZERO],  // slot 3 (+2): cur_b
        ]);
        b.dm_io_lo(false, [mp0, mp1, mp2, mp3]);
        b.dm_io_hi_merkle3(mh0, mh1, cur_a, cur_b);
        b.dm_permute_body();
        let (dm_a, dm_b) = b.dm_add(mp0, mp1);
        b.assert_eq(dm_a, exp_p0);
        b.assert_eq(dm_b, exp_p1);
        b.end_sponge();

        b.finish()
    }

    #[test]
    fn test_l1_plonk_32w8p_direct_degree_and_mutations() {
        let trace = build_synthetic_trace();
        verify_l1_plonk_trace_direct(&trace).expect("honest 32w+8p trace must verify");
        println!(
            "[L1_PLONK 32w+8p] PASS: used_rows={}/{}, wires={}, constraints={}",
            trace.used_rows, L1P_N_ROWS, trace.num_wires, L1P_N_CONSTRAINTS
        );

        // 1. Exact algebraic degree check: `Δ^10 == 0` on ALL 15 hypercube vars!
        let alpha = EF([F(17), F(29), F(43)]);
        let beta = EF([F(101), F(203), F(307)]);
        let gamma = EF([F(509), F(613), F(719)]);
        let lam_lu = EF([F(821), F(929), F(1031)]);
        let alpha_lu = EF([F(1151), F(1277), F(1399)]);

        let base_r: [EF; L1P_LOG_ROWS] = std::array::from_fn(|i| {
            EF([F(100 + i as u64 * 13), F(200 + i as u64 * 19), F(300 + i as u64 * 23)])
        });

        let eval_comb_at = |r: &[EF; L1P_LOG_ROWS]| -> EF {
            let mut w = [EF::ZERO; L1P_N_COLS_W];
            let mut wn = [EF::ZERO; L1P_N_NEXT_W];
            let mut p = [EF::ZERO; L1P_N_COLS_P];
            for c in 0..L1P_N_COLS_W {
                let mut acc = EF::from_base(F((c * 17 + 3) as u64));
                for v in 0..L1P_LOG_ROWS {
                    acc = acc.add(r[v].scale(F(((c + 1) * (v + 7)) as u64)));
                }
                w[c] = acc;
            }
            for c in 0..L1P_N_COLS_P {
                let mut acc = EF::from_base(F((c * 29 + 5) as u64));
                for v in 0..L1P_LOG_ROWS {
                    acc = acc.add(r[v].scale(F(((c + 3) * (v + 11)) as u64)));
                }
                p[c] = acc;
            }
            for c in 0..L1P_N_NEXT_W {
                let mut acc = EF::from_base(F((c * 31 + 7) as u64));
                for v in 0..L1P_LOG_ROWS {
                    acc = acc.add(r[v].scale(F(((c + 5) * (v + 13)) as u64)));
                }
                wn[c] = acc;
            }
            let eq_tau = r.iter().fold(EF::ONE, |a, &ri| a.mul(ri.add_base(F(3))));
            let eq_leaf = r.iter().fold(EF::ONE, |a, &ri| a.mul(ri.add_base(F(5))));
            eval_l1p_combined(&w, &wn, &p, r, eq_tau, eq_leaf, alpha, alpha_lu, beta, gamma, lam_lu)
        };

        for var in 0..L1P_LOG_ROWS {
            let mut vals = [EF::ZERO; L1P_DEG_ZC + 2];
            for t in 0..=L1P_DEG_ZC + 1 {
                let mut r = base_r;
                r[var] = EF::from_base(F(t as u64));
                vals[t] = eval_comb_at(&r);
            }
            let mut d = vals.to_vec();
            for _ in 0..=L1P_DEG_ZC {
                let mut next = Vec::with_capacity(d.len() - 1);
                for i in 0..d.len() - 1 {
                    next.push(d[i + 1].sub(d[i]));
                }
                d = next;
            }
            assert_eq!(d[0], EF::ZERO, "DEG_ZC > {} on var {}", L1P_DEG_ZC, var);
        }

        // 2. 10+ adversarial mutations must ALL fail!
        let mut mutations_tested = 0;
        // (1) PubStmt word tamper
        {
            let mut bad = trace.clone();
            bad.pub_words[5] = bad.pub_words[5].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "pub");
            mutations_tested += 1;
        }
        // (2) T_U12 dynamic multiplicity tamper
        {
            let mut bad = trace.clone();
            bad.w_rows[0][0] = bad.w_rows[0][0].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "u12_mult");
            mutations_tested += 1;
        }
        // (3) T_U12 table value tamper
        {
            let mut bad = trace.clone();
            bad.w_rows[10][16] = bad.w_rows[10][16].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "u12_val");
            mutations_tested += 1;
        }
        // (4) Mode bit tamper
        {
            let mut bad = trace.clone();
            bad.w_rows[L1P_U11_ROWS + 5][28] = bad.w_rows[L1P_U11_ROWS + 5][28].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "mode_bit");
            mutations_tested += 1;
        }
        // (5) EF_FMA output tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_EF))
                .unwrap();
            bad.w_rows[row][25] = bad.w_rows[row][25].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "ef_fma");
            mutations_tested += 1;
        }
        // (6) LANE_FMA output tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_LANE))
                .unwrap();
            bad.w_rows[row][25] = bad.w_rows[row][25].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "lane_fma");
            mutations_tested += 1;
        }
        // (7) UNPACK upper-lane tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_UNPACK))
                .unwrap();
            bad.w_rows[row][20] = F::ONE;
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "unpack");
            mutations_tested += 1;
        }
        // (8) CONST value tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_CONST))
                .unwrap();
            bad.w_rows[row][25] = bad.w_rows[row][25].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "const");
            mutations_tested += 1;
        }
        // (9) FR output tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_Q_FR] == F::ONE)
                .unwrap();
            bad.w_rows[row + 1][3] = bad.w_rows[row + 1][3].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "fr");
            mutations_tested += 1;
        }
        // (10) PR13 S-box witness tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_Q_PR13] == F::ONE)
                .unwrap();
            bad.w_rows[row][16] = bad.w_rows[row][16].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "pr13");
            mutations_tested += 1;
        }
        // (11) U11 w[0] tamper (trying to forge LogUp numerator!)
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_U11))
                .unwrap();
            bad.w_rows[row][0] = F::ONE;
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "u11_w0");
            mutations_tested += 1;
        }
        // (12) SQZ state tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_SQZ_WIT4) && bad.p_rows[r][P_AUX4] == F::ONE)
                .unwrap();
            bad.w_rows[row][16] = bad.w_rows[row][16].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "sqz");
            mutations_tested += 1;
        }
        // (13) BF_STEP output tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_BF))
                .unwrap();
            bad.w_rows[row][25] = bad.w_rows[row][25].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "bf_step");
            mutations_tested += 1;
        }
        // (14) Fused Merkle3 IO_HI trit-mux tamper (`cur` mismatch!)
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_IO_HI) && bad.p_rows[r][P_AUX4] == F::ONE)
                .unwrap();
            bad.w_rows[row][22] = bad.w_rows[row][22].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "merkle3_mux");
            mutations_tested += 1;
        }
        // (15) State preservation tamper across `MODE_EF`
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_EF))
                .unwrap();
            bad.w_rows[row + 1][5] = bad.w_rows[row + 1][5].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "keep_s_ef");
            mutations_tested += 1;
        }
        // (16) DM_ADD output tamper
        {
            let mut bad = trace.clone();
            let row = (L1P_U11_ROWS..trace.used_rows)
                .find(|&r| bad.p_rows[r][P_MODE] == F(MODE_DM_ADD))
                .unwrap();
            bad.w_rows[row][16] = bad.w_rows[row][16].add(F::ONE);
            assert!(verify_l1_plonk_trace_direct(&bad).is_err(), "dm_add");
            mutations_tested += 1;
        }
        assert_eq!(mutations_tested, 16);
        println!("[L1_PLONK 32w+8p] 16/16 adversarial mutations rejected + Δ^10 == 0 on all 15 vars!");
    }
}
