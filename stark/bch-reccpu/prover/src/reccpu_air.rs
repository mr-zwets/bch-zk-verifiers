#![allow(dead_code)]
//! Exact 235-Constraint `BCH-RecCPU` AIR & 4-Fraction GKR-LogUp Leaf Evaluator.
//!
//! 100% bit-exact with `bch-reccpu/SPEC.md` and `bch-reccpu/onchain/lib/reccpu_air_spec.mjs`:
//! - Forward Horner accumulation: `acc = 0; for c_i in cs { acc = acc * alpha_air + c_i; }`.
//! - Supports BOTH `boot_blocks = 128` (`L2_32K`, `TOY_4K`, `N_ROM = 1,408`) AND
//!   `boot_blocks = 384` (`L1_64K`, `N_ROM = 4,224`) with strictly `DEG_ZC <= 9`!

use crate::dm_gl16::{
    apply_me_ef, apply_me_inv_ef, apply_mi_ef, sbox7_ef, Digest5, INV_40959, RC_FINAL, RC_INIT,
    RC_INT, R_P, T,
};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::eval_eq;
use crate::reccpu_isa::{
    RecCpuTrace, COL_C_ALU, COL_C_BF, COL_C_DM, COL_DT_B0, COL_DT_B1, COL_DT_B2,
    COL_F1_A, COL_F1_TS, COL_F1_V0, COL_F1_V1, COL_F1_V2, COL_F2_A, COL_F2_TS, COL_F2_V0,
    COL_F2_V1, COL_F2_V2, COL_F3_A, COL_F3_V0, COL_IDX, COL_IMM, COL_INC_PTR, COL_INSTR_PACK,
    COL_IS_FULL2, COL_IS_PART, COL_LOOP_CNT, COL_M0, COL_M1, COL_M2, COL_M3, COL_MEM_LD,
    COL_MEM_ST, COL_PC, COL_PERM_STEP, COL_PTR0, COL_PTR1, COL_RB0, COL_RB1, COL_S0, COL_S1,
    COL_TAG12, COL_USE_PTR1, DEG_ZC, DOMAIN_NODE_3, DOMAIN_ROM, N_COLS, N_NEXT, TAG_PUB,
};
use crate::rv32im_air::shift_row;

pub const N_CONSTRAINTS: usize = 235;

/// Cubic extension multiplication in `F_{p^3}[Y]/(Y^3 - 7)` for EF-valued register triples `[a0, a1, a2]`.
#[inline]
pub fn e3_mul_ef(a: [EF; 3], b: [EF; 3]) -> [EF; 3] {
    let p0 = a[0].mul(b[0]);
    let p1 = a[1].mul(b[1]);
    let p2 = a[2].mul(b[2]);
    let m01 = a[0].add(a[1]).mul(b[0].add(b[1]));
    let m02 = a[0].add(a[2]).mul(b[0].add(b[2]));
    let m12 = a[1].add(a[2]).mul(b[1].add(b[2]));
    let c0 = p0.add(m12.sub(p1).sub(p2).scale(F(7)));
    let c1 = m01.sub(p0).sub(p1).add(p2.scale(F(7)));
    let c2 = m02.sub(p0).sub(p2).add(p1);
    [c0, c1, c2]
}

/// Exact Sherman-Morrison inverse helper for `M_I` matching `reccpu_air_spec.mjs::applyMiInvShermanEF`.
#[inline]
pub fn apply_mi_inv_sherman_ef(x: &[EF; T]) -> (EF, EF) {
    let mut t = EF::ZERO;
    for j in 1..T {
        t = t.add(x[j].scale(F(1u64 << (15 - j))));
    }
    t = t.sub(x[0].scale(F(8192)));
    let s_sm = t.scale(INV_40959);
    let u0 = s_sm.sub(x[0]).scale(F(INV_2));
    (s_sm, u0)
}

#[derive(Copy, Clone, Debug)]
pub struct RowIndicators {
    pub clk: EF,
    pub r0: EF,
    pub r1: EF,
    pub is_tbl: EF,
    pub is_boot_win: EF,
    pub is_exec_win: EF,
    pub eq_boot_start: EF,
    pub eq_exec_start: EF,
}

/// Analytic row window indicators matching `reccpu_air_spec.mjs::evalRowIndicators` (for `boot_blocks == 128`)
/// and extended cleanly to `boot_blocks == 384` (`L1_64K`).
pub fn eval_row_indicators(r_zc: &[EF], boot_blocks: usize) -> RowIndicators {
    let l = r_zc.len();
    assert!(l >= 12);
    let one = EF::ONE;

    let mut lo10_0 = one.sub(r_zc[0]);
    let mut clk = r_zc[0];
    for b in 1..10 {
        lo10_0 = lo10_0.mul(one.sub(r_zc[b]));
        clk = clk.add(r_zc[b].scale(F(1u64 << b)));
    }
    clk = clk.add(r_zc[10].scale(F(1024)));
    clk = clk.add(r_zc[11].scale(F(2048)));
    for b in 12..l {
        clk = clk.add(r_zc[b].scale(F(1u64 << b)));
    }

    match boot_blocks {
        128 => {
            let mut hi12_0 = one;
            for b in 12..l {
                hi12_0 = hi12_0.mul(one.sub(r_zc[b]));
            }
            let r10 = r_zc[10];
            let r11 = r_zc[11];
            let r11_hi0 = r11.mul(hi12_0);
            let is_tbl = hi12_0.sub(r11_hi0);
            let is_exec_start_win = r10.mul(r11_hi0);
            let is_boot_win = r11_hi0.sub(is_exec_start_win);
            let is_exec_win = one.sub(hi12_0).add(is_exec_start_win);
            let eq_boot_start = lo10_0.mul(is_boot_win);
            let eq_exec_start = lo10_0.mul(is_exec_start_win);
            RowIndicators {
                clk,
                r0: r_zc[0],
                r1: r_zc[1],
                is_tbl,
                is_boot_win,
                is_exec_win,
                eq_boot_start,
                eq_exec_start,
            }
        }
        384 => {
            assert!(l >= 13, "boot_blocks=384 requires log_rows >= 13");
            let mut hi13_0 = one;
            for b in 13..l {
                hi13_0 = hi13_0.mul(one.sub(r_zc[b]));
            }
            let r10 = r_zc[10];
            let r11 = r_zc[11];
            let r12 = r_zc[12];
            let om10 = one.sub(r10);
            let om11 = one.sub(r11);
            let om12 = one.sub(r12);

            let om12_hi = om12.mul(hi13_0);
            let r12_hi = r12.mul(hi13_0);

            let is_tbl = om11.mul(om12_hi); // 0..2047
            let boot_lo = r11.mul(om12_hi); // 2048..4095
            let boot_hi = om11.mul(om10).mul(r12_hi); // 4096..5119
            let is_boot_win = boot_lo.add(boot_hi);
            let is_exec_win = one.sub(is_tbl).sub(is_boot_win);

            let eq_boot_start = lo10_0.mul(om10).mul(boot_lo); // row 2048
            let eq_exec_start = lo10_0.mul(r10).mul(om11).mul(r12_hi); // row 5120

            RowIndicators {
                clk,
                r0: r_zc[0],
                r1: r_zc[1],
                is_tbl,
                is_boot_win,
                is_exec_win,
                eq_boot_start,
                eq_exec_start,
            }
        }
        other => panic!("unsupported boot_blocks = {} (expected 128 or 384)", other),
    }
}

/// Evaluate all 235 `BCH-RecCPU` AIR constraints with forward Horner accumulation (`acc = acc * alpha + c_i`).
/// 100% bit-exact with `reccpu_air_spec.mjs::evalRecCpuAir`.
pub fn eval_reccpu_air_detailed(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    alpha_air: EF,
    boot_blocks: usize,
) -> (EF, [EF; N_CONSTRAINTS]) {
    let one = EF::ONE;
    let ind = eval_row_indicators(r_zc, boot_blocks);
    let clk = ind.clk;
    let r0 = ind.r0;
    let r1 = ind.r1;
    let is_tbl = ind.is_tbl;
    let is_boot_win = ind.is_boot_win;
    let is_exec_win = ind.is_exec_win;
    let eq_boot_start = ind.eq_boot_start;
    let eq_exec_start = ind.eq_exec_start;

    let mut cs = [EF::ZERO; N_CONSTRAINTS];
    let mut ci = 0usize;
    macro_rules! push {
        ($v:expr) => {{
            cs[ci] = $v;
            ci += 1;
        }};
    }

    let is_full2 = col[COL_IS_FULL2];
    let is_part = col[COL_IS_PART];
    let non_cpu = is_full2.add(is_part);
    let is_cpu = one.sub(non_cpu);

    let c_alu = col[COL_C_ALU];
    let c_bf = col[COL_C_BF];
    let c_dm = col[COL_C_DM];
    let c_sum = c_alu.add(c_bf).add(c_dm);

    let is_exec = is_cpu.mul(is_exec_win);
    let c_sys = is_exec.sub(c_sum);

    // ---------------- Group 1: Global Mode & Class-Flag Invariants (10 constraints: 0..9) ----------------
    push!(is_full2.mul(is_full2.sub(one)));
    push!(is_part.mul(is_part.sub(one)));
    push!(is_full2.mul(is_part));
    push!(is_cpu.mul(col[COL_PERM_STEP]));
    push!(is_tbl.mul(non_cpu));

    for cf in [c_alu, c_bf, c_dm, c_sum] {
        push!(cf.mul(cf.sub(one)));
    }
    push!(one.sub(is_exec).mul(c_sum));

    // Precompute Boot & Execution sub-selectors
    let s0 = col[COL_S0];
    let s1 = col[COL_S1];
    let rb0 = col[COL_RB0];
    let rb1 = col[COL_RB1];
    let mem_ld = col[COL_MEM_LD];
    let mem_st = col[COL_MEM_ST];
    let use_ptr1 = col[COL_USE_PTR1];
    let inc_ptr = col[COL_INC_PTR];
    let imm = col[COL_IMM];
    let dt_b0 = col[COL_DT_B0];
    let dt_b1 = col[COL_DT_B1];
    let dt_b2 = col[COL_DT_B2];
    let is_mem = mem_ld.add(mem_st);

    let is_boot_cpu = is_boot_win.mul(is_cpu);
    let boot_p = is_boot_cpu.mul(r1);
    let boot_ab = is_boot_cpu.sub(boot_p);
    let boot_b = boot_ab.mul(r0);
    let boot_a = boot_ab.sub(boot_b);

    let sub11 = s0.mul(s1);
    let sub10 = s0.sub(sub11);
    let sub01 = s1.sub(sub11);
    let sub00 = one.sub(s0).sub(s1).add(sub11);

    let op_bf = c_bf.mul(sub10);
    let op_rot = c_bf.mul(sub01);
    let op_absorb = c_dm.mul(sub10);
    let op_abs_perm = op_absorb.mul(rb1);
    let op_abs_stay = op_absorb.sub(op_abs_perm);
    let op_m3 = c_dm.mul(sub01);
    let op_set_sc = c_dm.mul(sub11);
    let op_perm = c_dm.sub(op_absorb).sub(op_m3).sub(op_set_sc);
    let op_pub = c_sys.mul(sub10);
    let op_loop = c_sys.mul(sub01);
    let op_halt = c_sys.mul(sub11);
    let op_range = c_sys.sub(op_pub).sub(op_loop).sub(op_halt);

    // DM_ABSORB delta abs_d[0..8]: rb0=0 -> R5..R7 (cols[20..28]); rb0=1 (DM_ABSORB_ADV) -> cols[42..50]
    let abs_d: [EF; 9] = std::array::from_fn(|i| {
        col[20 + i].add(rb0.mul(col[42 + i].sub(col[20 + i])))
    });

    // MERKLE3_STEP child mux x[0..15]
    let t0 = dt_b0;
    let t1 = dt_b1;
    let t01 = t0.add(t1);
    let mut m3_x = [EF::ZERO; T];
    for j in 0..5 {
        let cur = col[j].add(col[20 + j]);
        let sb0 = col[COL_F1_A + j];
        let sb1 = col[COL_F2_A + j];
        m3_x[j] = cur.add(t01.mul(sb0.sub(cur)));
        m3_x[5 + j] = sb0.add(t0.mul(cur.sub(sb0))).add(t1.mul(sb1.sub(sb0)));
        m3_x[10 + j] = sb1.add(t1.mul(cur.sub(sb1)));
    }
    m3_x[15] = EF::from_base(DOMAIN_NODE_3);

    // ---------------- Group 2: DM-GL16 Full-Round Mode (41 constraints: 10..50) ----------------
    let f0 = col[48];
    let f1 = col[49];
    let f2 = col[50];
    let f3 = col[51];
    for fk in [f0, f1, f2, f3] {
        push!(is_full2.mul(fk.mul(fk.sub(one))));
    }
    push!(is_full2.mul(f0.add(f1).add(f2).add(f3).sub(one)));
    let exp_ps = f0
        .add(f1.scale(F(2)))
        .add(f2.scale(F(4)))
        .add(f3.scale(F(5)));
    push!(is_full2.mul(col[COL_PERM_STEP].sub(exp_ps)));
    let nxt_ps = f0.scale(F(2)).add(f1.scale(F(3))).add(f2.scale(F(5)));
    push!(is_full2.mul(nxt[COL_PERM_STEP].sub(nxt_ps)));
    push!(is_full2.mul(nxt[COL_IS_FULL2].sub(f0.add(f2))));
    push!(is_full2.mul(nxt[COL_IS_PART].sub(f1)));

    let t_vec: [EF; T] = std::array::from_fn(|i| col[32 + i]);
    let mut mt = t_vec;
    apply_me_ef(&mut mt);
    let mut me_inv_nxt: [EF; T] = std::array::from_fn(|i| nxt[i]);
    apply_me_inv_ef(&mut me_inv_nxt);

    for i in 0..T {
        let c_a3 = RC_FINAL[2][i];
        let c_b3 = RC_FINAL[3][i];
        let rc_a = EF::from_base(c_a3)
            .add(f0.scale(RC_INIT[0][i].sub(c_a3)))
            .add(f1.scale(RC_INIT[2][i].sub(c_a3)))
            .add(f2.scale(RC_FINAL[0][i].sub(c_a3)));
        let rc_b = EF::from_base(c_b3)
            .add(f0.scale(RC_INIT[1][i].sub(c_b3)))
            .add(f1.scale(RC_INIT[3][i].sub(c_b3)))
            .add(f2.scale(RC_FINAL[1][i].sub(c_b3)));
        push!(is_full2.mul(sbox7_ef(col[i].add(rc_a)).sub(t_vec[i])));
        push!(is_full2.mul(sbox7_ef(mt[i].add(rc_b)).sub(me_inv_nxt[i])));
    }

    // ---------------- Group 2b: Merged anyPerm (19 constraints: 51..69) ----------------
    let w0 = col[COL_INSTR_PACK];
    let w1 = col[COL_F1_V0];
    let w2 = col[COL_F2_V0];
    let w3 = col[COL_F3_V0];
    let boot_p_delta = [w0, w1, w2];
    let any_perm = boot_p.add(op_perm).add(op_m3).add(op_abs_perm);
    for i in 0..T {
        let mut c = any_perm
            .mul(col[i].sub(me_inv_nxt[i]))
            .add(op_m3.mul(m3_x[i].sub(col[i])));
        if i < 9 {
            c = c.add(op_abs_perm.mul(abs_d[i]));
        }
        if (8..=10).contains(&i) {
            c = c.add(boot_p.mul(boot_p_delta[i - 8]));
        }
        push!(c);
    }
    push!(any_perm.mul(nxt[COL_PERM_STEP].sub(one)));
    push!(any_perm.mul(nxt[COL_IS_FULL2].sub(one)));
    push!(any_perm.mul(nxt[COL_IS_PART]));

    // ---------------- Group 3: DM-GL16 Partial-Round Mode (45 constraints: 70..114) ----------------
    push!(is_part.mul(col[COL_PERM_STEP].sub(EF::from_base(F(3)))));
    push!(is_part.mul(nxt[COL_PERM_STEP].sub(EF::from_base(F(4)))));
    push!(is_part.mul(nxt[COL_IS_FULL2].sub(one)));
    push!(is_part.mul(nxt[COL_IS_PART]));

    let mut st: [EF; T] = std::array::from_fn(|i| col[i]);
    for k in 0..(R_P - 1) {
        let yk = col[32 + k];
        push!(is_part.mul(sbox7_ef(st[0].add_base(RC_INT[k])).sub(yk)));
        st[0] = yk;
        apply_mi_ef(&mut st);
    }
    let nxt_s: [EF; T] = std::array::from_fn(|i| nxt[i]);
    let (s_sm, u0) = apply_mi_inv_sherman_ef(&nxt_s);
    push!(is_part.mul(sbox7_ef(st[0].add_base(RC_INT[R_P - 1])).sub(u0)));
    for i in 1..T {
        push!(is_part.mul(nxt[i].sub(s_sm).sub(st[i].scale(F(1u64 << (i - 1))))));
    }

    // ---------------- Group 4: Table Window (0..2047) & Boot Start (24 constraints: 115..138) ----------------
    push!(is_tbl.mul(col[COL_PC].sub(clk)));
    push!(is_tbl.mul(col[COL_F1_A].sub(clk)));
    push!(is_tbl.mul(col[COL_F2_A].sub(col[COL_F1_A])));
    push!(is_tbl.mul(col[COL_F3_A].sub(clk.add_base(F(2048)))));
    push!(is_tbl.mul(col[COL_INSTR_PACK]));
    push!(is_tbl.mul(col[COL_M1].sub(one)));
    push!(is_tbl.mul(col[COL_M2].add(one)));

    for c in 0..T {
        let target = if c == 11 {
            col[c].sub(EF::from_base(DOMAIN_ROM))
        } else {
            col[c]
        };
        push!(eq_boot_start.mul(target));
    }
    push!(eq_boot_start.mul(non_cpu));

    // ---------------- Group 5: ROM_EMIT4 Boot Window + nonCpu M0..M3 + eqExecStart (17 constraints: 139..155) ----------------
    push!(non_cpu.mul(col[COL_M0]));
    push!(non_cpu.mul(col[COL_M1]));
    push!(non_cpu.mul(col[COL_M2]));
    push!(non_cpu.add(boot_p).mul(col[COL_M3]));

    let pc8_err = col[COL_PC]
        .scale(F(8))
        .sub(clk.scale(F(11)).add(r0.scale(F(21))).add(r1.scale(F(42))))
        .add_base(F(22520));
    push!(is_boot_cpu.mul(pc8_err));
    push!(is_boot_cpu.mul(col[COL_F1_A].sub(col[COL_PC]).sub(one)));
    push!(is_boot_cpu.mul(col[COL_F2_A].sub(col[COL_PC]).sub(EF::from_base(F(2)))));
    push!(is_boot_cpu.mul(col[COL_F3_A].sub(col[COL_PC]).sub(EF::from_base(F(3)))));
    push!(is_boot_cpu.mul(col[COL_TAG12].sub(one)));

    for k in 0..5 {
        push!(eq_exec_start.mul(col[k].sub(EF::from_base(rom_hash[k]))));
    }
    push!(eq_exec_start.mul(non_cpu));
    push!(eq_exec_start.mul(col[COL_PC].sub(one)));
    push!(eq_exec_start.mul(col[COL_LOOP_CNT]));

    // ---------------- Group 6: Direct-VLIW Execution + Transitions (79 constraints: 156..234) ----------------
    for v in [
        s0, s1, rb0, rb1, mem_ld, mem_st, use_ptr1, inc_ptr, dt_b0, dt_b1, dt_b2,
    ] {
        push!(is_exec.mul(v.mul(v.sub(one))));
    }
    push!(is_exec.mul(mem_ld.mul(mem_st)));
    let pack_exp = c_alu
        .add(c_bf.scale(F(2)))
        .add(c_dm.scale(F(4)))
        .add(s0.scale(F(8)))
        .add(s1.scale(F(16)))
        .add(rb0.scale(F(32)))
        .add(rb1.scale(F(64)))
        .add(mem_ld.scale(F(128)))
        .add(mem_st.scale(F(256)))
        .add(use_ptr1.scale(F(512)))
        .add(inc_ptr.scale(F(1024)))
        .add(imm.scale(F(2048)));
    push!(is_exec.mul(col[COL_INSTR_PACK].sub(pack_exp)));

    let exec_ld = is_exec.mul(mem_ld);
    let exec_st = is_exec.mul(mem_st);
    let exec_mem = exec_ld.add(exec_st);
    push!(c_dm.add(c_sys).add(op_rot).mul(is_mem));
    push!(op_m3.mul(t0.mul(t1)));
    push!(is_tbl
        .add(is_exec)
        .mul(col[COL_TAG12].add(col[COL_M1]).add(col[COL_M2]).sub(EF::from_base(F(2)))));
    push!(is_tbl.add(exec_mem).add(op_range).mul(col[COL_F3_V0]));
    push!(is_exec.mul(col[COL_M0]).add(is_exec.sub(op_halt)));
    push!(is_exec.mul(col[COL_M1]).add(exec_mem).add(op_range).add(op_pub));
    push!(is_exec.mul(col[COL_M2]).sub(exec_mem).add(op_range));
    push!(is_exec.mul(col[COL_M3]).add(exec_mem).add(op_range));

    let ptr_val = one
        .sub(use_ptr1)
        .mul(col[COL_PTR0])
        .add(use_ptr1.mul(col[COL_PTR1]));
    let mem_addr = ptr_val.add(one.sub(op_bf).mul(imm));
    push!(exec_mem.mul(col[COL_F1_A].sub(mem_addr)));
    push!(exec_mem.mul(col[COL_F2_A].sub(col[COL_F1_A])));
    push!(exec_mem.mul(col[COL_F2_TS].sub(clk.add(one))));
    let dt_recon = col[COL_F3_A]
        .add(dt_b0.scale(F(4096)))
        .add(dt_b1.scale(F(8192)))
        .add(dt_b2.scale(F(16384)));
    push!(exec_mem.mul(clk.sub(col[COL_F1_TS]).sub(dt_recon)));
    for lane in 0..3 {
        push!(exec_mem
            .mul(col[COL_F2_V0 + lane])
            .sub(exec_ld.mul(col[COL_F1_V0 + lane]))
            .sub(exec_st.mul(col[lane])));
    }

    // 3x E3_MUL: Pmul = E3_MUL(R1, R2), Peq = E3_MUL(R0, 1 - R1 - R2 + 2*Pmul), Pbf = E3_MUL(R1 - R2, R3 * IMM)
    let r0_reg = [col[0], col[1], col[2]];
    let r1_reg = [col[3], col[4], col[5]];
    let r2_reg = [col[6], col[7], col[8]];
    let r3_reg = [col[9], col[10], col[11]];
    let p_mul = e3_mul_ef(r1_reg, r2_reg);
    let eq_term = [
        one.sub(r1_reg[0])
            .sub(r2_reg[0])
            .add(p_mul[0].add(p_mul[0])),
        EF::ZERO
            .sub(r1_reg[1])
            .sub(r2_reg[1])
            .add(p_mul[1].add(p_mul[1])),
        EF::ZERO
            .sub(r1_reg[2])
            .sub(r2_reg[2])
            .add(p_mul[2].add(p_mul[2])),
    ];
    let p_eq = e3_mul_ef(r0_reg, eq_term);
    let diff12 = [
        r1_reg[0].sub(r2_reg[0]),
        r1_reg[1].sub(r2_reg[1]),
        r1_reg[2].sub(r2_reg[2]),
    ];
    let rw = [
        r3_reg[0].mul(imm),
        r3_reg[1].mul(imm),
        r3_reg[2].mul(imm),
    ];
    let p_bf = e3_mul_ef(diff12, rw);

    let gate_r0 = is_exec
        .sub(op_perm)
        .sub(op_m3)
        .sub(op_abs_perm)
        .add(boot_ab);
    let s00_rb0 = sub00.mul(rb0);
    let s11_rb0 = sub11.mul(rb0);
    let s11_imm = sub11.sub(s11_rb0);
    let op_adv = c_bf.mul(s11_rb0);
    let gate_r0_r = gate_r0.sub(op_adv);
    let boot_a_w = [w0, w1, w2];

    for lane in 0..3 {
        let r1p2 = r1_reg[lane].add(r2_reg[lane]);
        let r1m2 = diff12[lane];
        let imm_l = if lane == 0 { imm } else { EF::ZERO };
        let d_alu = sub00
            .mul(p_mul[lane])
            .add(sub10.mul(r1p2.sub(r0_reg[lane])))
            .add(sub01.mul(r1m2.sub(r0_reg[lane])))
            .add(sub11.mul(p_mul[lane].sub(r0_reg[lane])));
        let d_bf = s00_rb0
            .mul(p_eq[lane].sub(r0_reg[lane]))
            .add(sub10.mul(r1p2.add(p_bf[lane]).sub(r0_reg[lane])))
            .add(sub01.mul(col[26 + lane].sub(r0_reg[lane])))
            .add(s11_imm.mul(imm_l.sub(r0_reg[lane])));
        let delta = c_alu
            .mul(d_alu)
            .add(c_bf.mul(d_bf))
            .add(op_abs_stay.mul(abs_d[lane]))
            .add(boot_a.mul(boot_a_w[lane]));
        push!(gate_r0_r.mul(nxt[lane].sub(r0_reg[lane])).sub(delta));
    }

    let w_ld_r2 = exec_ld.mul(rb0);
    let w_ld_r1 = exec_ld.sub(w_ld_r2);
    for lane in 0..3 {
        let boot_term = match lane {
            0 => boot_a.mul(w3),
            1 => boot_b.mul(w0),
            _ => boot_b.mul(w1),
        };
        push!(gate_r0
            .mul(nxt[3 + lane].sub(col[3 + lane]))
            .sub(w_ld_r1.mul(col[COL_F1_V0 + lane].sub(col[3 + lane])))
            .sub(op_abs_stay.mul(abs_d[3 + lane]).add(boot_term)));
    }
    for lane in 0..3 {
        let boot_term = match lane {
            0 => boot_b.mul(w2),
            1 => boot_b.mul(w3),
            _ => EF::ZERO,
        };
        push!(gate_r0
            .mul(nxt[6 + lane].sub(col[6 + lane]))
            .sub(w_ld_r2.mul(col[COL_F1_V0 + lane].sub(col[6 + lane])))
            .sub(op_abs_stay.mul(abs_d[6 + lane]).add(boot_term)));
    }

    // Unified R3, R4 (6 constraints)
    for lane in 0..3 {
        push!(gate_r0
            .mul(nxt[9 + lane].sub(col[9 + lane]))
            .sub(op_rot.mul(col[lane].sub(col[9 + lane]))));
    }
    for lane in 0..3 {
        push!(gate_r0
            .mul(nxt[12 + lane].sub(col[12 + lane]))
            .sub(op_rot.mul(col[9 + lane].sub(col[12 + lane]))));
    }

    // Unified R5, R6, R7 (9 constraints) + fused y_base_inv radix-3 powering in R7[0..1]
    let om_tbl = one.sub(is_tbl);
    for lane in 0..3 {
        push!(om_tbl
            .mul(nxt[20 + lane].sub(col[20 + lane]))
            .sub(op_rot.mul(col[12 + lane].sub(col[20 + lane])))
            .sub(op_m3.mul(m3_x[lane].sub(col[20 + lane]))));
    }
    let m3_w = col[27];
    let m3_w2 = m3_w.square();
    let m3_w3 = m3_w2.mul(m3_w);
    let m3_fac = one
        .sub(t01)
        .add(t0.mul(m3_w))
        .add(t1.mul(m3_w2));
    let m3_y_next = col[26].mul(m3_fac);
    for i in 23..29 {
        let mut c = om_tbl
            .mul(nxt[i].sub(col[i]))
            .sub(op_rot.mul(col[i - 3].sub(col[i])));
        if i < 25 {
            c = c.sub(op_m3.mul(m3_x[i - 20].sub(col[i])));
        } else if i == 26 {
            c = c.sub(op_m3.mul(m3_y_next.sub(col[26])));
        } else if i == 27 {
            c = c.sub(op_m3.mul(m3_w3.sub(col[27])));
        }
        push!(c);
    }

    // ASSERT_ZERO / ASSERT_EQ_PTR0 (3 constraints)
    let op_assert_z = c_bf.mul(rb1);
    push!(op_assert_z.mul(r0_reg[0].sub(use_ptr1.mul(col[COL_PTR0]))));
    push!(op_assert_z.mul(r0_reg[1]));
    push!(op_assert_z.mul(r0_reg[2]));

    // Unified F1_V0..F1_TS + OP_PUB_CONSUME + isBootCpu F1_V1..F1_TS (5 constraints)
    let g_trp = is_tbl.add(op_range).add(op_pub);
    let g_trpb = g_trp.add(is_boot_cpu);
    push!(g_trp.mul(col[COL_F1_V0]).sub(op_pub.mul(r0_reg[0])));
    for c_idx in [COL_F1_V1, COL_F1_V2, COL_F1_TS] {
        push!(g_trpb.mul(col[c_idx]));
    }
    push!(op_pub.mul(col[COL_F1_A].sub(col[COL_IDX])));

    // OP_RANGE_36 + isBootCpu F2_V1..F2_TS (5 constraints)
    let r36_recon = col[COL_F1_A]
        .add(col[COL_F2_A].scale(F(4096)))
        .add(col[COL_F3_A].scale(F(16_777_216)));
    push!(op_range.mul(r0_reg[0].sub(r36_recon)));
    push!(op_range.mul(col[COL_F2_V0]));
    let g_rng_b = op_range.add(is_boot_cpu);
    for c_idx in [COL_F2_V1, COL_F2_V2, COL_F2_TS] {
        push!(g_rng_b.mul(col[c_idx]));
    }

    // OP_LOOP_DEC (5 constraints)
    let inv_lc = col[COL_F1_V0];
    let lc_zero = col[COL_F1_V1];
    let om_lc_z = one.sub(lc_zero);
    push!(op_loop.mul(lc_zero.mul(lc_zero.sub(one))));
    push!(op_loop.mul(lc_zero.mul(col[COL_LOOP_CNT])));
    push!(op_loop.mul(col[COL_LOOP_CNT].mul(inv_lc).sub(om_lc_z)));
    push!(op_loop.mul(nxt[COL_LOOP_CNT].sub(om_lc_z.mul(col[COL_LOOP_CNT].sub(one)))));
    let loop_nxt_pc = lc_zero
        .mul(col[COL_PC].add(one))
        .add(om_lc_z.mul(imm));
    push!(op_loop.mul(nxt[COL_PC].sub(loop_nxt_pc)));

    // Unified mode (3 constraints)
    push!(gate_r0.mul(nxt[COL_PERM_STEP]));
    push!(gate_r0.mul(nxt[COL_IS_FULL2]));
    push!(gate_r0.mul(nxt[COL_IS_PART]));

    // Unified OP_HALT + PC + 4 scalar transitions (6 constraints)
    push!(op_halt.mul(col[COL_PC]));
    let gate_pc_inc = is_exec.sub(op_loop).sub(op_halt);
    let gate_ex_no_loop = is_exec_win.sub(op_loop);
    push!(gate_ex_no_loop
        .mul(nxt[COL_PC].sub(col[COL_PC]))
        .sub(gate_pc_inc));

    let set_rb1 = op_set_sc.mul(rb1);
    let set_rb0 = op_set_sc.mul(rb0);
    let w_sc11 = set_rb1.mul(rb0);
    let w_sc01 = set_rb1.sub(w_sc11);
    let w_sc10 = set_rb0.sub(w_sc11);
    let w_sc00 = op_set_sc.sub(set_rb0).sub(w_sc01);

    push!(gate_r0
        .mul(nxt[COL_IDX].sub(col[COL_IDX]))
        .sub(op_pub)
        .sub(w_sc00.mul(imm.sub(col[COL_IDX]))));
    push!(gate_ex_no_loop
        .mul(nxt[COL_LOOP_CNT].sub(col[COL_LOOP_CNT]))
        .sub(w_sc10.mul(imm.sub(col[COL_LOOP_CNT]))));
    let exec_inc = exec_mem.mul(inc_ptr);
    let trit_val = t0.add(t1.scale(F(2)));
    push!(is_exec_win
        .mul(nxt[COL_PTR0].sub(col[COL_PTR0]))
        .sub(exec_inc.mul(one.sub(use_ptr1)))
        .sub(w_sc01.mul(imm.sub(col[COL_PTR0])))
        .sub(op_m3.mul(trit_val.mul(col[COL_PTR1]))));
    push!(is_exec_win
        .mul(nxt[COL_PTR1].sub(col[COL_PTR1]))
        .sub(exec_inc.mul(use_ptr1))
        .sub(w_sc11.mul(imm.sub(col[COL_PTR1])))
        .sub(op_m3.mul(col[COL_PTR1].scale(F(2)))));

    debug_assert_eq!(ci, N_CONSTRAINTS);

    let mut acc = EF::ZERO;
    for i in 0..N_CONSTRAINTS {
        acc = acc.mul(alpha_air).add(cs[i]);
    }
    (acc, cs)
}

#[inline]
pub fn eval_reccpu_air(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    alpha_air: EF,
    boot_blocks: usize,
) -> EF {
    eval_reccpu_air_detailed(r_zc, col, nxt, rom_hash, alpha_air, boot_blocks).0
}

#[derive(Copy, Clone, Debug)]
pub struct RecCpuLeafEval {
    pub p: EF,
    pub q: EF,
    pub leaf_comb: EF,
}

/// Evaluate 4-fraction GKR-LogUp leaf `(P, Q, P + lam*Q)` matching `reccpu_air_spec.mjs::evalRecCpuLeaf`.
pub fn eval_reccpu_leaf(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    gamma: EF,
    beta: EF,
    lam: EF,
    boot_blocks: usize,
) -> RecCpuLeafEval {
    let ind = eval_row_indicators(r_zc, boot_blocks);
    let g1 = gamma;
    let g2 = g1.square();
    let g3 = g2.mul(g1);
    let g4 = g2.square();
    let g5 = g4.mul(g1);

    let m0 = col[COL_M0];
    let m1 = col[COL_M1];
    let m2 = col[COL_M2];
    let m3 = col[COL_M3];
    let tag12 = col[COL_TAG12];

    let d0 = beta.sub(
        EF::ONE
            .add(ind.is_tbl.scale(F(3)))
            .add(g1.mul(col[COL_PC]))
            .add(g2.mul(col[COL_INSTR_PACK])),
    );
    let d1 = beta.sub(
        tag12
            .add(g1.mul(col[COL_F1_A]))
            .add(g2.mul(col[COL_F1_V0]))
            .add(g3.mul(col[COL_F1_V1]))
            .add(g4.mul(col[COL_F1_V2]))
            .add(g5.mul(col[COL_F1_TS])),
    );
    let d2 = beta.sub(
        tag12
            .add(g1.mul(col[COL_F2_A]))
            .add(g2.mul(col[COL_F2_V0]))
            .add(g3.mul(col[COL_F2_V1]))
            .add(g4.mul(col[COL_F2_V2]))
            .add(g5.mul(col[COL_F2_TS])),
    );
    let d3 = beta.sub(
        EF::from_base(F(4))
            .sub(ind.is_boot_win.scale(F(3)))
            .add(g1.mul(col[COL_F3_A]))
            .add(g2.mul(col[COL_F3_V0])),
    );

    let d01 = d0.mul(d1);
    let d23 = d2.mul(d3);
    let p01 = m0.mul(d1).add(m1.mul(d0));
    let p23 = m2.mul(d3).add(m3.mul(d2));
    let p = d23.mul(p01).add(d01.mul(p23));
    let q = d01.mul(d23);
    let leaf_comb = d23.mul(p01.add(lam.mul(d01))).add(d01.mul(p23));

    RecCpuLeafEval { p, q, leaf_comb }
}

/// Evaluate `(airV, leafEqComb)` matching `reccpu_air_spec.mjs::evalRecCpuCombined` (`IN 3` ABI!).
pub fn eval_reccpu_combined(
    r_zc: &[EF],
    r_leaf: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    alpha_air: EF,
    gamma: EF,
    beta: EF,
    lam: EF,
    boot_blocks: usize,
) -> (EF, EF) {
    let air_v = eval_reccpu_air(r_zc, col, nxt, rom_hash, alpha_air, boot_blocks);
    let leaf = eval_reccpu_leaf(r_zc, col, gamma, beta, lam, boot_blocks);
    let eq_leaf = eval_eq(r_leaf, r_zc);
    let leaf_eq_comb = eq_leaf.mul(leaf.leaf_comb);
    (air_v, leaf_eq_comb)
}

/// Build `(p_leaves, q_leaves)` for all `2^log_rows` rows of a `RecCpuTrace` at `(gamma, beta)`.
pub fn build_reccpu_gkr_leaves(
    trace: &RecCpuTrace,
    gamma: EF,
    beta: EF,
) -> (Vec<EF>, Vec<EF>) {
    let n_rows = trace.profile.n_rows();
    let boot_blocks = trace.profile.boot_blocks;
    let exec_start = trace.profile.exec_start_row();

    let g1 = gamma;
    let g2 = g1.square();
    let g3 = g2.mul(g1);
    let g4 = g2.square();
    let g5 = g4.mul(g1);

    let eval_row = |r: usize| -> (EF, EF) {
        let row = &trace.rows[r];
        let is_tbl = r < 2048;
        let is_boot = r >= 2048 && r < exec_start;
        let tag0 = if is_tbl { F(4) } else { F(1) };
        let tag3 = if is_boot { F(1) } else { F(4) };

        let d0 = beta.sub(
            EF::from_base(tag0)
                .add(g1.scale(row[COL_PC]))
                .add(g2.scale(row[COL_INSTR_PACK])),
        );
        let d1 = beta.sub(
            EF::from_base(row[COL_TAG12])
                .add(g1.scale(row[COL_F1_A]))
                .add(g2.scale(row[COL_F1_V0]))
                .add(g3.scale(row[COL_F1_V1]))
                .add(g4.scale(row[COL_F1_V2]))
                .add(g5.scale(row[COL_F1_TS])),
        );
        let d2 = beta.sub(
            EF::from_base(row[COL_TAG12])
                .add(g1.scale(row[COL_F2_A]))
                .add(g2.scale(row[COL_F2_V0]))
                .add(g3.scale(row[COL_F2_V1]))
                .add(g4.scale(row[COL_F2_V2]))
                .add(g5.scale(row[COL_F2_TS])),
        );
        let d3 = beta.sub(
            EF::from_base(tag3)
                .add(g1.scale(row[COL_F3_A]))
                .add(g2.scale(row[COL_F3_V0])),
        );

        let d01 = d0.mul(d1);
        let d23 = d2.mul(d3);
        let p01 = d1.scale(row[COL_M0]).add(d0.scale(row[COL_M1]));
        let p23 = d3.scale(row[COL_M2]).add(d2.scale(row[COL_M3]));
        let p = d23.mul(p01).add(d01.mul(p23));
        let q = d01.mul(d23);
        (p, q)
    };

    let _ = boot_blocks;
    let mut p_out = vec![EF::ZERO; n_rows];
    let mut q_out = vec![EF::ZERO; n_rows];
    if n_rows >= 8192 {
        let n_threads = std::thread::available_parallelism()
            .map(|x| x.get())
            .unwrap_or(4);
        let chunk = (n_rows + n_threads - 1) / n_threads;
        std::thread::scope(|s| {
            for (t, (pc, qc)) in p_out.chunks_mut(chunk).zip(q_out.chunks_mut(chunk)).enumerate() {
                let start = t * chunk;
                let er = &eval_row;
                s.spawn(move || {
                    for k in 0..pc.len() {
                        let (pv, qv) = er(start + k);
                        pc[k] = pv;
                        qc[k] = qv;
                    }
                });
            }
        });
    } else {
        for r in 0..n_rows {
            let (pv, qv) = eval_row(r);
            p_out[r] = pv;
            q_out[r] = qv;
        }
    }
    (p_out, q_out)
}

/// Verify ALL `n_rows × 235` AIR constraints vanish AND LogUp grand sum + public statement == `0`!
pub fn verify_reccpu_trace_direct(trace: &RecCpuTrace) -> Result<(), String> {
    let profile = trace.profile;
    let n_rows = profile.n_rows();
    let l = profile.log_rows;
    let bb = profile.boot_blocks;

    let alpha_air = EF([
        F(0x0123_4567_89ab_cdef),
        F(0x2468_ace0_1357_9bdf),
        F(0xdead_c0de_1234_5678),
    ]);
    let gamma = EF([
        F(0x1111_2222_3333_4444),
        F(0x5555_6666_7777_8888),
        F(0x9999_aaaa_bbbb_cccc),
    ]);
    let beta = EF([
        F(0x1357_9bdf_2468_ace0),
        F(0x0fed_cba9_8765_4321),
        F(0xcafe_babe_dead_beef),
    ]);

    // 1. Row-by-row 235-constraint check
    for r in 0..n_rows {
        let mut xb = vec![EF::ZERO; l];
        for b in 0..l {
            if ((r >> b) & 1) == 1 {
                xb[b] = EF::ONE;
            }
        }
        let col_ef: [EF; N_COLS] = std::array::from_fn(|c| EF::from_base(trace.rows[r][c]));
        let nr = shift_row(r, n_rows);
        let nxt_ef: [EF; N_NEXT] = std::array::from_fn(|c| EF::from_base(trace.rows[nr][c]));
        let (air_v, cs) = eval_reccpu_air_detailed(&xb, &col_ef, &nxt_ef, &trace.rom_hash, alpha_air, bb);
        if air_v != EF::ZERO {
            let mut failed = Vec::new();
            for (idx, &cv) in cs.iter().enumerate() {
                if cv != EF::ZERO {
                    failed.push(idx);
                }
            }
            return Err(format!(
                "RecCPU AIR failed at row {} (pc={}): failing constraints {:?}",
                r, trace.rows[r][COL_PC].0, failed
            ));
        }
    }

    // 2. LogUp grand sum + public statement == 0 (all denominators != 0)
    let (p_leaves, q_leaves) = build_reccpu_gkr_leaves(trace, gamma, beta);
    let mut sum = EF::ZERO;
    for i in 0..n_rows {
        if q_leaves[i] == EF::ZERO {
            return Err(format!("RecCPU GKR leaf {} has zero denominator", i));
        }
        sum = sum.add(p_leaves[i].mul(q_leaves[i].inv()));
    }
    let g2 = gamma.square();
    for &(idx, val) in &trace.pub_consumed {
        let d_pub = beta.sub(
            EF::from_base(TAG_PUB)
                .add(gamma.scale(F(idx)))
                .add(g2.scale(val)),
        );
        if d_pub == EF::ZERO {
            return Err("zero public denominator".into());
        }
        sum = sum.add(d_pub.inv());
    }
    if sum != EF::ZERO {
        return Err(format!("RecCPU LogUp grand sum != 0: {:?}", sum));
    }

    Ok(())
}

/// Empirically check `Δ^{10} == 0` along ALL `L` row variables (verifies `DEG_ZC <= 9` for BOTH `L2_32K` & `L1_64K`!).
pub fn verify_reccpu_zerocheck_degree(trace: &RecCpuTrace) -> Result<(), String> {
    use crate::gkr4_logup::build_eq_table;

    let profile = trace.profile;
    let l = profile.log_rows;
    let n = profile.n_rows();
    let bb = profile.boot_blocks;

    let alpha = EF([F(77), F(88), F(99)]);
    let gamma = EF([F(11), F(22), F(33)]);
    let beta = EF([F(44), F(55), F(66)]);
    let lam = EF([F(101), F(202), F(303)]);
    let alpha_lu = EF([F(404), F(505), F(606)]);
    let tau: Vec<EF> = (0..l).map(|i| EF([F(13 + i as u64), F(29), F(41)])).collect();
    let r_leaf: Vec<EF> = (0..l).map(|i| EF([F(53 + i as u64), F(67), F(71)])).collect();
    let base_pt: Vec<EF> = (0..l).map(|i| EF([F(83 + i as u64), F(97), F(103)])).collect();

    let eval_at = |pt: &[EF]| -> EF {
        let eq_pt = build_eq_table(pt);
        let mut col = [EF::ZERO; N_COLS];
        let mut nxt = [EF::ZERO; N_NEXT];
        for r in 0..n {
            let w = eq_pt[r];
            for c in 0..N_COLS {
                col[c] = col[c].add(w.scale(trace.rows[r][c]));
            }
            let nr = shift_row(r, n);
            for c in 0..N_NEXT {
                nxt[c] = nxt[c].add(w.scale(trace.rows[nr][c]));
            }
        }
        let (air_v, leaf_eq) =
            eval_reccpu_combined(pt, &r_leaf, &col, &nxt, &trace.rom_hash, alpha, gamma, beta, lam, bb);
        eval_eq(&tau, pt).mul(air_v).add(alpha_lu.mul(leaf_eq))
    };

    for b in 0..l {
        let mut ys = [EF::ZERO; DEG_ZC + 2];
        for t in 0..(DEG_ZC + 2) {
            let mut pt = base_pt.clone();
            pt[b] = EF::from_base(F(t as u64));
            ys[t] = eval_at(&pt);
        }
        let mut d = ys.to_vec();
        for _ in 0..(DEG_ZC + 1) {
            let mut nd = Vec::with_capacity(d.len() - 1);
            for i in 0..(d.len() - 1) {
                nd.push(d[i + 1].sub(d[i]));
            }
            d = nd;
        }
        if d[0] != EF::ZERO {
            return Err(format!("RecCPU Zerocheck degree > {} in var x_{}", DEG_ZC, b));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reccpu_isa::{build_toy_trace, RecCpuProfile};

    #[test]
    fn test_reccpu_toy_4k_and_l1_boot384_air_and_degree() {
        // 1. Toy 4K (boot_blocks=128)
        let tr4k = build_toy_trace(RecCpuProfile::TOY_4K);
        verify_reccpu_trace_direct(&tr4k).expect("TOY_4K direct trace verify failed");
        verify_reccpu_zerocheck_degree(&tr4k).expect("TOY_4K degree check failed");

        // 2. Toy 8K with boot_blocks=384 (exercises L1's 384-block boot window & degree <= 9 fast!)
        let prof_8k_384 = RecCpuProfile {
            name: "Test-8K-B384",
            log_rows: 13,
            boot_blocks: 384,
        };
        let tr8k = build_toy_trace(prof_8k_384);
        verify_reccpu_trace_direct(&tr8k).expect("8K boot_blocks=384 direct trace verify failed");
        verify_reccpu_zerocheck_degree(&tr8k).expect("8K boot_blocks=384 degree check failed");

        // 3. Mutation rejection: flip one cell in execution row -> must fail!
        let mut bad = tr4k.clone();
        bad.rows[3075][0] = bad.rows[3075][0].add(F::ONE);
        assert!(verify_reccpu_trace_direct(&bad).is_err(), "mutated cell wrongly accepted");
    }
}
