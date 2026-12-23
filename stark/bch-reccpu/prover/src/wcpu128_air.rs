#![allow(dead_code)]
//! Unified **`WCPU-128`** AIR & 4-Fraction GKR-LogUp Leaf Evaluator (`N_COLS = 128`, `N_NEXT = 32`, `DEG_ZC = 9`).
//!
//! Works identically for BOTH **`WCPU-128(4K)`** (`LOG_ROWS = 12`) and **`WCPU-128(8K)`** (`LOG_ROWS = 13`):
//! - **Shared 2-Row `DM-GL16` (`R_F = 8, R_P = 26`) Permutation** — ZERO `M_E^{-1}`, ZERO `M_I^{-1}`:
//!     * `FR0` (`16` S-boxes for `PERM_A` + `16` S-boxes for `PERM_B`, sharing ONE `M_E`),
//!     * `FR1..FR3` (`48` S-boxes + `3` `M_E`, 100% shared via linear `RC` mux!),
//!     * `PR0..PR12` (`13` S-boxes + `13` `M_I`, 100% shared via linear `RC_INT` mux!),
//!     * Built-in Davies-Meyer feed-forward on `IS_PERM_B_DM` directly into `R5[0..3], R6[0..2]`!
//! - **Exact `DEG_ZC = 9`** (`Δ^10 == 0` on ALL hypercube variables `r_zc[0..LOG_ROWS]`)!
//! - Forward Horner accumulation (`acc = acc * alpha + c_i`) for minimal `L1_PLONK` circuit rows!

use crate::dm_gl16::{
    apply_me_ef, apply_mi_ef, sbox7_ef, Digest5, DOMAIN_FS_IN, DOMAIN_LEAF, DOMAIN_NODE_3,
    RC_FINAL, RC_INIT, RC_INT, T,
};
use crate::field::{EF, F};
use crate::wcpu128_isa::{
    bf8_stage_consts, Wcpu128Trace, BUF_ADDR_BASE, COL_AUX_B1, COL_AUX_B2, COL_C_ALU, COL_C_BF,
    COL_C_DM, COL_F1_A, COL_F1_TS, COL_F1_V0, COL_F1_V1, COL_F1_V2, COL_F2_A, COL_F2_TS, COL_F2_V0,
    COL_F2_V1, COL_F2_V2, COL_F3_A, COL_F3_TS, COL_F3_V0, COL_F3_V1, COL_F3_V2, COL_IDX, COL_IMM,
    COL_INC_PTR, COL_INSTR_PACK, COL_IS_PERM_A, COL_IS_PERM_B, COL_IS_PERM_B_DM, COL_LC, COL_M0,
    COL_M1, COL_M2, COL_M3, COL_M3_T0, COL_M3_T1, COL_MEM_LD, COL_MEM_ST, COL_OP_S0, COL_OP_S1,
    COL_PC, COL_PR_IN, COL_PTR0, COL_PTR1, COL_RB0, COL_RB1, COL_SCR, COL_T0, COL_T1, COL_T2,
    COL_TAG_F12, COL_U11_B0, COL_U11_B1, COL_U11_B2, COL_USE_PTR1, COL_Y, DOMAIN_WCPU_ROM, N_COLS,
    N_NEXT, TAG_PUB,
};

pub const WCPU_N_CONSTRAINTS: usize = 369;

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

#[derive(Copy, Clone, Debug)]
pub struct WcpuRowIndicators {
    pub clk: EF,
    pub r0: EF,
    pub r1: EF,
    pub is_u10: EF,
    pub is_ram: EF,
    pub is_boot: EF,
    pub is_exec_win: EF,
    pub eq_boot_start: EF,
    pub eq_exec_start: EF,
}

/// Analytic row window indicators:
/// - `LOG_ROWS <= 13` (`W4K` / `W8K`, `EXEC_START = 640`):
///   `0..256`: `T_U10`, `256..384`: `T_RAM` (`256` slots), `384..640`: `BOOT` (`512` ROM words), `640..N`: `EXEC`
/// - `LOG_ROWS >= 14` (`W16K`, `EXEC_START = 1,024`):
///   `0..256`: `T_U10`, `256..512`: `T_RAM` (`512` slots), `512..1024`: `BOOT` (`1,024` ROM words), `1024..N`: `EXEC`
pub fn eval_wcpu_row_indicators(r_zc: &[EF]) -> WcpuRowIndicators {
    let l = r_zc.len();
    assert!(l >= 12);
    let one = EF::ONE;

    let mut lo7_0 = one.sub(r_zc[0]);
    let mut clk = r_zc[0];
    for b in 1..7 {
        lo7_0 = lo7_0.mul(one.sub(r_zc[b]));
        clk = clk.add(r_zc[b].scale(F(1u64 << b)));
    }
    for b in 7..l {
        clk = clk.add(r_zc[b].scale(F(1u64 << b)));
    }
    let lo9_0 = lo7_0.mul(one.sub(r_zc[7])).mul(one.sub(r_zc[8]));

    let mut hi11 = one;
    for b in 11..l {
        hi11 = hi11.mul(one.sub(r_zc[b]));
    }
    let hi10 = one.sub(r_zc[10]).mul(hi11);

    let r7 = r_zc[7];
    let r8 = r_zc[8];
    let r9 = r_zc[9];
    let om7 = one.sub(r7);
    let om8 = one.sub(r8);
    let om9 = one.sub(r9);

    let om9_hi10 = om9.mul(hi10);
    let is_u10 = om8.mul(om9_hi10);

    let (is_ram, is_boot, is_exec_win, eq_boot_start, eq_exec_start) = if l <= 13 {
        // W4K / W8K: RAM = 256..384, BOOT = 384..896 (1,024 ROM words), EXEC = 896..N
        let r8_om9_hi10 = r8.mul(om9_hi10);
        let is_ram = om7.mul(r8_om9_hi10);
        let boot_lo = r7.mul(r8_om9_hi10); // 384..512
        let top_128 = r7.mul(r8).mul(r9).mul(hi10); // 896..1024
        let is_boot = hi10.sub(is_u10).sub(is_ram).sub(top_128);
        let is_exec_win = one.sub(hi10).add(top_128);
        let eq_boot_start = lo7_0.mul(boot_lo); // row 384
        let eq_exec_start = lo7_0.mul(top_128); // row 896
        (is_ram, is_boot, is_exec_win, eq_boot_start, eq_exec_start)
    } else {
        // W16K: RAM = 256..512, BOOT = 512..2048 (3,072 ROM words), EXEC = 2048..N
        let mut hi12 = one;
        for b in 12..l {
            hi12 = hi12.mul(one.sub(r_zc[b]));
        }
        let is_ram = r8.mul(om9_hi10);
        let boot_512 = r9.mul(hi10); // 512..1024
        let boot_1024 = r_zc[10].mul(hi11); // 1024..2048
        let is_boot = boot_512.add(boot_1024);
        let is_exec_win = one.sub(hi11); // 2048..16384
        let eq_boot_start = lo9_0.mul(boot_512); // row 512
        let eq_exec_start = lo9_0.mul(om9).mul(one.sub(r_zc[10])).mul(r_zc[11]).mul(hi12); // row 2048
        (is_ram, is_boot, is_exec_win, eq_boot_start, eq_exec_start)
    };

    WcpuRowIndicators {
        clk,
        r0: r_zc[0],
        r1: r_zc[1],
        is_u10,
        is_ram,
        is_boot,
        is_exec_win,
        eq_boot_start,
        eq_exec_start,
    }
}

/// Evaluate all `247` `WCPU-128` AIR constraints with forward Horner accumulation (`acc = acc * alpha + c_i`).
pub fn eval_wcpu128_air_detailed(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    alpha_air: EF,
) -> (EF, [EF; WCPU_N_CONSTRAINTS]) {
    let one = EF::ONE;
    let ind = eval_wcpu_row_indicators(r_zc);
    let clk = ind.clk;
    let r0 = ind.r0;
    let r1 = ind.r1;
    let is_u10 = ind.is_u10;
    let is_ram = ind.is_ram;
    let is_boot = ind.is_boot;
    let is_exec_win = ind.is_exec_win;
    let eq_boot_start = ind.eq_boot_start;
    let eq_exec_start = ind.eq_exec_start;

    let mut cs = [EF::ZERO; WCPU_N_CONSTRAINTS];
    let mut ci = 0usize;
    macro_rules! push {
        ($v:expr) => {{
            cs[ci] = $v;
            ci += 1;
        }};
    }

    let is_perm_a = col[COL_IS_PERM_A];
    let is_perm_b = col[COL_IS_PERM_B];
    let is_perm_b_dm = col[COL_IS_PERM_B_DM];
    let is_perm_b_any = is_perm_b.add(is_perm_b_dm);
    let is_perm_all = is_perm_a.add(is_perm_b_any);

    let c_alu = col[COL_C_ALU];
    let c_bf = col[COL_C_BF];
    let c_dm = col[COL_C_DM];
    let c_sum = c_alu.add(c_bf).add(c_dm);

    let is_exec_cpu = is_exec_win.mul(one.sub(is_perm_b_any));
    let c_sys = is_exec_cpu.sub(c_sum);

    // Boot sub-row indicators (r0, r1)
    let om_r0 = one.sub(r0);
    let om_r1 = one.sub(r1);
    let boot_emit = is_boot.mul(om_r1);
    let boot_emit0 = boot_emit.mul(om_r0);
    let boot_emit1 = boot_emit.mul(r0);
    let boot_perm = is_boot.mul(r1);
    let boot_perm_a = boot_perm.mul(om_r0);
    let boot_perm_b = boot_perm.mul(r0);

    // Instruction decode bits
    let s0 = col[COL_OP_S0];
    let s1 = col[COL_OP_S1];
    let rb0 = col[COL_RB0];
    let rb1 = col[COL_RB1];
    let imm = col[COL_IMM];
    let mem_ld = col[COL_MEM_LD];
    let mem_st = col[COL_MEM_ST];
    let use_ptr1 = col[COL_USE_PTR1];
    let inc_ptr = col[COL_INC_PTR];
    let m3_t0 = col[COL_M3_T0];
    let m3_t1 = col[COL_M3_T1];
    let is_mem = mem_ld.add(mem_st);

    let sub11 = s0.mul(s1);
    let sub10 = s0.sub(sub11);
    let sub01 = s1.sub(sub11);
    let sub00 = one.sub(s0).sub(s1).add(sub11);

    let cbf_s00 = c_bf.mul(sub00);
    let op_bf_any = c_bf.mul(sub10);
    let op_bf_hi = op_bf_any.mul(rb1);
    let op_bf = op_bf_any.sub(op_bf_hi);
    let op_sc2 = op_bf_hi.mul(rb0);
    let op_mle = op_bf_hi.sub(op_sc2);
    let op_rot_any = c_bf.mul(sub01);
    let op_upow = op_rot_any.mul(rb1);
    let op_rot = op_rot_any.sub(op_upow);
    let op_set_r0_any = c_bf.mul(sub11);
    let op_set_r0_hi = op_set_r0_any.mul(rb1);
    let op_set_r0_lo = op_set_r0_any.sub(op_set_r0_hi);
    let op_adv = op_set_r0_lo.mul(rb0);
    let op_set_r0_imm = op_set_r0_lo.sub(op_adv);
    let op_bf8 = op_set_r0_hi.mul(rb0);
    let op_abs11 = op_set_r0_hi.sub(op_bf8);

    let op_bf_buf = cbf_s00.mul(rb0).mul(rb1);
    let op_pop2_any = op_bf_buf.add(op_mle);
    let op_assert_z = cbf_s00.mul(rb1).mul(one.sub(rb0));

    let op_perm = c_dm.mul(sub00);
    let op_perm_dm = op_perm.mul(rb0);
    let op_dm_abs_any = c_dm.mul(sub10);
    let op_buf_any = op_dm_abs_any.mul(rb1);
    let op_dm_abs_lo = op_dm_abs_any.sub(op_buf_any);
    let op_m3_start = op_dm_abs_lo.mul(rb0);
    let op_dm_abs = op_dm_abs_lo.sub(op_m3_start);
    let op_buf_pop = op_buf_any.mul(rb0);
    let op_buf_push = op_buf_any.sub(op_buf_pop);
    let op_m3 = c_dm.mul(sub01);
    let op_set_sc = c_dm.mul(sub11);
    let op_spg = op_set_sc.mul(use_ptr1);
    let op_set_sc_reg = op_set_sc.sub(op_spg);

    let spg_rb1 = op_spg.mul(rb1);
    let spg_rb0 = op_spg.mul(rb0);
    let spg_sqz = spg_rb1.mul(rb0);
    let spg_zero = spg_rb1.sub(spg_sqz);
    let spg_fs = spg_rb0.sub(spg_sqz);
    let spg_leaf = op_spg.sub(spg_rb0).sub(spg_zero);
    let op_spg_reset = op_spg.sub(spg_sqz);

    let op_range = c_sys.mul(sub00);
    let op_range_u33 = op_range.mul(rb0);
    let op_pub = c_sys.mul(sub10);
    let op_loop = c_sys.mul(sub01);
    let op_halt = c_sys.mul(sub11);

    let abs_c3 = use_ptr1.mul(inc_ptr);
    let abs_c1 = use_ptr1.sub(abs_c3);
    let abs_c2 = inc_ptr.sub(abs_c3);
    let abs_c0 = one.sub(use_ptr1).sub(inc_ptr).add(abs_c3);
    let abs_m12 = op_abs11.mul(one.sub(abs_c3));
    let abs_m3 = op_abs11.mul(abs_c1.add(abs_c2));
    let bf_buf_m3 = op_pop2_any.mul(one.sub(use_ptr1));

    // ==================== Group 1: Global Perm-Flag & Class-Flag Invariants (19 constraints) ====================
    push!(is_perm_a.mul(is_perm_a.sub(one)));
    push!(is_perm_b.mul(is_perm_b.sub(one)));
    push!(is_perm_b_dm.mul(is_perm_b_dm.sub(one)));
    push!(is_perm_all.mul(is_perm_all.sub(one))); // mutually exclusive {0, 1}

    let is_tbl_any = is_u10.add(is_ram);
    push!(is_tbl_any.mul(is_perm_all));
    push!(is_boot.mul(is_perm_a.sub(boot_perm_a)));
    push!(is_boot.mul(is_perm_b.sub(boot_perm_b)));
    push!(is_boot.mul(is_perm_b_dm));
    push!(is_exec_cpu.mul(is_perm_a.sub(op_perm).sub(op_m3)));

    let enter_b_dm = op_m3.add(op_perm_dm);
    let enter_b_std = is_perm_a.sub(enter_b_dm);
    let boot_or_exec = is_boot.add(is_exec_win);
    push!(boot_or_exec.mul(nxt[COL_IS_PERM_B].sub(enter_b_std)));
    push!(boot_or_exec.mul(nxt[COL_IS_PERM_B_DM].sub(enter_b_dm)));

    for cf in [c_alu, c_bf, c_dm, c_sum] {
        push!(cf.mul(cf.sub(one)));
    }
    push!(one.sub(is_exec_cpu).mul(c_sum));

    // Zero LogUp multiplicities on boot_perm and exec PERM_B rows
    let zero_m_all = boot_perm.add(is_perm_b_any);
    push!(zero_m_all.mul(col[COL_M0]));
    push!(zero_m_all.mul(col[COL_M1]));
    push!(zero_m_all.mul(col[COL_M2]));
    push!(zero_m_all.mul(col[COL_M3]));

    // ==================== Group 2: Shared 2-Row DM-GL16 Permutation (125 constraints, deg <= 8) ====================
    // 2a. Shared 13 Partial Rounds (`PR0..12` starting from `PR_IN`, outputting `pr_out`, deg 1!)
    let mut pr_st: [EF; T] = std::array::from_fn(|j| col[COL_PR_IN + j]);
    for k in 0..13 {
        let rc_lo = RC_INT[k];
        let rc_delta = RC_INT[13 + k].sub(rc_lo);
        let rc_k = EF::from_base(rc_lo).add(is_perm_b_any.scale(rc_delta));
        let yk = col[COL_Y + k];
        let sb = sbox7_ef(pr_st[0].add(rc_k));
        push!(is_perm_all.mul(yk.sub(sb)));
        pr_st[0] = yk;
        apply_mi_ef(&mut pr_st);
    }
    // Bind `PR_IN` on `PERM_B` (`PR_IN == S`) and `pr_out` on `PERM_A` (`nxt == pr_out`)
    for j in 0..T {
        push!(is_perm_b_any.mul(col[COL_PR_IN + j].sub(col[j])));
    }
    for j in 0..T {
        push!(is_perm_a.mul(nxt[j].sub(pr_st[j])));
    }

    // 2b. `FR0` (`16` S-boxes for `PERM_A` on `M_E(S)`, `16` S-boxes for `PERM_B` on `pr_st`, sharing ONE `M_E`!)
    let mut me_s: [EF; T] = std::array::from_fn(|j| col[j]);
    apply_me_ef(&mut me_s);
    let mut t_me0 = [EF::ZERO; T];
    for j in 0..T {
        let sb_a = sbox7_ef(me_s[j].add_base(RC_INIT[0][j]));
        let sb_b = sbox7_ef(pr_st[j].add_base(RC_FINAL[0][j]));
        t_me0[j] = is_perm_a.mul(sb_a).add(is_perm_b_any.mul(sb_b));
    }
    apply_me_ef(&mut t_me0);
    for j in 0..T {
        push!(is_perm_all.mul(col[COL_T0 + j]).sub(t_me0[j]));
    }

    // 2c. Shared `FR1` (`T0 -> T1`)
    let mut t_me1 = [EF::ZERO; T];
    for j in 0..T {
        let rc0 = RC_INIT[1][j];
        let rc_d = RC_FINAL[1][j].sub(rc0);
        let rc = EF::from_base(rc0).add(is_perm_b_any.scale(rc_d));
        t_me1[j] = sbox7_ef(col[COL_T0 + j].add(rc));
    }
    apply_me_ef(&mut t_me1);
    for j in 0..T {
        push!(is_perm_all.mul(col[COL_T1 + j].sub(t_me1[j])));
    }

    // 2d. Shared `FR2` (`T1 -> T2`)
    let mut t_me2 = [EF::ZERO; T];
    for j in 0..T {
        let rc0 = RC_INIT[2][j];
        let rc_d = RC_FINAL[2][j].sub(rc0);
        let rc = EF::from_base(rc0).add(is_perm_b_any.scale(rc_d));
        t_me2[j] = sbox7_ef(col[COL_T1 + j].add(rc));
    }
    apply_me_ef(&mut t_me2);
    for j in 0..T {
        push!(is_perm_all.mul(col[COL_T2 + j].sub(t_me2[j])));
    }

    // 2e. Shared `FR3` (`T2 -> fr_out`):
    //     - `PERM_A`: `PR_IN[j] == fr_out[j]`
    //     - `PERM_B` (std): `nxt[j] == fr_out[j]`
    //     - `PERM_B_DM`: `nxt[16+j] - col[16+j] == fr_out[j]` (j < 5), `nxt[0..16]` unconstrained!
    let mut t_me3 = [EF::ZERO; T];
    for j in 0..T {
        let rc0 = RC_INIT[3][j];
        let rc_d = RC_FINAL[3][j].sub(rc0);
        let rc = EF::from_base(rc0).add(is_perm_b_any.scale(rc_d));
        t_me3[j] = sbox7_ef(col[COL_T2 + j].add(rc));
    }
    apply_me_ef(&mut t_me3);
    for j in 0..T {
        if j < 5 {
            let lhs = is_perm_a
                .mul(col[COL_PR_IN + j])
                .add(is_perm_b.mul(nxt[j]))
                .add(is_perm_b_dm.mul(nxt[16 + j].sub(col[16 + j])));
            push!(lhs.sub(is_perm_all.mul(t_me3[j])));
        } else {
            let gate_ab = is_perm_a.add(is_perm_b);
            let lhs = is_perm_a.mul(col[COL_PR_IN + j]).add(is_perm_b.mul(nxt[j]));
            push!(lhs.sub(gate_ab.mul(t_me3[j])));
        }
    }

    // ==================== Group 3: `T_U10` (`0..256`), `T_RAM` (`256..384`), `BOOT` (`384..512`) (46 constraints) ====================
    // 3a. `T_U10` (`4*clk + 0..3`)
    let clk4 = clk.scale(F(4));
    push!(is_u10.mul(col[COL_PC].sub(clk4)));
    push!(is_u10.mul(col[COL_F1_A].sub(clk4.add(one))));
    push!(is_u10.mul(col[COL_F2_A].sub(clk4.add_base(F(2)))));
    push!(is_u10.mul(col[COL_F3_A].sub(clk4.add_base(F(3)))));
    push!(is_u10.mul(col[COL_INSTR_PACK]));

    // 3b. `T_RAM` (`slot0 = 2*(clk - 256)`, `slot1 = slot0 + 1`)
    let slot0 = clk.scale(F(2)).sub(EF::from_base(F(512)));
    let slot1 = slot0.add(one);
    push!(is_ram.mul(col[COL_PC].sub(slot0)));
    push!(is_ram.mul(col[COL_INSTR_PACK]));
    push!(is_ram.mul(col[COL_F1_A].sub(slot0)));
    push!(is_ram.mul(col[COL_F2_A].sub(slot1)));
    push!(is_ram.mul(col[COL_F3_A].sub(slot1)));
    push!(is_ram.mul(col[COL_M0].sub(one)));
    push!(is_ram.mul(col[COL_M1].add(one)));
    push!(is_ram.mul(col[COL_M2].sub(one)));
    push!(is_ram.mul(col[COL_M3].add(one)));

    // 3c. `BOOT` start (`row 384`: `S[11] = DOMAIN_WCPU_ROM`, rest 0) & `BOOT_EMIT` PCs (`pc0 = 2*clk + 2*r0 - 767`)
    for j in 0..T {
        let tgt = if j == 11 {
            col[j].sub(EF::from_base(DOMAIN_WCPU_ROM))
        } else {
            col[j]
        };
        push!(eq_boot_start.mul(tgt));
    }
    let boot_pc_off = if r_zc.len() <= 13 { F(767) } else { F(1023) };
    let boot_pc0 = clk.scale(F(2)).add(r0.scale(F(2))).sub(EF::from_base(boot_pc_off));
    push!(boot_emit.mul(col[COL_PC].sub(boot_pc0)));
    push!(boot_emit.mul(col[COL_F1_A].sub(col[COL_PC]).sub(one)));
    push!(boot_emit.mul(col[COL_F2_A].sub(col[COL_PC]).sub(EF::from_base(F(2)))));
    push!(boot_emit.mul(col[COL_F3_A].sub(col[COL_PC]).sub(EF::from_base(F(3)))));

    // 3d. `EXEC` start (`row 512`: `S[0..5] == rom_hash[0..5]`, `PC == 1`, `LC == 0`, `IS_PERM_B/DM == 0`)
    for j in 0..5 {
        push!(eq_exec_start.mul(col[j].sub(EF::from_base(rom_hash[j]))));
    }
    push!(eq_exec_start.mul(col[COL_PC].sub(one)));
    push!(eq_exec_start.mul(col[COL_LC]));
    push!(eq_exec_start.mul(is_perm_b_any));

    // 3e. Unified `TAG_F12` & zeroed LogUp tuple fields (11 constraints)
    let exec_ld = is_exec_cpu.mul(mem_ld);
    let exec_st = is_exec_cpu.mul(mem_st);
    let exec_mem = exec_ld.add(exec_st);
    let is_tag4_f12 = is_u10
        .add(op_range)
        .add(op_buf_any)
        .add(op_pop2_any)
        .add(op_abs11)
        .add(op_bf8);
    push!(is_tag4_f12
        .mul(col[COL_TAG_F12].sub(EF::from_base(F(4))))
        .add(is_ram.mul(col[COL_TAG_F12].sub(EF::from_base(F(2)))))
        .add(boot_emit.mul(col[COL_TAG_F12].sub(one)))
        .add(exec_mem.mul(col[COL_TAG_F12].sub(EF::from_base(F(2)))))
        .add(op_pub.mul(col[COL_TAG_F12].sub(EF::from_base(F(3))))));

    let g_f1_v0 = is_u10.add(op_range).add(op_pub);
    push!(g_f1_v0.mul(col[COL_F1_V0]).sub(op_pub.mul(col[0])));
    let g_f1_hi = g_f1_v0.add(boot_emit);
    push!(g_f1_hi.mul(col[COL_F1_V1]));
    push!(g_f1_hi.mul(col[COL_F1_V2]));
    push!(g_f1_hi.add(op_buf_any).add(op_pop2_any).mul(col[COL_F1_TS]));

    let g_f2_v0 = is_u10.add(is_ram).add(op_range_u33);
    push!(g_f2_v0.mul(col[COL_F2_V0]));
    let g_f2_hi = g_f2_v0.add(boot_emit);
    push!(g_f2_hi.mul(col[COL_F2_V1]));
    push!(g_f2_hi.mul(col[COL_F2_V2]));
    push!(g_f2_hi.add(op_buf_any).add(op_pop2_any).mul(col[COL_F2_TS]));

    let g_f3_v0 = is_u10.add(exec_mem).add(op_range_u33);
    push!(g_f3_v0.mul(col[COL_F3_V0]));
    let g_f3_hi = g_f3_v0.add(boot_emit);
    push!(g_f3_hi.mul(col[COL_F3_V1]));
    push!(g_f3_hi.mul(col[COL_F3_V2]));
    push!(g_f3_hi.add(op_buf_any).add(op_pop2_any).add(op_bf8).mul(col[COL_F3_TS]));

    // ==================== Group 4: VLIW CPU Execution, RAM, Merkle3, Range, Loop & Transitions (57 constraints) ====================
    // 4a. Decode bits boolean & `INSTR_PACK` check (10 constraints)
    for v in [s0, s1, rb0, rb1, mem_ld, mem_st, use_ptr1, inc_ptr] {
        push!(is_exec_cpu.mul(v.mul(v.sub(one))));
    }
    push!(is_exec_cpu.mul(mem_ld.mul(mem_st)));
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
    push!(is_exec_cpu.mul(col[COL_INSTR_PACK].sub(pack_exp)));

    // Illegal ops / RAM exclusion & multiplicities (5 constraints)
    push!(c_dm.add(c_sys).add(op_rot_any).add(c_bf.mul(rb1)).mul(is_mem));
    push!(is_exec_cpu.mul(col[COL_M0]).add(is_exec_cpu.sub(op_halt)));
    let push_m = op_buf_push.mul(imm);
    push!(is_exec_cpu
        .mul(col[COL_M1])
        .add(exec_mem)
        .add(op_range)
        .add(op_pub)
        .sub(push_m)
        .add(op_buf_pop)
        .add(op_pop2_any)
        .sub(abs_m12)
        .add(op_bf8));
    push!(is_exec_cpu
        .mul(col[COL_M2])
        .sub(exec_mem)
        .add(op_range_u33)
        .sub(push_m)
        .add(op_buf_pop)
        .add(op_pop2_any)
        .sub(abs_m12)
        .add(op_bf8));
    push!(is_exec_cpu
        .mul(col[COL_M3])
        .add(exec_mem)
        .add(op_range_u33)
        .sub(push_m)
        .add(op_buf_pop)
        .sub(bf_buf_m3)
        .sub(abs_m3)
        .sub(op_bf8));

    // 4b. Parallel VLIW RAM + `RANGE_U11` / `RANGE_U33` + `PUB_CONSUME` (13 constraints)
    let u11_b0 = col[COL_U11_B0];
    let u11_b1 = col[COL_U11_B1];
    let u11_b2 = col[COL_U11_B2];
    let dt_b3 = col[COL_AUX_B1];
    let mem_or_rng = exec_mem.add(op_range);
    push!(mem_or_rng.mul(u11_b0.mul(u11_b0.sub(one))));
    push!(mem_or_rng.mul(u11_b1.mul(u11_b1.sub(one))));
    push!(mem_or_rng.mul(u11_b2.mul(u11_b2.sub(one))));
    push!(exec_mem.mul(dt_b3.mul(dt_b3.sub(one))));

    let ptr_val = one
        .sub(use_ptr1)
        .mul(col[COL_PTR0])
        .add(use_ptr1.mul(col[COL_PTR1]));
    let mem_addr = ptr_val.add(one.sub(op_bf).mul(imm));
    push!(exec_mem.mul(col[COL_F1_A].sub(mem_addr)));
    push!(exec_mem.mul(col[COL_F2_A].sub(col[COL_F1_A])));
    push!(exec_mem.mul(col[COL_F2_TS].sub(clk.add(one))));
    let dt_recon = col[COL_F3_A]
        .add(u11_b0.scale(F(1024)))
        .add(u11_b1.scale(F(2048)))
        .add(u11_b2.scale(F(4096)))
        .add(dt_b3.scale(F(8192)));
    push!(exec_mem.mul(clk.sub(col[COL_F1_TS]).sub(dt_recon)));
    for lane in 0..3 {
        push!(exec_mem
            .mul(col[COL_F2_V0 + lane])
            .sub(exec_ld.mul(col[COL_F1_V0 + lane]))
            .sub(exec_st.mul(col[lane])));
    }

    let u11_l0 = col[COL_F1_A].add(u11_b0.scale(F(1024)));
    let u11_l1 = col[COL_F2_A].add(u11_b1.scale(F(1024)));
    let u11_l2 = col[COL_F3_A].add(u11_b2.scale(F(1024)));
    push!(op_range
        .mul(col[0].sub(u11_l0))
        .sub(op_range_u33.mul(u11_l1.scale(F(2048)).add(u11_l2.scale(F(4_194_304))))));
    push!(op_range.mul(col[1]));
    push!(op_range.mul(col[2]));
    push!(op_pub.mul(col[COL_F1_A].sub(col[COL_IDX])));
    push!(op_pub.mul(col[1]));
    push!(op_pub.mul(col[2]));

    // 4c. `OP_MERKLE3_STEP` checks (`9` constraints: trit bits, `S[15]==DOMAIN_NODE_3`, `ch_{trit}==cur`!)
    push!(op_m3.mul(m3_t0.mul(m3_t0.sub(one))));
    push!(op_m3.mul(m3_t1.mul(m3_t1.sub(one))));
    push!(op_m3.mul(m3_t0.mul(m3_t1)));
    push!(op_m3.mul(col[15].sub(EF::from_base(DOMAIN_NODE_3))));
    let t_is0 = one.sub(m3_t0).sub(m3_t1);
    for j in 0..5 {
        let sel = t_is0
            .mul(col[j])
            .add(m3_t0.mul(col[5 + j]))
            .add(m3_t1.mul(col[10 + j]));
        push!(op_m3.mul(sel.sub(col[16 + j])));
    }

    // 4d. `ASSERT_ZERO` / `ASSERT_EQ_PTR0` / `ASSERT_R56_EQ_R12` / `ASSERT_R1_EQ_PTR0` (`9` constraints)
    let op_az_hi = op_assert_z.mul(inc_ptr);
    let op_az_lo = op_assert_z.sub(op_az_hi);
    push!(op_az_lo.mul(col[0].sub(use_ptr1.mul(col[COL_PTR0]))));
    push!(op_az_lo.mul(col[1]));
    push!(op_az_lo.mul(col[2]));
    let om_up1_az = one.sub(use_ptr1);
    for l in 0..3 {
        let tgt_r1 = if l == 0 { col[COL_PTR0] } else { EF::ZERO };
        push!(op_az_hi.mul(
            om_up1_az
                .mul(col[16 + l].sub(col[3 + l]))
                .add(use_ptr1.mul(col[3 + l].sub(tgt_r1)))
        ));
        push!(op_az_hi.mul(om_up1_az.mul(col[19 + l].sub(col[6 + l]))));
    }

    // 4e. `OP_LOOP_DEC` (`5` constraints)
    let inv_lc = col[COL_F1_V0];
    let lc_zero = col[COL_F1_V1];
    let om_lc_z = one.sub(lc_zero);
    push!(op_loop.mul(lc_zero.mul(lc_zero.sub(one))));
    push!(op_loop.mul(lc_zero.mul(col[COL_LC])));
    push!(op_loop.mul(col[COL_LC].mul(inv_lc).sub(om_lc_z)));
    push!(op_loop.mul(nxt[COL_LC].sub(om_lc_z.mul(col[COL_LC].sub(one)))));
    let loop_nxt_pc = lc_zero.mul(col[COL_PC].add(one)).add(om_lc_z.mul(imm));
    push!(op_loop.mul(nxt[COL_PC].sub(loop_nxt_pc)));

    // 4f. SIMD & `TAG_BUF` Streaming Ops (`83` constraints, all deg <= 8!)
    // 4f-1. Unified `TAG_BUF` address checks (`3` constraints)
    let buf_base_f = EF::from_base(F(BUF_ADDR_BASE));
    let ptr0_buf = col[COL_PTR0].add(buf_base_f);
    let ptr1_buf = col[COL_PTR1].add(buf_base_f);
    let ptr_sel_buf = ptr_val.add(buf_base_f);
    let buf_p0_ops = op_pop2_any.add(abs_m12).add(op_bf8);
    push!(op_buf_any
        .mul(col[COL_F1_A].sub(ptr_sel_buf))
        .add(buf_p0_ops.mul(col[COL_F1_A].sub(ptr0_buf))));
    push!(op_buf_any
        .add(buf_p0_ops)
        .mul(col[COL_F2_A].sub(col[COL_F1_A]).sub(one)));
    push!(op_buf_any
        .add(abs_m3)
        .mul(col[COL_F3_A].sub(col[COL_F1_A]).sub(EF::from_base(F(2))))
        .add(bf_buf_m3.add(op_bf8).mul(col[COL_F3_A].sub(ptr1_buf))));

    // 4f-2. `BUF_POP3` (`imm=0`: R5..R7, `imm=1`: HORNER3, `imm=2`: EQ_BASE3 — `25` constraints)
    let b_m1 = col[COL_AUX_B1];
    let b_m2 = col[COL_AUX_B2];
    let b_m0 = one.sub(b_m1).sub(b_m2);
    push!(op_buf_pop.mul(b_m1.mul(b_m1.sub(one))));
    push!(op_buf_pop.mul(b_m2.mul(b_m2.sub(one))));
    push!(op_buf_pop.mul(b_m1.mul(b_m2)));
    push!(op_buf_pop.mul(imm.sub(b_m1).sub(b_m2.scale(F(2)))));

    let f1_v = [col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2]];
    let f2_v = [col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2]];
    let f3_v = [col[COL_F3_V0], col[COL_F3_V1], col[COL_F3_V2]];
    let f_vs = [f1_v, f2_v, f3_v];
    let mut pop_es = [[EF::ZERO; 3]; 3];
    for k in 0..3 {
        let uk = col[3 + k]; // R1[k]
        let two_u_m1 = uk.add(uk).sub(one);
        let om_u = one.sub(uk);
        for l in 0..3 {
            let ek = col[COL_SCR + 6 + 3 * k + l];
            pop_es[k][l] = ek;
            let rhs = two_u_m1.mul(f_vs[k][l]).add(if l == 0 { om_u } else { EF::ZERO });
            push!(op_buf_pop.mul(ek.sub(b_m2.mul(rhs))));
        }
    }
    let r0_reg = [col[0], col[1], col[2]];
    let r1_reg = [col[3], col[4], col[5]];
    let r2_reg = [col[6], col[7], col[8]];
    let r3_reg = [col[9], col[10], col[11]];
    let r4_reg = [col[12], col[13], col[14]];
    let r5_reg = [col[16], col[17], col[18]];

    let pop_a0: [EF; 3] = std::array::from_fn(|l| b_m1.mul(r3_reg[l]).add(b_m2.mul(pop_es[0][l])));
    let pop_a1: [EF; 3] = std::array::from_fn(|l| b_m1.mul(r3_reg[l]).add(b_m2.mul(pop_es[1][l])));
    let pop_a2: [EF; 3] = std::array::from_fn(|l| b_m1.mul(r3_reg[l]).add(b_m2.mul(pop_es[2][l])));
    let scr0: [EF; 3] = [col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2]];
    let scr1: [EF; 3] = [col[COL_SCR + 3], col[COL_SCR + 4], col[COL_SCR + 5]];
    let pop_ma = e3_mul_ef(r0_reg, pop_a0);
    let pop_mb = e3_mul_ef(scr0, pop_a1);
    let pop_mc = e3_mul_ef(scr1, pop_a2);
    for l in 0..3 {
        push!(op_buf_pop.mul(scr0[l].sub(pop_ma[l]).sub(b_m1.mul(f1_v[l]))));
    }
    for l in 0..3 {
        push!(op_buf_pop.mul(scr1[l].sub(pop_mb[l]).sub(b_m1.mul(f2_v[l]))));
    }
    for l in 0..3 {
        push!(op_buf_pop.mul(nxt[l].sub(b_m0.mul(r0_reg[l])).sub(pop_mc[l]).sub(b_m1.mul(f3_v[l]))));
    }
    let op_pop_eq = op_buf_pop.mul(b_m2);
    let op_pop_horner = op_buf_pop.mul(b_m1);
    let op_pop_r567 = op_buf_pop.mul(b_m0);
    push!(op_pop_eq.mul(nxt[3].sub(col[5].square())));
    push!(op_pop_eq.mul(nxt[4].sub(nxt[3].square())));
    push!(op_pop_eq.mul(nxt[5].sub(nxt[4].square())));

    // 4f-3. `BUF_POP2_BF_PUSH` (`3` constraints) + `MLE_PAIR` (`3` constraints) + `SC2_STEP` (`6` constraints) + `U_POW_INV` (`8` constraints)
    let rw = [r3_reg[0].mul(imm), r3_reg[1].mul(imm), r3_reg[2].mul(imm)];
    let bf_buf_diff = [f1_v[0].sub(f2_v[0]), f1_v[1].sub(f2_v[1]), f1_v[2].sub(f2_v[2])];
    let p_bf_buf = e3_mul_ef(bf_buf_diff, rw);
    let om_up1 = one.sub(use_ptr1);
    for l in 0..3 {
        let out_l = f1_v[l].add(f2_v[l]).add(p_bf_buf[l]);
        let dst_l = use_ptr1.mul(nxt[l]).add(om_up1.mul(f3_v[l]));
        push!(op_bf_buf.mul(dst_l.sub(out_l)));
    }
    let p_mle = e3_mul_ef(f2_v, r3_reg);
    for l in 0..3 {
        let out_l = f1_v[l].add(p_mle[l]);
        let dst_l = use_ptr1.mul(nxt[l]).add(om_up1.mul(f3_v[l]));
        push!(op_mle.mul(dst_l.sub(out_l)));
    }
    let r6_reg = [col[19], col[20], col[21]];
    let p_sc_a = e3_mul_ef(r1_reg, r6_reg);
    let p_sc_b = e3_mul_ef(r1_reg, scr0);
    for l in 0..3 {
        let c1_l = r0_reg[l].sub(r5_reg[l].add(r5_reg[l])).sub(r6_reg[l]);
        push!(op_sc2.mul(scr0[l].sub(c1_l.add(p_sc_a[l]))));
        push!(op_sc2.mul(nxt[l].sub(r5_reg[l].add(p_sc_b[l]))));
    }
    let up_y = col[22];
    let up_u = col[0];
    let up_y2 = col[COL_SCR];
    let up_y4 = col[COL_SCR + 1];
    let up_y8 = col[COL_SCR + 2];
    let up_y16 = col[COL_SCR + 3];
    let up_y32 = col[COL_SCR + 4];
    let up_u2 = col[COL_SCR + 5];
    let up_u4 = col[COL_SCR + 6];
    push!(op_upow.mul(up_y2.sub(up_y.square())));
    push!(op_upow.mul(up_y4.sub(up_y2.square())));
    push!(op_upow.mul(up_y8.sub(up_y4.square())));
    push!(op_upow.mul(up_y16.sub(up_y8.square())));
    push!(op_upow.mul(up_y32.sub(up_y16.square())));
    push!(op_upow.mul(up_u2.sub(up_u.square())));
    push!(op_upow.mul(up_u4.sub(up_u2.square())));
    let up_ypow = one.sub(rb0).mul(up_y16).add(rb0.mul(up_y32));
    push!(op_upow.mul(up_ypow.mul(up_u).sub(one)));

    // 4f-4. `ABS11_PACK4` carry bindings (`5` constraints)
    let op_abs_c0 = op_abs11.mul(abs_c0);
    let op_abs_c1 = op_abs11.mul(abs_c1);
    let op_abs_c2 = op_abs11.mul(abs_c2);
    let op_abs_c3 = op_abs11.mul(abs_c3);
    for l in 0..3 {
        push!(op_abs_c1.mul(f1_v[l].sub(r5_reg[l])));
    }
    for l in 0..2 {
        push!(op_abs_c2.mul(f1_v[l].sub(r5_reg[l])));
    }

    // 4f-5. `BF_BASE8_TO_1` (`31` constraints)
    let (bf8_c0, bf8_c1_1) = bf8_stage_consts();
    let tw0_imm = [col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2]];
    for l in 0..3 {
        push!(op_bf8.mul(tw0_imm[l].sub(r3_reg[l].mul(imm))));
    }
    let b8_v = [
        col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2], col[COL_F1_TS],
        col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2], col[COL_F2_TS],
    ];
    let mut b8_e = [[EF::ZERO; 3]; 4];
    for j in 0..4 {
        let s0_j = b8_v[2 * j].add(b8_v[2 * j + 1]);
        let d0_c = b8_v[2 * j].sub(b8_v[2 * j + 1]).scale(bf8_c0[j]);
        for l in 0..3 {
            let ejl = col[COL_SCR + 3 + 3 * j + l];
            b8_e[j][l] = ejl;
            let rhs = tw0_imm[l].mul(d0_c).add(if l == 0 { s0_j } else { EF::ZERO });
            push!(op_bf8.mul(ejl.sub(rhs)));
        }
    }
    let b8_imm2 = col[COL_SCR + 24];
    push!(op_bf8.mul(b8_imm2.sub(imm.square())));
    let tw1_rot = [col[COL_SCR + 15], col[COL_SCR + 16], col[COL_SCR + 17]];
    for l in 0..3 {
        push!(op_bf8.mul(tw1_rot[l].sub(r4_reg[l].mul(b8_imm2))));
    }
    let b8_imm4 = b8_imm2.square();
    let tw2_rot = [col[COL_SCR + 25], col[COL_SCR + 26], col[COL_SCR + 27]];
    for l in 0..3 {
        push!(op_bf8.mul(tw2_rot[l].sub(r5_reg[l].mul(b8_imm4))));
    }
    let b8_c0_w = [col[COL_SCR + 18], col[COL_SCR + 19], col[COL_SCR + 20]];
    let b8_c1_w = [col[COL_SCR + 21], col[COL_SCR + 22], col[COL_SCR + 23]];
    let d_e01 = [b8_e[0][0].sub(b8_e[1][0]), b8_e[0][1].sub(b8_e[1][1]), b8_e[0][2].sub(b8_e[1][2])];
    let p_c0 = e3_mul_ef(d_e01, tw1_rot);
    for l in 0..3 {
        push!(op_bf8.mul(b8_c0_w[l].sub(b8_e[0][l].add(b8_e[1][l]).add(p_c0[l]))));
    }
    let d_e23 = [b8_e[2][0].sub(b8_e[3][0]), b8_e[2][1].sub(b8_e[3][1]), b8_e[2][2].sub(b8_e[3][2])];
    let tw1_c1 = [tw1_rot[0].scale(bf8_c1_1), tw1_rot[1].scale(bf8_c1_1), tw1_rot[2].scale(bf8_c1_1)];
    let p_c1 = e3_mul_ef(d_e23, tw1_c1);
    for l in 0..3 {
        push!(op_bf8.mul(b8_c1_w[l].sub(b8_e[2][l].add(b8_e[3][l]).add(p_c1[l]))));
    }
    let d_c01 = [b8_c0_w[0].sub(b8_c1_w[0]), b8_c0_w[1].sub(b8_c1_w[1]), b8_c0_w[2].sub(b8_c1_w[2])];
    let p_c2 = e3_mul_ef(d_c01, tw2_rot);
    for l in 0..3 {
        push!(op_bf8.mul(f3_v[l].sub(b8_c0_w[l].add(b8_c1_w[l]).add(p_c2[l]))));
    }

    // 4f-6. `SPONGE_CTL` reset (`16` constraints)
    for j in 0..T {
        let mut rhs = EF::ZERO;
        if j < 4 {
            rhs = spg_fs.scale(DOMAIN_FS_IN[j]);
        } else if j == 11 {
            rhs = spg_leaf.scale(DOMAIN_LEAF);
        } else if j == 12 {
            rhs = spg_leaf.mul(imm);
        }
        push!(op_spg_reset.mul(nxt[j]).sub(rhs));
    }

    // ==================== Group 5: State Transitions (`S[0..16]`, `R5..R7`, `PC`, `LC`, `PTR0`, `PTR1`) ====================
    let p_mul = e3_mul_ef(r1_reg, r2_reg);
    let eq_term = [
        one.sub(r1_reg[0]).sub(r2_reg[0]).add(p_mul[0].add(p_mul[0])),
        EF::ZERO.sub(r1_reg[1]).sub(r2_reg[1]).add(p_mul[1].add(p_mul[1])),
        EF::ZERO.sub(r1_reg[2]).sub(r2_reg[2]).add(p_mul[2].add(p_mul[2])),
    ];
    let p_eq = e3_mul_ef(r0_reg, eq_term);
    let diff12 = [
        r1_reg[0].sub(r2_reg[0]),
        r1_reg[1].sub(r2_reg[1]),
        r1_reg[2].sub(r2_reg[2]),
    ];
    let p_bf = e3_mul_ef(diff12, rw);

    let gate_s = is_exec_cpu
        .sub(op_perm)
        .sub(op_m3)
        .sub(op_m3_start)
        .sub(op_halt)
        .sub(op_spg_reset)
        .add(boot_emit);
    let op_bf_buf_r0 = op_pop2_any.mul(use_ptr1);
    let gate_r0 = gate_s.sub(op_adv).sub(op_buf_pop).sub(op_bf_buf_r0).sub(op_sc2);
    let gate_r1 = gate_s.sub(op_pop_eq);
    // `EQ_STEP` active when `c_bf * sub00 * rb0 * (1 - mem_ld - rb1)` (deg 5! since `mem_ld * rb1 == 0`)
    let op_eq_step = cbf_s00.mul(rb0).mul(one.sub(mem_ld).sub(rb1));

    let w_boot = [col[COL_INSTR_PACK], col[COL_F1_V0], col[COL_F2_V0], col[COL_F3_V0]];

    // Precompute `ABS11_PACK4` 11-lane sponge add deltas (`a0..a3` per chunk, deg <= 3 -> `* op_abs11` deg <= 8!)
    let abs_a0 = [
        col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2], col[COL_F1_TS],
        col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2], col[COL_F2_TS],
        col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2],
    ];
    let abs_a1 = [
        col[COL_F1_TS], col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2],
        col[COL_F2_TS], col[COL_F3_V0], col[COL_F3_V1], col[COL_F3_V2],
        col[COL_F3_TS], col[COL_SCR], col[COL_SCR + 1],
    ];
    let abs_a2 = [
        col[COL_F1_V2], col[COL_F1_TS], col[COL_F2_V0], col[COL_F2_V1],
        col[COL_F2_V2], col[COL_F2_TS], col[COL_F3_V0], col[COL_F3_V1],
        col[COL_F3_V2], col[COL_F3_TS], col[COL_SCR],
    ];
    let abs_delta: [EF; 11] = std::array::from_fn(|j| {
        let mut v = op_abs_c0
            .mul(abs_a0[j])
            .add(op_abs_c1.mul(abs_a1[j]))
            .add(op_abs_c2.mul(abs_a2[j]));
        if j == 0 {
            v = v.add(op_abs_c3.mul(col[COL_SCR]));
        }
        v
    });

    // R0 (3 constraints)
    for lane in 0..3 {
        let r1p2 = r1_reg[lane].add(r2_reg[lane]);
        let r1m2 = diff12[lane];
        let imm_l = if lane == 0 { imm } else { EF::ZERO };
        let d_alu = sub00
            .mul(p_mul[lane])
            .add(sub10.mul(r1p2.sub(r0_reg[lane])))
            .add(sub01.mul(r1m2.sub(r0_reg[lane])))
            .add(sub11.mul(p_mul[lane].sub(r0_reg[lane])));
        let upow_r0 = if lane == 0 { one } else { EF::ZERO };
        let d_bf = op_eq_step
            .mul(p_eq[lane].sub(r0_reg[lane]))
            .add(op_bf.mul(r1p2.add(p_bf[lane]).sub(r0_reg[lane])))
            .add(op_rot.mul(col[22 + lane].sub(r0_reg[lane])))
            .add(op_upow.mul(upow_r0.sub(r0_reg[lane])))
            .add(op_set_r0_imm.mul(imm_l.sub(r0_reg[lane])));
        let delta = c_alu
            .mul(d_alu)
            .add(d_bf)
            .add(op_dm_abs.mul(col[16 + lane]))
            .add(op_buf_push.mul(f1_v[lane]))
            .add(abs_delta[lane])
            .add(boot_emit0.mul(w_boot[lane]));
        push!(gate_r0.mul(nxt[lane].sub(r0_reg[lane])).sub(delta));
    }

    // R1 (3 constraints)
    let w_ld_r2 = exec_ld.mul(rb0);
    let w_ld_r1 = exec_ld.sub(w_ld_r2);
    let upow_r1 = [up_u, up_u2, up_u4];
    for lane in 0..3 {
        let b_term = match lane {
            0 => boot_emit0.mul(w_boot[3]),
            1 => boot_emit1.mul(w_boot[0]),
            _ => boot_emit1.mul(w_boot[1]),
        };
        push!(gate_r1
            .mul(nxt[3 + lane].sub(col[3 + lane]))
            .sub(w_ld_r1.mul(col[COL_F1_V0 + lane].sub(col[3 + lane])))
            .sub(op_upow.mul(upow_r1[lane].sub(col[3 + lane])))
            .sub(op_dm_abs.mul(col[19 + lane]))
            .sub(op_buf_push.mul(f2_v[lane]))
            .sub(abs_delta[3 + lane])
            .sub(b_term));
    }

    // R2 (3 constraints)
    for lane in 0..3 {
        let b_term = match lane {
            0 => boot_emit1.mul(w_boot[2]),
            1 => boot_emit1.mul(w_boot[3]),
            _ => EF::ZERO,
        };
        push!(gate_s
            .mul(nxt[6 + lane].sub(col[6 + lane]))
            .sub(w_ld_r2.mul(col[COL_F1_V0 + lane].sub(col[6 + lane])))
            .sub(op_dm_abs.mul(col[22 + lane]))
            .sub(op_buf_push.mul(f3_v[lane]))
            .sub(abs_delta[6 + lane])
            .sub(b_term));
    }

    // R3, R4 (6 constraints)
    for lane in 0..3 {
        let abs_t = if lane < 2 { abs_delta[9 + lane] } else { EF::ZERO };
        let up_t = if lane == 0 { up_y } else { EF::ZERO };
        push!(gate_s
            .mul(nxt[9 + lane].sub(col[9 + lane]))
            .sub(op_rot.mul(col[lane].sub(col[9 + lane])))
            .sub(op_upow.mul(up_t.sub(col[9 + lane])))
            .sub(abs_t));
    }
    for lane in 0..3 {
        let f_sum_l = f1_v[lane].add(f2_v[lane]).add(f3_v[lane]);
        let up_t = if lane == 0 { up_y2 } else { EF::ZERO };
        push!(gate_s
            .mul(nxt[12 + lane].sub(col[12 + lane]))
            .sub(op_rot.mul(col[9 + lane].sub(col[12 + lane])))
            .sub(op_upow.mul(up_t.sub(col[12 + lane])))
            .sub(op_pop_horner.mul(f_sum_l)));
    }

    // IDX (`col[15]`, 1 constraint)
    let set_rb1 = op_set_sc_reg.mul(rb1);
    let set_rb0 = op_set_sc_reg.mul(rb0);
    let w_sc11 = set_rb1.mul(rb0);
    let w_sc01 = set_rb1.sub(w_sc11);
    let w_sc10 = set_rb0.sub(w_sc11);
    let w_sc00 = op_set_sc_reg.sub(set_rb0).sub(w_sc01);
    push!(gate_s
        .mul(nxt[COL_IDX].sub(col[COL_IDX]))
        .sub(op_pub)
        .sub(w_sc00.mul(imm.sub(col[COL_IDX]))));

    // R5[0..3], R6[0..2] (`cols[16..21]`, 5 constraints)
    let gate_r56_lo = is_exec_win.sub(op_halt).sub(is_perm_b_dm);
    let save_s05 = op_m3_start.add(op_m3).add(op_perm_dm).add(spg_sqz);
    for j in 0..5 {
        let rot_src = if j < 3 { col[12 + j] } else { col[16 + (j - 3)] };
        let pop_src = if j < 3 { f1_v[j] } else { f2_v[j - 3] };
        let up_src = match j {
            0 => up_y4,
            3 => up_y8,
            _ => EF::ZERO,
        };
        let mut expr = gate_r56_lo
            .mul(nxt[16 + j].sub(col[16 + j]))
            .sub(op_rot.mul(rot_src.sub(col[16 + j])))
            .sub(op_upow.mul(up_src.sub(col[16 + j])))
            .sub(save_s05.mul(col[j].sub(col[16 + j])))
            .sub(op_pop_r567.mul(pop_src.sub(col[16 + j])));
        if j < 3 {
            let c1_src = if j < 2 { col[COL_SCR + j] } else { EF::ZERO };
            expr = expr
                .sub(op_abs_c0.mul(col[COL_SCR + j].sub(col[16 + j])))
                .sub(op_abs_c1.mul(c1_src.sub(col[16 + j])));
        }
        push!(expr);
    }

    // R6[2], R7[0..3] (`cols[21..25]`, 4 constraints)
    let gate_r67_hi = is_exec_win.sub(op_halt);
    push!(gate_r67_hi
        .mul(nxt[21].sub(col[21]))
        .sub(op_rot.mul(col[18].sub(col[21])))
        .sub(op_upow.mul(EF::ZERO.sub(col[21])))
        .sub(spg_sqz.mul(col[5].sub(col[21])))
        .sub(op_pop_r567.mul(f2_v[2].sub(col[21]))));
    let m3_w = col[23];
    let m3_w2 = m3_w.square();
    let m3_w3 = m3_w2.mul(m3_w);
    let m3_fac = t_is0.add(m3_t0.mul(m3_w)).add(m3_t1.mul(m3_w2));
    let m3_y_next = col[22].mul(m3_fac);
    push!(gate_r67_hi
        .mul(nxt[22].sub(col[22]))
        .sub(op_rot.mul(col[19].sub(col[22])))
        .sub(op_upow.mul(up_y16.sub(col[22])))
        .sub(spg_sqz.mul(col[6].sub(col[22])))
        .sub(op_pop_r567.mul(f3_v[0].sub(col[22])))
        .sub(op_m3.mul(m3_y_next.sub(col[22]))));
    push!(gate_r67_hi
        .mul(nxt[23].sub(col[23]))
        .sub(op_rot.mul(col[20].sub(col[23])))
        .sub(op_upow.mul(EF::ZERO.sub(col[23])))
        .sub(spg_sqz.mul(col[7].sub(col[23])))
        .sub(op_pop_r567.mul(f3_v[1].sub(col[23])))
        .sub(op_m3.mul(m3_w3.sub(col[23]))));
    push!(gate_r67_hi
        .mul(nxt[24].sub(col[24]))
        .sub(op_rot.mul(col[21].sub(col[24])))
        .sub(op_upow.mul(EF::ZERO.sub(col[24])))
        .sub(spg_sqz.mul(col[8].sub(col[24])))
        .sub(op_pop_r567.mul(f3_v[2].sub(col[24]))));

    // HALT, PC, LC, PTR0, PTR1 (`5` constraints)
    push!(op_halt.mul(col[COL_PC]));
    let gate_pc_inc = is_exec_cpu.sub(op_loop).sub(op_halt);
    let gate_ex_no_loop = is_exec_win.sub(op_loop);
    push!(gate_ex_no_loop
        .mul(nxt[COL_PC].sub(col[COL_PC]))
        .sub(gate_pc_inc));
    push!(gate_ex_no_loop
        .sub(op_halt)
        .mul(nxt[COL_LC].sub(col[COL_LC]))
        .sub(w_sc10.mul(imm.sub(col[COL_LC]))));
    let exec_inc = exec_mem.mul(inc_ptr);
    let buf_inc = op_buf_any.mul(inc_ptr);
    let bf2_inc = op_pop2_any.add(op_bf8).mul(inc_ptr);
    let abs_p0_inc = op_abs_c0.scale(F(2)).add(abs_m3.scale(F(3)));
    let trit_val = m3_t0.add(m3_t1.scale(F(2)));
    push!(gate_r67_hi
        .mul(nxt[COL_PTR0].sub(col[COL_PTR0]))
        .sub(exec_inc.mul(om_up1))
        .sub(buf_inc.mul(om_up1).scale(F(3)))
        .sub(bf2_inc.scale(F(2)))
        .sub(abs_p0_inc)
        .sub(w_sc01.mul(imm.sub(col[COL_PTR0])))
        .sub(op_m3.mul(trit_val.mul(col[COL_PTR1]))));
    push!(gate_r67_hi
        .mul(nxt[COL_PTR1].sub(col[COL_PTR1]))
        .sub(exec_inc.mul(use_ptr1))
        .sub(buf_inc.mul(use_ptr1).scale(F(3)))
        .sub(bf_buf_m3.add(op_bf8).mul(inc_ptr))
        .sub(w_sc11.mul(imm.sub(col[COL_PTR1])))
        .sub(op_m3.mul(col[COL_PTR1].scale(F(2)))));

    debug_assert_eq!(ci, WCPU_N_CONSTRAINTS);

    let mut acc = EF::ZERO;
    for i in 0..WCPU_N_CONSTRAINTS {
        acc = acc.mul(alpha_air).add(cs[i]);
    }
    (acc, cs)
}

#[inline]
pub fn eval_wcpu128_air(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    alpha_air: EF,
) -> EF {
    eval_wcpu128_air_detailed(r_zc, col, nxt, rom_hash, alpha_air).0
}

/// Evaluate 4-fraction GKR-LogUp leaf `(P_leaf, Q_leaf)` at `(r_zc, col, beta, gamma)`.
///
/// Exact individual degree in every `r_zc[v]`: `<= 4` (`+ eq_leaf <= 5 << DEG_ZC = 9`).
pub fn eval_wcpu128_leaf(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    beta: EF,
    gamma: EF,
) -> (EF, EF) {
    let ind = eval_wcpu_row_indicators(r_zc);
    let g1 = gamma;
    let g2 = g1.square();
    let g3 = g2.mul(g1);
    let g4 = g2.square();
    let g5 = g4.mul(g1);

    let tag0 = EF::ONE
        .add(ind.is_u10.scale(F(3)))
        .add(ind.is_ram);
    let tag12 = col[COL_TAG_F12];
    let tag3 = EF::from_base(F(4))
        .sub(ind.is_ram.scale(F(2)))
        .sub(ind.is_boot.scale(F(3)));

    let d0 = beta.sub(
        tag0.add(g1.mul(col[COL_PC]))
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
        tag3.add(g1.mul(col[COL_F3_A]))
            .add(g2.mul(col[COL_F3_V0]))
            .add(g3.mul(col[COL_F3_V1]))
            .add(g4.mul(col[COL_F3_V2]))
            .add(g5.mul(col[COL_F3_TS])),
    );

    let d01 = d0.mul(d1);
    let d23 = d2.mul(d3);
    let p01 = col[COL_M0].mul(d1).add(col[COL_M1].mul(d0));
    let p23 = col[COL_M2].mul(d3).add(col[COL_M3].mul(d2));
    let p_leaf = d23.mul(p01).add(d01.mul(p23));
    let q_leaf = d01.mul(d23);
    (p_leaf, q_leaf)
}

/// Evaluate combined `WCPU-128` Zerocheck integrand at `(r_zc, col, nxt)`:
/// `eq_tau * air(r_zc, col, nxt) + alpha_lu * eq_leaf * (P_leaf + lam_lu * Q_leaf)`.
#[inline]
pub fn eval_wcpu128_combined(
    r_zc: &[EF],
    col: &[EF; N_COLS],
    nxt: &[EF; N_NEXT],
    rom_hash: &Digest5,
    eq_tau: EF,
    eq_leaf: EF,
    alpha_air: EF,
    alpha_lu: EF,
    beta: EF,
    gamma: EF,
    lam_lu: EF,
) -> EF {
    let air = eval_wcpu128_air(r_zc, col, nxt, rom_hash, alpha_air);
    let (pl, ql) = eval_wcpu128_leaf(r_zc, col, beta, gamma);
    eq_tau
        .mul(air)
        .add(alpha_lu.mul(eq_leaf.mul(pl.add(lam_lu.mul(ql)))))
}

/// Public-statement fraction `sum_{i=0..15} 1 / (beta - (TAG_PUB + g1*i + g2*pub_words[i]))`.
pub fn eval_wcpu128_pub_pq(pub_words: &[F; 16], beta: EF, gamma: EF) -> (EF, EF) {
    let g2 = gamma.square();
    let mut p_acc = EF::ZERO;
    let mut q_acc = EF::ONE;
    for i in 0..16 {
        let tup = EF::from_base(TAG_PUB)
            .add(gamma.scale(F(i as u64)))
            .add(g2.scale(pub_words[i]));
        let d = beta.sub(tup);
        p_acc = p_acc.mul(d).add(q_acc);
        q_acc = q_acc.mul(d);
    }
    (p_acc, q_acc)
}

/// Build concrete `(P_leaf, Q_leaf)` arrays for all `2^LOG_ROWS` rows of a `Wcpu128Trace`.
pub fn build_wcpu128_gkr_leaves(
    trace: &Wcpu128Trace,
    beta: EF,
    gamma: EF,
) -> (Vec<EF>, Vec<EF>) {
    let n_rows = trace.profile.n_rows();
    let g1 = gamma;
    let g2 = g1.square();
    let g3 = g2.mul(g1);
    let g4 = g2.square();
    let g5 = g4.mul(g1);

    let mut p_out = vec![EF::ZERO; n_rows];
    let mut q_out = vec![EF::ZERO; n_rows];

    let boot_start = trace.profile.boot_start_row();
    let exec_start = trace.profile.exec_start_row();
    for r in 0..n_rows {
        let row = &trace.rows[r];
        let tag0 = if r < 256 {
            F(4)
        } else if r < boot_start {
            F(2)
        } else {
            F(1)
        };
        let tag3 = if r >= 256 && r < boot_start {
            F(2)
        } else if r >= boot_start && r < exec_start {
            F(1)
        } else {
            F(4)
        };

        let d0 = beta.sub(
            EF::from_base(tag0)
                .add(g1.scale(row[COL_PC]))
                .add(g2.scale(row[COL_INSTR_PACK])),
        );
        let d1 = beta.sub(
            EF::from_base(row[COL_TAG_F12])
                .add(g1.scale(row[COL_F1_A]))
                .add(g2.scale(row[COL_F1_V0]))
                .add(g3.scale(row[COL_F1_V1]))
                .add(g4.scale(row[COL_F1_V2]))
                .add(g5.scale(row[COL_F1_TS])),
        );
        let d2 = beta.sub(
            EF::from_base(row[COL_TAG_F12])
                .add(g1.scale(row[COL_F2_A]))
                .add(g2.scale(row[COL_F2_V0]))
                .add(g3.scale(row[COL_F2_V1]))
                .add(g4.scale(row[COL_F2_V2]))
                .add(g5.scale(row[COL_F2_TS])),
        );
        let d3 = beta.sub(
            EF::from_base(tag3)
                .add(g1.scale(row[COL_F3_A]))
                .add(g2.scale(row[COL_F3_V0]))
                .add(g3.scale(row[COL_F3_V1]))
                .add(g4.scale(row[COL_F3_V2]))
                .add(g5.scale(row[COL_F3_TS])),
        );

        let d01 = d0.mul(d1);
        let d23 = d2.mul(d3);
        let p01 = d1.scale(row[COL_M0]).add(d0.scale(row[COL_M1]));
        let p23 = d3.scale(row[COL_M2]).add(d2.scale(row[COL_M3]));
        p_out[r] = d23.mul(p01).add(d01.mul(p23));
        q_out[r] = d01.mul(d23);
    }
    (p_out, q_out)
}

/// Direct row-by-row AIR + 4-frac GKR-LogUp verification of a `Wcpu128Trace` (exact hypercube check).
pub fn verify_wcpu128_trace_direct(trace: &Wcpu128Trace) -> Result<(), String> {
    let l = trace.profile.log_rows;
    let n_rows = trace.profile.n_rows();
    if trace.rows.len() != n_rows {
        return Err("wrong row count".into());
    }
    let alpha = EF([F(0x1234_5678_9abc_def1), F(0x0fed_cba9_8765_4321), F(0x7777_1111_2222_3333)]);
    let beta = EF([F(0x3141_5926_5358_9793), F(0x2718_2818_2845_9045), F(0x1618_0339_8874_9895)]);
    let gamma = EF([F(0x5555_aaaa_1111_9999), F(0x2222_8888_4444_cccc), F(0x9999_3333_7777_eeee)]);

    for r in 0..n_rows {
        let r_bits: Vec<EF> = (0..l).map(|b| if ((r >> b) & 1) != 0 { EF::ONE } else { EF::ZERO }).collect();
        let col: [EF; N_COLS] = std::array::from_fn(|c| EF::from_base(trace.rows[r][c]));
        let rn = (r + 1) & (n_rows - 1);
        let nxt: [EF; N_NEXT] = std::array::from_fn(|c| EF::from_base(trace.rows[rn][c]));
        let (v, cs) = eval_wcpu128_air_detailed(&r_bits, &col, &nxt, &trace.rom_hash, alpha);
        if v != EF::ZERO {
            let bad: Vec<usize> = cs.iter().enumerate().filter(|(_, &x)| x != EF::ZERO).map(|(i, _)| i).collect();
            return Err(format!("WCPU-128 AIR failed at row {} (failing constraints {:?})", r, bad));
        }
    }

    let (p_leaves, q_leaves) = build_wcpu128_gkr_leaves(trace, beta, gamma);
    let mut sum = EF::ZERO;
    for r in 0..n_rows {
        sum = sum.add(p_leaves[r].mul(q_leaves[r].inv()));
    }
    let (p_pub, q_pub) = eval_wcpu128_pub_pq(&trace.pub_words, beta, gamma);
    let pub_sum = p_pub.mul(q_pub.inv());
    if sum.add(pub_sum) != EF::ZERO {
        return Err(format!(
            "WCPU-128 LogUp grand sum != 0: leaves={:?}, pub={:?}",
            sum, pub_sum
        ));
    }

    Ok(())
}
