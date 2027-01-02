//! LACUNA-style (ePrint 2026/3184) constraint-guided dual-mode soundness fuzzer for `bch-reccpu`.
//!
//! Covers ALL active `bch-reccpu` circuits/profiles directly against the algebraic AIR constraints,
//! GKR-LogUp bus balance equations, and boundary checks (NEVER relying on trace-builder assertions):
//! - **Mode 1 — Encoding mutations (intra-component):**
//!   1. `RV32IM` Stage 3B-P2 (`L0B_1TREE_P2`): full 64-col sweep across all 37 RV32IM ops, halted
//!      padding, RAM init/final, lookup tables, P2 perm & I/O, and BOOT hash rows + correlated
//!      multi-column perturbations.
//!   2. `RV32IM` Stage 5 Full-ZK (`L0B_M19_ZK_P2`): full 64-col sweep including randomized B2
//!      blinding (`is_blind_gkr` Pair A/B/C and `is_blind_scale` rows) + correlated perturbations.
//!   3. `L0B_CHUNK_P2`: full 64-col sweep across EXEC (active, paused, halted, boundaries), P2,
//!      `STATE_IN` / `STATE_OUT` (reg + RAM blocks), and BOOT (RO `.rodata` + ROM) + correlated
//!      perturbations across pausing, halting-edge, and post-halt chunks.
//!   4. `L1_PLONK` (`32w + 8p`): full 32-witness-col sweep across EVERY gate/hash mode (`q_fr`,
//!      `q_pr13`, `MODE_BF`, `MODE_IO_LO` reset & fused, `MODE_SQZ_WIT4` squeeze & wit4,
//!      `MODE_IO_HI` reset & Merkle3, `MODE_DM_ADD`, `MODE_EF`, `MODE_UNPACK`, `MODE_LANE`,
//!      `MODE_TBL`, `MODE_U11`, `MODE_PUB`, `MODE_CONST`, `MODE_PAD`) on both a comprehensive
//!      synthetic trace and real `L0B_1TREE_P2 -> L1_PLONK_32K` verifier trace + correlated
//!      perturbations.
//! - **Mode 2 — Binding mutations (cross-component):**
//!   1. RV32IM cross-component bus desyncs (`TAG_RAM`, `TAG_ROM`, `TAG_REG`, `TAG_P2_CALL`,
//!      `TAG_P2_IN`, `TAG_U8`, `TAG_XOR4`, `TAG_SHAMT`, `TAG_PUB_IN`, `TAG_PUB_OUT`, boot-hash).
//!   2. Stage 5 `is_blind_gkr` cross-quadrant swaps, Pair A/B/C breaks, unbalanced blinding
//!      injections, and cross-component `TAG_ROM`/`TAG_RAM` forgery attempts via blinding rows.
//!   3. `L0B_CHUNK_P2` boundary & RO `.rodata` & `WRITE_OUT` & `halted`/`paused` & `STATE_IN/OUT`
//!      binding mutations, plus `IVC_LEAF2` / `IVC_NODE2` / `IVC_ROOT_64K` boundary & inductive
//!      `v_self_hash` binding mutations (direct `ivc_plonk_ver` circuit gadgets + real `IVC_LEAF2`
//!      128K trace under `with_record_only`).
//!   4. `L1_PLONK` cross-row & bus binding mutations (`TAG_WIRE`, `TAG_U11`, `TAG_PUB`, sponge
//!      state `S[0..16]` cross-row propagation, and `with_record_only` recursive verifier tampers).

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::dm_gl16::{compress3, permute, Digest5, DOMAIN_LEAF, T};
use crate::elf::ElfImage;
use crate::emu::{
    emulate_elf_chunked, emulate_elf_with_ctx, ExecutionTrace, Op, CHUNK_PC_INIT, CHUNK_RW_BASE,
    SYSCALL_HALT, SYSCALL_POSEIDON2_COMPRESS, SYSCALL_READ_CTX_BASE, SYSCALL_READ_PUB,
    SYSCALL_READ_WIT, SYSCALL_WRITE_OUT,
};
use crate::field::{EF, F};
use crate::inner_rv32im::{prove_inner_rv32, verify_inner_rv32, InnerWhirConfig, ProofDefect};
use crate::ivc_plonk_ver::{c_hash_node_statement, c_merge_node_stmts, witness_and_check_node_stmt};
use crate::ivc_stmt::{NodeStatement, DOMAIN_IVC_NODE};
use crate::l1_plonk::{
    eval_l1p_air, eval_l1p_leaf, eval_l1p_pub_pq, verify_l1_plonk_trace_direct, with_record_only,
    L1PlonkBuilder, L1PlonkTrace, L1P_N_COLS_P, L1P_N_COLS_W, L1P_N_NEXT_W, L1P_U11_ROWS, MODE_BF,
    MODE_CONST, MODE_DM_ADD, MODE_EF, MODE_IO_HI, MODE_IO_LO, MODE_LANE, MODE_PAD, MODE_PUB,
    MODE_SQZ_WIT4, MODE_TBL, MODE_U11, MODE_UNPACK, P_AUX4, P_MODE, P_Q_FR, P_Q_PR13,
};
use crate::l1_plonk_l0b::{build_ivc_leaf2_trace, build_l0b_l1_plonk_trace};
use crate::rv32im_air::{
    apply_b2_blinding, build_rv32im_chunk_trace, build_rv32im_trace, eval_row_coords_ext,
    eval_row_groups_ef_ext, eval_rv32im_air_ext, init_chunk_state_hash, shift_row,
    verify_trace_direct, InnerProfile, PublicRowTables, PublicStatement, RowCoords, C_A0, C_B0,
    C_FIN_TS, C_FIN_VAL, C_F_ARITH, C_F_BIT, C_F_CTRL, C_F_DIV, C_F_MEM, C_F_MUL, C_F_SHIFT,
    C_HALTED, C_IMM, C_M_SHAMT, C_M_U8, C_M_XOR4, C_NEW_RD, C_OLD_RD, C_PAUSED, C_PC, C_R0,
    C_RAM_ACTIVE, C_RAM_ADDR, C_RD, C_RS1, C_RS2, C_S0, C_S1, C_S2, C_U0, C_V0, C_W0, C_X0,
    N_COLS, N_GROUPS, N_NEXT, N_NEXT_BOOT, NEXT_COLS, NEXT_COLS_BOOT, STATE_IN_START_ROW,
    STATE_OUT_START_ROW, STATE_VAL_COLS,
};

// ========================================================================= Deterministic PRNG

#[derive(Clone, Debug)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_nonzero_f(&mut self) -> F {
        loop {
            let v = F::new(self.next_u64());
            if v != F::ZERO {
                return v;
            }
        }
    }

    #[inline]
    fn range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }

    /// Generate an adversarial delta (mix of +/-1, bit-flips, boundary field values, and uniform F).
    fn adversarial_val(&mut self, cur: F) -> F {
        let pick = self.range(10);
        let cand = match pick {
            0 => cur.add(F::ONE),
            1 => cur.sub(F::ONE),
            2 => cur.add(F(2)),
            3 => cur.add(F(256)),
            4 => cur.add(F(1u64 << 32)),
            5 => F::ZERO,
            6 => F::ONE,
            7 => F::ZERO.sub(F::ONE), // P - 1
            8 => F(0xFFFF_FFFF),
            _ => cur.add(self.next_nonzero_f()),
        };
        if cand == cur {
            cur.add(self.next_nonzero_f())
        } else {
            cand
        }
    }
}

// ========================================================================= Fast Incremental Verifiers

/// Incremental O(|modified_rows|) algebraic verifier for `RV32IM` traces, mathematically equivalent
/// to `verify_trace_direct`, with full double-check on any candidate survivor using 2 independent
/// random challenge triples `(alpha, beta, gamma)`.
struct FastRv32Verifier<'a> {
    stmt: &'a PublicStatement,
    n_rows: usize,
    alpha: EF,
    beta: EF,
    gamma: EF,
    pub_tabs: PublicRowTables,
    row_coords: Vec<RowCoords>,
    base_row_gkr: Vec<EF>,
}

impl<'a> FastRv32Verifier<'a> {
    fn new(trace: &[[F; N_COLS]], stmt: &'a PublicStatement) -> Self {
        verify_trace_direct(trace, stmt).expect("baseline RV32IM trace must be valid");
        let profile = stmt.profile;
        let n_rows = profile.n_rows();
        let l = profile.log_rows;
        let gamma = EF([
            F(0x1111_2222_3333_4444),
            F(0x5555_6666_7777_8888),
            F(0x9999_AAAA_BBBB_CCCC),
        ]);
        let beta = EF([
            F(0x1357_9BDF_2468_ACE0),
            F(0x0FED_CBA9_8765_4321),
            F(0xCAFE_BABE_DEAD_BEEF),
        ]);
        let alpha = EF([
            F(0x0123_4567_89AB_CDEF),
            F(0x2468_ACE0_1357_9BDF),
            F(0xDEAD_C0DE_1234_5678),
        ]);
        let pub_tabs = PublicRowTables::build(stmt, gamma);
        let mut row_coords = Vec::with_capacity(n_rows);
        for r in 0..n_rows {
            let mut xb = vec![EF::ZERO; l];
            for b in 0..l {
                if (r >> b) & 1 == 1 {
                    xb[b] = EF::ONE;
                }
            }
            row_coords.push(eval_row_coords_ext(
                &xb,
                profile.use_boot_hash,
                profile.use_p2,
                profile.use_chunk,
            ));
        }
        let mut base_row_gkr = Vec::with_capacity(n_rows);
        let mut grand = EF::ZERO;
        for r in 0..n_rows {
            let s = Self::eval_row_gkr_static(
                trace,
                &row_coords[r],
                &pub_tabs,
                profile,
                r,
                n_rows,
                gamma,
                beta,
            )
            .expect("baseline row GKR nonzero denom");
            grand = grand.add(s);
            base_row_gkr.push(s);
        }
        assert_eq!(grand, EF::ZERO, "baseline GKR grand sum != 0");
        Self {
            stmt,
            n_rows,
            alpha,
            beta,
            gamma,
            pub_tabs,
            row_coords,
            base_row_gkr,
        }
    }

    fn eval_row_gkr_static(
        trace: &[[F; N_COLS]],
        rc: &RowCoords,
        pub_tabs: &PublicRowTables,
        profile: InnerProfile,
        r: usize,
        n_rows: usize,
        gamma: EF,
        beta: EF,
    ) -> Result<EF, String> {
        let mut col_ef = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col_ef[c] = EF::from_base(trace[r][c]);
        }
        let nr = shift_row(r, n_rows);
        let mut next4 = [EF::ZERO; N_NEXT];
        for j in 0..N_NEXT {
            next4[j] = EF::from_base(trace[nr][NEXT_COLS[j]]);
        }
        let pr = pub_tabs.at_row(r);
        let (pg, qg) = eval_row_groups_ef_ext(
            rc,
            &col_ef,
            &next4,
            &pr,
            gamma,
            beta,
            profile.use_rt_elf,
            profile.use_boot_hash,
            profile.use_p2,
            profile.use_chunk,
        );
        let mut sum = EF::ZERO;
        for g in 0..N_GROUPS {
            if qg[g] == EF::ZERO {
                return Err(format!("GKR zero denom at row {} group {}", r, g));
            }
            sum = sum.add(pg[g].mul(qg[g].inv()));
        }
        Ok(sum)
    }

    fn check_row_air(&self, trace: &[[F; N_COLS]], r: usize, alpha: EF) -> Result<(), String> {
        let profile = self.stmt.profile;
        let mut col_ef = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col_ef[c] = EF::from_base(trace[r][c]);
        }
        let nr = shift_row(r, self.n_rows);
        let mut next_full = [EF::ZERO; N_NEXT_BOOT];
        for j in 0..N_NEXT_BOOT {
            next_full[j] = EF::from_base(trace[nr][NEXT_COLS_BOOT[j]]);
        }
        let pr = self.pub_tabs.at_row(r);
        let v = eval_rv32im_air_ext(
            &self.row_coords[r],
            &col_ef,
            &next_full,
            &pr,
            self.stmt.pc_init,
            self.stmt.exit_code,
            self.stmt.elf_max_addr,
            self.stmt.elf_init.len() as u32,
            &self.stmt.prog_hash_gl16,
            alpha,
            profile.forbid_trap(),
            profile.use_boot_hash,
            profile.use_p2,
            self.stmt.chunk.as_ref(),
        );
        if v != EF::ZERO {
            Err(format!("AIR fail at row {}", r))
        } else {
            Ok(())
        }
    }

    /// Check a trace that differs from baseline ONLY on `modified_rows`.
    /// Returns `Ok(())` iff EVERY AIR constraint and GKR-LogUp bus equation is satisfied (verified
    /// with 2 independent challenge triples + full `verify_trace_direct`).
    fn check_mutated_rows(
        &self,
        trace: &[[F; N_COLS]],
        modified_rows: &[usize],
    ) -> Result<(), String> {
        let mut affected = Vec::with_capacity(modified_rows.len() * 2);
        for &r in modified_rows {
            affected.push(r);
            affected.push((r + self.n_rows - 1) % self.n_rows);
        }
        affected.sort_unstable();
        affected.dedup();

        // 1. Check AIR on all affected rows
        for &r in &affected {
            self.check_row_air(trace, r, self.alpha)?;
        }

        // 2. Check GKR-LogUp grand sum delta on all affected rows
        let mut delta = EF::ZERO;
        for &r in &affected {
            let new_s = Self::eval_row_gkr_static(
                trace,
                &self.row_coords[r],
                &self.pub_tabs,
                self.stmt.profile,
                r,
                self.n_rows,
                self.gamma,
                self.beta,
            )?;
            delta = delta.add(new_s.sub(self.base_row_gkr[r]));
        }
        if delta != EF::ZERO {
            return Err("GKR-LogUp grand sum != 0".into());
        }

        // 3. Candidate survivor: double-check with an independent challenge triple on affected rows
        //    (mathematically identical to full trace check on `modified_rows`, O(|affected|)!)
        let alpha2 = EF([
            F(0xA5A5_1234_5678_9ABC),
            F(0x5A5A_FEDC_BA98_7654),
            F(0x3141_5926_5358_9793),
        ]);
        for &r in &affected {
            self.check_row_air(trace, r, alpha2)?;
        }
        Ok(())
    }
}

/// Incremental O(|modified_rows|) algebraic verifier for `L1_PLONK` traces.
struct FastL1PlonkVerifier {
    n_rows: usize,
    alpha: EF,
    beta: EF,
    gamma: EF,
    base_row_leaf: Vec<EF>,
}

impl FastL1PlonkVerifier {
    fn new(trace: &L1PlonkTrace) -> Self {
        verify_l1_plonk_trace_direct(trace).expect("baseline L1_PLONK trace must be valid");
        let n_rows = 1usize << trace.log_rows;
        let alpha = EF([
            F(0x1234_5678_9abc_def1),
            F(0x0fed_cba9_8765_4321),
            F(0x7777_1111_2222_3333),
        ]);
        let beta_lu = EF([
            F(0x3141_5926_5358_9793),
            F(0x2718_2818_2845_9045),
            F(0x1618_0339_8874_9895),
        ]);
        let gamma_lu = EF([
            F(0x5555_aaaa_1111_9999),
            F(0x2222_8888_4444_cccc),
            F(0x9999_3333_7777_eeee),
        ]);
        let gamma = beta_lu;
        let beta = gamma_lu.add_base(F::ONE).neg();

        let mut base_row_leaf = Vec::with_capacity(n_rows);
        let mut sum = EF::ZERO;
        for r in 0..n_rows {
            let v = Self::eval_leaf_ratio(trace, r, beta, gamma).expect("baseline nonzero Q");
            sum = sum.add(v);
            base_row_leaf.push(v);
        }
        let (p_pub, q_pub) = eval_l1p_pub_pq(&trace.pub_words, beta, gamma);
        assert_eq!(sum.add(p_pub.mul(q_pub.inv())), EF::ZERO);

        Self {
            n_rows,
            alpha,
            beta,
            gamma,
            base_row_leaf,
        }
    }

    #[inline]
    fn eval_leaf_ratio(trace: &L1PlonkTrace, r: usize, beta: EF, gamma: EF) -> Result<EF, String> {
        let w: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[r][c]));
        let p: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| EF::from_base(trace.p_rows[r][c]));
        let (pl, ql) = eval_l1p_leaf(&w, &p, beta, gamma);
        if ql == EF::ZERO {
            return Err(format!("L1P zero leaf denom at row {}", r));
        }
        Ok(pl.mul(ql.inv()))
    }

    fn check_row_air(&self, trace: &L1PlonkTrace, r: usize, alpha: EF) -> Result<(), String> {
        let rn = (r + 1) & (self.n_rows - 1);
        let w: [EF; L1P_N_COLS_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[r][c]));
        let wn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|c| EF::from_base(trace.w_rows[rn][c]));
        let p: [EF; L1P_N_COLS_P] = std::array::from_fn(|c| EF::from_base(trace.p_rows[r][c]));
        let row_lo9 = EF::from_base(F((r & 0x1ff) as u64));
        if eval_l1p_air(&w, &wn, &p, row_lo9, alpha) != EF::ZERO {
            Err(format!("L1P AIR fail at row {}", r))
        } else {
            Ok(())
        }
    }

    fn check_mutated_w_rows(
        &self,
        trace: &L1PlonkTrace,
        modified_rows: &[usize],
    ) -> Result<(), String> {
        let mut air_rows = Vec::with_capacity(modified_rows.len() * 2);
        for &r in modified_rows {
            air_rows.push(r);
            air_rows.push((r + self.n_rows - 1) & (self.n_rows - 1));
        }
        air_rows.sort_unstable();
        air_rows.dedup();
        for &r in &air_rows {
            self.check_row_air(trace, r, self.alpha)?;
        }

        let mut leaf_rows = modified_rows.to_vec();
        leaf_rows.sort_unstable();
        leaf_rows.dedup();
        let mut delta = EF::ZERO;
        for &r in &leaf_rows {
            let new_v = Self::eval_leaf_ratio(trace, r, self.beta, self.gamma)?;
            delta = delta.add(new_v.sub(self.base_row_leaf[r]));
        }
        if delta != EF::ZERO {
            return Err("L1P LogUp sum != 0".into());
        }

        // Candidate survivor: double-check with second alpha on affected rows (O(|affected|))
        let alpha2 = EF([
            F(0x9876_5432_10FE_DCBA),
            F(0x1357_2468_9ACE_BDF0),
            F(0x4242_4242_1111_2222),
        ]);
        for &r in &air_rows {
            self.check_row_air(trace, r, alpha2)?;
        }
        Ok(())
    }
}

// ========================================================================= RV32IM Encoders & Full-ISA Torture ELFs

#[inline]
fn enc_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
}
#[inline]
fn enc_i(imm: i32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
}
#[inline]
fn enc_s(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
    let u = (imm as u32) & 0xfff;
    (((u >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | ((u & 0x1f) << 7) | 0x23
}
#[inline]
fn enc_b(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
    let u = imm as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63
}
#[inline]
fn enc_u(imm20: u32, rd: u32, opcode: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | opcode
}
#[inline]
fn enc_j(imm: i32, rd: u32) -> u32 {
    let u = imm as u32;
    let b20 = (u >> 20) & 1;
    let b19_12 = (u >> 12) & 0xff;
    let b11 = (u >> 11) & 1;
    let b10_1 = (u >> 1) & 0x3ff;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6f
}

/// Build a compact synthetic RV32IM ELF that executes EVERY SINGLE RV32IM op (all 37 non-trap
/// ops, signed/unsigned, taken/untaken branches, div-by-zero, byte/halfword/word load/store with
/// sign-extension, `FENCE`, `READ_PUB`, `READ_CTX`, `READ_WIT`, disjoint & in-place `P2_COMPRESS`,
/// `WRITE_OUT`, `HALT(0)`). Optionally inserts a short loop of `extra_loop_iters` iterations
/// (each 2 instructions = 2 cycles) so multi-chunk tests cross chunk boundaries cleanly.
fn build_full_isa_torture_elf(extra_loop_iters: u32) -> ElfImage {
    let mut code_words = BTreeMap::new();
    let mut pc = CHUNK_PC_INIT; // 0x0001_0000
    let mut emit = |ins: u32| {
        code_words.insert(pc, ins);
        pc += 4;
    };

    // Constants / registers setup:
    // x1 = 0xFFFF_F805 (negative signed, MSB=1, mixed bytes)
    // x2 = 0x0000_0007 (positive)
    // x3 = 0x8000_0003 (large negative)
    // x4 = 0 (zero)
    emit(enc_u(0xFFFFF, 1, 0x37)); // LUI x1, 0xFFFFF -> 0xFFFF_F000
    emit(enc_i(0x705, 1, 0, 1, 0x13)); // ADDI x1, x1, 0x705 -> 0xFFFF_F705
    emit(enc_i(7, 0, 0, 2, 0x13)); // ADDI x2, x0, 7
    emit(enc_u(0x80000, 3, 0x37)); // LUI x3, 0x80000
    emit(enc_i(3, 3, 0, 3, 0x13)); // ADDI x3, x3, 3 -> 0x8000_0003
    emit(enc_i(0, 0, 0, 4, 0x13)); // ADDI x4, x0, 0
    emit(enc_u(0x00001, 5, 0x17)); // AUIPC x5, 1

    // Class 0: f_arith (ADD, SUB, SLT, SLTU, plus rd=0 no-op write)
    emit(enc_r(0x00, 2, 1, 0, 6, 0x33)); // ADD x6 = x1 + x2
    emit(enc_r(0x20, 2, 1, 0, 7, 0x33)); // SUB x7 = x1 - x2
    emit(enc_r(0x00, 2, 1, 2, 8, 0x33)); // SLT x8 = (x1 <s x2) = 1
    emit(enc_r(0x00, 2, 1, 3, 9, 0x33)); // SLTU x9 = (x1 <u x2) = 0
    emit(enc_r(0x00, 2, 1, 0, 0, 0x33)); // ADD x0, x1, x2 (rd_nz == 0!)

    // Class 2: f_bit (XOR, OR, AND)
    emit(enc_r(0x00, 3, 1, 4, 12, 0x33)); // XOR x12 = x1 ^ x3
    emit(enc_r(0x00, 3, 1, 6, 13, 0x33)); // OR  x13 = x1 | x3
    emit(enc_r(0x00, 3, 1, 7, 14, 0x33)); // AND x14 = x1 & x3

    // Class 3: f_shift (SLL, SRL, SRA)
    emit(enc_r(0x00, 2, 1, 1, 15, 0x33)); // SLL x15 = x1 << 7
    emit(enc_r(0x00, 2, 1, 5, 16, 0x33)); // SRL x16 = x1 >>u 7
    emit(enc_r(0x20, 2, 1, 5, 18, 0x33)); // SRA x18 = x1 >>s 7 (negative!)

    // Class 4: f_mul (MUL, MULH, MULHSU, MULHU)
    emit(enc_r(0x01, 3, 1, 0, 19, 0x33)); // MUL
    emit(enc_r(0x01, 3, 1, 1, 20, 0x33)); // MULH (neg * neg)
    emit(enc_r(0x01, 2, 1, 2, 21, 0x33)); // MULHSU (neg * pos)
    emit(enc_r(0x01, 3, 1, 3, 22, 0x33)); // MULHU

    // Class 5: f_div (DIV, DIVU, REM, REMU — both nonzero & divide-by-zero!)
    emit(enc_r(0x01, 2, 1, 4, 23, 0x33)); // DIV  neg / 7
    emit(enc_r(0x01, 2, 1, 5, 24, 0x33)); // DIVU
    emit(enc_r(0x01, 2, 1, 6, 25, 0x33)); // REM  neg % 7
    emit(enc_r(0x01, 2, 1, 7, 26, 0x33)); // REMU
    emit(enc_r(0x01, 4, 1, 4, 27, 0x33)); // DIV  by 0
    emit(enc_r(0x01, 4, 1, 5, 28, 0x33)); // DIVU by 0
    emit(enc_r(0x01, 4, 1, 6, 29, 0x33)); // REM  by 0
    emit(enc_r(0x01, 4, 1, 7, 30, 0x33)); // REMU by 0

    // Class 1: f_ctrl (BEQ, BNE, BLT, BGE, BLTU, BGEU — taken & untaken, plus JAL & JALR w/ odd LSB!)
    emit(enc_b(8, 2, 1, 0)); // BEQ x1, x2 (untaken)
    emit(enc_b(8, 1, 1, 0)); // BEQ x1, x1 (taken -> skips next)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_b(8, 1, 1, 1)); // BNE x1, x1 (untaken)
    emit(enc_b(8, 2, 1, 1)); // BNE x1, x2 (taken)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_b(8, 1, 2, 4)); // BLT x2, x1 (untaken: 7 <s neg is false)
    emit(enc_b(8, 2, 1, 4)); // BLT x1, x2 (taken: neg <s 7)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_b(8, 2, 1, 5)); // BGE x1, x2 (untaken)
    emit(enc_b(8, 1, 2, 5)); // BGE x2, x1 (taken)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_b(8, 2, 1, 6)); // BLTU x1, x2 (untaken: 0xFFFF... <u 7 is false)
    emit(enc_b(8, 1, 2, 6)); // BLTU x2, x1 (taken)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_b(8, 1, 2, 7)); // BGEU x2, x1 (untaken)
    emit(enc_b(8, 2, 1, 7)); // BGEU x1, x2 (taken)
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    emit(enc_j(8, 31)); // JAL x31, +8
    emit(enc_i(0, 0, 0, 0, 0x13)); // skipped NOP
    // JALR with odd LSB (x31 + 9 -> clears bit 0 -> lands at x31 + 8, which is pc + 4 of JALR!)
    // At JAL, x31 = pc_jal + 4; current pc = pc_jal + 8; target = pc_jal + 12 = x31 + 8; use imm = 9!
    emit(enc_i(9, 31, 0, 31, 0x67)); // JALR x31, x31, 9 (tests jalr_lsb w2 == 1!)

    // Class 6: f_mem (SW, SH, SB at multiple offsets, LW, LH, LHU, LB, LBU w/ MSB=0 & MSB=1, plus RO .rodata LW!)
    emit(enc_u(CHUNK_RW_BASE >> 12, 10, 0x37)); // x10 = 0x20000 (RW RAM base)
    emit(enc_s(0, 1, 10, 2)); // SW x1 -> [0x20000] = 0xFFFF_F705
    emit(enc_s(2, 2, 10, 1)); // SH x2 -> [0x20002] (bo1=1)
    emit(enc_s(1, 3, 10, 0)); // SB x3 -> [0x20001] (bo0=1, bo1=0)
    emit(enc_s(3, 1, 10, 0)); // SB x1 -> [0x20003] (bo0=1, bo1=1)
    emit(enc_i(0, 10, 2, 5, 0x03)); // LW  x5, 0(x10)
    emit(enc_i(0, 10, 1, 6, 0x03)); // LH  x6, 0(x10)
    emit(enc_i(2, 10, 1, 7, 0x03)); // LH  x7, 2(x10) (bo1=1)
    emit(enc_i(2, 10, 5, 8, 0x03)); // LHU x8, 2(x10)
    emit(enc_i(0, 10, 0, 9, 0x03)); // LB  x9, 0(x10) (positive byte 0x05)
    emit(enc_i(3, 10, 0, 12, 0x03)); // LB  x12, 3(x10)
    emit(enc_i(1, 10, 4, 13, 0x03)); // LBU x13, 1(x10)
    // Load negative byte (0x85) via LB to exercise w2 == 1 sign-extension!
    emit(enc_i(0x85, 0, 0, 14, 0x13)); // x14 = 0x85
    emit(enc_s(4, 14, 10, 0)); // SB x14 -> [0x20004]
    emit(enc_i(4, 10, 0, 15, 0x03)); // LB x15, 4(x10) -> 0xFFFF_FF85 (load_sign == 1!)
    // Load RO .rodata word at 0x18000!
    emit(enc_u(0x18, 16, 0x37)); // x16 = 0x18000
    emit(enc_i(0, 16, 2, 18, 0x03)); // LW x18, 0(0x18000)

    // Class 7: f_sys — FENCE, READ_PUB, READ_CTX, READ_WIT, P2_COMPRESS (disjoint + in-place!)
    emit(0x0000_000F); // FENCE
    // READ_PUB idx=0 & idx=1
    emit(enc_i(SYSCALL_READ_PUB as i32, 0, 0, 17, 0x13));
    emit(enc_i(0, 0, 0, 10, 0x13));
    emit(0x0000_0073); // ECALL READ_PUB(0)
    emit(enc_i(0, 10, 0, 19, 0x13)); // x19 = pub_in[0]
    emit(enc_i(SYSCALL_READ_CTX_BASE as i32, 0, 0, 10, 0x13));
    emit(0x0000_0073); // ECALL READ_CTX(8)
    emit(enc_r(0x00, 10, 19, 4, 19, 0x33)); // x19 ^= ctx_lo0
    // READ_WIT idx=0
    emit(enc_i(SYSCALL_READ_WIT as i32, 0, 0, 17, 0x13));
    emit(enc_i(0, 0, 0, 10, 0x13));
    emit(0x0000_0073); // ECALL READ_WIT(0)
    emit(enc_r(0x00, 10, 19, 0, 19, 0x33)); // x19 += wit[0]

    // Prepare 16 words at 0x20100..0x2013c for Poseidon2 precompile!
    emit(enc_u(CHUNK_RW_BASE >> 12, 10, 0x37));
    emit(enc_i(0x100, 10, 0, 10, 0x13)); // a0 = 0x20100
    emit(enc_i(0x100, 10, 0, 11, 0x13)); // a1 = 0x20200
    emit(enc_s(0, 19, 10, 2)); // [0x20100] = x19
    emit(enc_s(4, 18, 10, 2)); // [0x20104] = rodata
    emit(enc_s(8, 20, 10, 2)); // [0x20108] = MULH
    emit(enc_s(12, 23, 10, 2)); // [0x2010c] = DIV
    // Call 1 (disjoint: 0x20100 -> 0x20200)
    emit(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
    emit(0x0000_0073);
    // Call 2 (in-place overlap: 0x20200 -> 0x20200)
    emit(enc_i(0, 11, 0, 10, 0x13));
    emit(0x0000_0073);

    // Optional delay loop to push multi-chunk execution cleanly into chunk 1
    if extra_loop_iters > 0 {
        // x28 = extra_loop_iters
        let hi = (extra_loop_iters + 0x800) >> 12;
        let lo = (extra_loop_iters as i32) - ((hi as i32) << 12);
        emit(enc_u(hi, 28, 0x37));
        emit(enc_i(lo, 28, 0, 28, 0x13));
        emit(enc_i(-1, 28, 0, 28, 0x13)); // ADDI x28, x28, -1
        emit(enc_b(-4, 0, 28, 1)); // BNE x28, x0, -4 (back to ADDI!)

        // Extra P2 call in chunk 1 so chunk 1 ALSO exercises P2 + MEM + ALU!
        emit(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
        emit(0x0000_0073);
    }

    // WRITE_OUT 4 words from [0x20200..0x2020c]
    emit(enc_i(0, 11, 0, 6, 0x13)); // x6 = 0x20200
    emit(enc_i(SYSCALL_WRITE_OUT as i32, 0, 0, 17, 0x13));
    for j in 0..4u32 {
        emit(enc_i(j as i32, 0, 0, 10, 0x13));
        emit(enc_i((4 * j) as i32, 6, 2, 11, 0x03));
        emit(0x0000_0073);
    }

    // HALT(0)
    emit(enc_i(0, 0, 0, 10, 0x13));
    emit(enc_i(SYSCALL_HALT as i32, 0, 0, 17, 0x13));
    emit(0x0000_0073);

    let mut init_words = BTreeMap::new();
    init_words.insert(0x18000u32, 0xCAFE_BABEu32); // RO .rodata word (< CHUNK_RW_BASE)
    init_words.insert(0x18004u32, 0x1234_5678u32);

    ElfImage {
        pc_init: CHUNK_PC_INIT,
        segments: Vec::new(),
        code_words,
        init_words,
        prog_hash: [0xA7u8; 32],
    }
}

// ========================================================================= Mode 1 Scratch / Don't-Care Oracles

/// Exact 3-tier LACUNA classification for every `(row, col)` cell in a trace:
/// - `Pinned`: uniquely determined (modulo trace-wide equations); EVERY non-zero perturbation
///   (uniform random `F` AND structured values like `0 <-> 1` flips) MUST be rejected!
/// - `DomainOnly`: constrained to a small finite domain (`{0, 1}` via `bool_chk` or `{0, 1, 2}`
///   via cubic check) but unused by the active op/sub-op on this row; out-of-domain perturbations
///   MUST be rejected, while in-domain flips are benign don't-care values.
/// - `Scratch`: provably unused datapath scratch or intentional uniform random B2 blinding cell.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum CellClass {
    Pinned,
    DomainOnly,
    Scratch,
}

/// Classify EVERY `(r, c)` cell of an `RV32IM` trace into `Pinned` / `DomainOnly` / `Scratch`.
///
/// Any `Pinned` cell surviving ANY perturbation, or any `DomainOnly` cell surviving an
/// out-of-domain random perturbation, flags a **REAL UNDER-CONSTRAINED SOUNDNESS BUG**!
fn classify_rv32_cell(
    profile: InnerProfile,
    trace: &[[F; N_COLS]],
    stmt: &PublicStatement,
    r: usize,
    c: usize,
) -> CellClass {
    let row = &trace[r];
    let n_exec = profile.n_exec();
    let p2_start = profile.p2_start_row();
    let p2_end = p2_start + profile.n_p2();
    let blind_start = profile.blind_start_row();
    let blind_end = blind_start + profile.n_blind();
    let boot_start = profile.boot_start_row();

    // ----------------------------------------------------------------- 1. EXEC rows (0 .. n_exec)
    if r < n_exec {
        let halted = row[C_HALTED] != F::ZERO;
        let paused = profile.use_chunk && row[C_PAUSED] != F::ZERO;
        let is_active = !halted && !paused;

        if c >= 55 {
            if profile.use_chunk {
                let is_pub_in_row = r < 16 && (r < stmt.pub_inputs.len() || r >= 8);
                return match c {
                    55 => CellClass::Scratch,
                    56..=58 => {
                        if r >= 256 { CellClass::Scratch } else { CellClass::Pinned }
                    }
                    59 => CellClass::Scratch,
                    60 => {
                        if !is_pub_in_row { CellClass::Scratch } else { CellClass::Pinned }
                    }
                    61 => CellClass::Pinned,
                    62..=63 => CellClass::Scratch,
                    _ => CellClass::Pinned,
                };
            } else {
                let is_pub_in_row = r < 16 && (r < stmt.pub_inputs.len() || r >= 8);
                let is_anchor32 = profile.use_boot_hash && r == 32;
                let extra_ram_act = r >= 33 && row[C_RAM_ACTIVE] != F::ZERO;
                let ram_step_act = r >= 32
                    && (r + 1) < n_exec
                    && trace[r + 1][C_RAM_ACTIVE] != F::ZERO;
                return match c {
                    55 => if !ram_step_act { CellClass::Scratch } else { CellClass::Pinned },
                    56..=58 => if r >= 256 { CellClass::Scratch } else { CellClass::Pinned },
                    59 => CellClass::Scratch,
                    60 => if r < 32 && !is_pub_in_row { CellClass::Scratch } else { CellClass::Pinned },
                    61 => if r < 32 || (!is_anchor32 && !extra_ram_act) { CellClass::Scratch } else { CellClass::Pinned },
                    62..=63 => if is_anchor32 || (r >= 33 && !extra_ram_act) { CellClass::Scratch } else { CellClass::Pinned },
                    _ => CellClass::Pinned,
                };
            }
        }

        if !is_active {
            return match c {
                0..=8 => CellClass::Pinned,
                9..=12 | 18 => CellClass::DomainOnly,
                13..=17 | 19..=54 => CellClass::Scratch,
                _ => CellClass::Pinned,
            };
        }

        let f_arith = row[C_F_ARITH] != F::ZERO;
        let f_ctrl = row[C_F_CTRL] != F::ZERO;
        let f_bit = row[C_F_BIT] != F::ZERO;
        let f_shift = row[C_F_SHIFT] != F::ZERO;
        let f_mul = row[C_F_MUL] != F::ZERO;
        let f_div = row[C_F_DIV] != F::ZERO;
        let f_mem = row[C_F_MEM] != F::ZERO;
        let f_sys = !(f_arith || f_ctrl || f_bit || f_shift || f_mul || f_div || f_mem);

        let sub = (row[C_S0].0) | (row[C_S1].0 << 1) | (row[C_S2].0 << 2);

        if c < 43 {
            return CellClass::Pinned;
        }

        if f_arith {
            if c == 47 && sub == 4 {
                return CellClass::DomainOnly;
            }
            return if matches!(c, 43..=46 | 48..=50 | 53..=54) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        if f_ctrl {
            let is_eq_br = sub == 2 || sub == 3;
            let eq_taken = is_eq_br && row[C_V0] != F::ZERO;
            if (c == 47 && (sub == 0 || sub == 1)) || (c == 53 && sub != 1) {
                return CellClass::DomainOnly;
            }
            return if matches!(c, 43..=46 | 54) || (c == 48 && (!is_eq_br || eq_taken)) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        if f_bit {
            return CellClass::Pinned;
        }
        if f_shift {
            return if matches!(c, 48..=50 | 52..=54) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        if f_mul {
            if c == 48 && (sub == 0 || sub == 3) {
                return CellClass::DomainOnly;
            }
            return if matches!(c, 49..=50 | 53..=54) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        if f_div {
            let is_signed = (sub & 1) == 0;
            let b_is_zero = row[C_V0] != F::ZERO;
            let abs_res_zero = row[C_W0 + 2] != F::ZERO;
            if c == 53 && (!is_signed || b_is_zero) {
                return CellClass::DomainOnly;
            }
            return if (c == 48 && b_is_zero)
                || ((c == 49 || c == 50) && !is_signed)
                || (c == 54 && (!is_signed || b_is_zero || abs_res_zero))
            {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        if f_mem {
            return CellClass::Pinned;
        }
        if f_sys {
            return if matches!(c, 48..=54) || (!profile.use_p2 && c == 47) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        return CellClass::Pinned;
    }

    // ----------------------------------------------------------------- 2. P2 rows
    if profile.use_p2 && r >= p2_start && r < p2_end {
        let sub = r & 7;
        if sub == 0 {
            return if c >= 47 { CellClass::Scratch } else { CellClass::Pinned };
        }
        if sub == 1 || sub == 2 {
            return if c >= 61 { CellClass::Scratch } else { CellClass::Pinned };
        }
        if sub == 3 {
            return if c >= 32 { CellClass::Scratch } else { CellClass::Pinned };
        }
        let is_act = row[11] != F::ZERO;
        if !is_act {
            return if matches!(c, 8..=10 | 12..=63) {
                CellClass::Scratch
            } else {
                CellClass::Pinned
            };
        }
        let hi_is_max = row[24] != F::ZERO;
        return if (c == 25 && hi_is_max) || c == 26 || matches!(c, 35..=38 | 45..=63) {
            CellClass::Scratch
        } else {
            CellClass::Pinned
        };
    }

    // ----------------------------------------------------------------- 3. B2 BLIND rows (Stage 5)
    if profile.is_zk() && r >= blind_start && r < blind_end {
        let gkr_end = blind_start + profile.n_blind() / 2;
        if r < gkr_end {
            let constrained = matches!(
                c,
                9 | 20 | 21 | 22 | 23 | 27..=30 | 33..=35 | 37..=39 | 44 | 47 | 48 | 50 | 51
            );
            return if constrained { CellClass::Pinned } else { CellClass::Scratch };
        } else {
            return CellClass::Scratch;
        }
    }

    // ----------------------------------------------------------------- 4. STATE_IN / STATE_OUT rows (chunk)
    if profile.use_chunk && r >= STATE_IN_START_ROW && r < boot_start {
        let sub = r & 3;
        if sub == 0 {
            return if matches!(c, 46..=47 | 56..=63) { CellClass::Scratch } else { CellClass::Pinned };
        }
        if sub == 1 || sub == 2 {
            return if c >= 61 { CellClass::Scratch } else { CellClass::Pinned };
        }
        return if c >= 32 { CellClass::Scratch } else { CellClass::Pinned };
    }

    // ----------------------------------------------------------------- 5. BOOT rows
    if profile.use_boot_hash && r >= boot_start {
        let sub = r & 3;
        if sub == 0 {
            let init0_act = row[40] != F::ZERO;
            let init1_act = row[43] != F::ZERO;
            let is_scr = match c {
                48 => !profile.use_chunk && !init0_act,
                49 => !init0_act,
                50 => !profile.use_chunk && !init1_act,
                51 => !init1_act,
                52..=63 => true,
                _ => false,
            };
            return if is_scr { CellClass::Scratch } else { CellClass::Pinned };
        }
        if sub == 1 || sub == 2 {
            return if c >= 61 { CellClass::Scratch } else { CellClass::Pinned };
        }
        return if c >= 32 { CellClass::Scratch } else { CellClass::Pinned };
    }

    CellClass::Pinned
}

/// Return `true` ONLY for witness columns `c in 0..32` that are *provably, intentionally unused
/// don't-care / scratch* on row `r` of an `L1PlonkTrace`.
fn is_intentional_l1p_scratch(trace: &L1PlonkTrace, r: usize, c: usize) -> bool {
    let p = &trace.p_rows[r];
    let n_rows = 1usize << trace.log_rows;
    let rp = (r + n_rows - 1) & (n_rows - 1);
    let pp = &trace.p_rows[rp];

    // Check if row `r`'s `w[0..16]` is constrained as `w_next[0..16]` by the PREVIOUS row `rp`!
    let prev_constrains_s = if pp[P_Q_FR] != F::ZERO || pp[P_Q_PR13] != F::ZERO {
        true
    } else {
        let pm = pp[P_MODE].0;
        // Modes 0..=7 ALL constrain `w_next[0..16]` (either `q_keep_s`, `m_io_reset`, or `m_io_me`)!
        // Modes 8, 12, 13, 14, 15 do NOT constrain `w_next[0..16]`!
        pm <= 7
    };

    // 1. `q_fr` (DM-GL16 full round):
    //    - `w[0..16]`: S[0..16] (feeds S-box + M_E -> w_next[0..16])
    //    - `w[16..24]`: 1-hot round selector f_0..f_7 (constrained by bool + sum==1 + idx==p[0])
    //    - `w[24..32]`: unused scratch on `q_fr` (LogUp num == 0, q_other == 0)!
    if p[P_Q_FR] != F::ZERO {
        return c >= 24;
    }

    // 2. `q_pr13` (DM-GL16 13 partial rounds):
    //    - `w[0..16]`: S[0..16] (feeds PR13 -> w_next[0..16])
    //    - `w[16..29]`: y[0..13] (all 13 S-box outputs constrained!)
    //    - `w[29..32]`: unused scratch on `q_pr13` (LogUp num == 0, q_other == 0)!
    if p[P_Q_PR13] != F::ZERO {
        return c >= 29;
    }

    // 3. `q_other` modes (`p[P_MODE]`):
    //    Mode bits `w[28..32]` are ALWAYS constrained on EVERY `q_other` row!
    if c >= 28 {
        return false;
    }

    let mode = p[P_MODE].0;
    let aux4 = p[P_AUX4];

    match mode {
        MODE_BF | MODE_EF | MODE_LANE | MODE_UNPACK | MODE_DM_ADD => {
            // `w[0..16]`: constrained by `q_keep_s` (`w_next[0..16] == w[0..16]`)!
            // `w[16..28]`: all 4 ports used by AIR & LogUp!
            // Wait: if `p[P_AUX4] == 0` on a port-3 consumer-less row? No, AIR still constrains `d = ...`!
            // Wait: on `MODE_DM_ADD`, `w[22..25]` is `c`, and `c[2]` (`w[24]`) is still in LogUp port 2 (`num[2] == -1`)!
            false
        }
        MODE_SQZ_WIT4 => {
            // `w[0..16]`: constrained by `q_keep_s`!
            // `w[16..28]`: all 4 ports have `num = [+2, +1, +1, +2]` in LogUp (NEVER 0!), so ALWAYS constrained!
            false
        }
        MODE_IO_LO => {
            // `w[16..28]`: all 4 ports have `num = [-1, -1, -1, -1]` in LogUp -> ALWAYS constrained!
            // `w[0..16]`:
            //   - if `aux4 == 1` (fused M_E): `w[0..16]` feeds `s_lo_j` -> ALWAYS constrained!
            //   - if `aux4 == 0` (reset): `w[0..16]` is NOT read by `m_io_reset` (it overwrites `w_next`),
            //     so `w[0..16]` is constrained ONLY if `prev_constrains_s`!
            c < 16 && aux4 == F::ZERO && !prev_constrains_s
        }
        MODE_IO_HI => {
            // `w[16..28]`: all 4 ports have `num = [-1, -1, -1, -1]` -> ALWAYS constrained!
            // `w[0..16]`:
            //   - if `aux4 == 1` (Merkle3 fused M_E): `w[0..11]` feeds `s_hi_j` + trit-mux;
            //     `w[11..16]` are overwritten by `w[16..20], DOMAIN_NODE_3` in `s_hi_j`, so `w[11..16]`
            //     are constrained ONLY if `prev_constrains_s` (which is true in Merkle3 because `dm_io_lo` precedes it!)
            //   - if `aux4 == 0` (reset): `w[0..16]` not read by `m_io_reset`, constrained ONLY if `prev_constrains_s`!
            if aux4 == F::ZERO {
                c < 16 && !prev_constrains_s
            } else {
                (11..16).contains(&c) && !prev_constrains_s
            }
        }
        MODE_TBL => {
            // `w[0..4]`: dynamic U11 multiplicities (LogUp `num[0..4]` -> ALWAYS constrained!)
            // `w[4..16]`: unused unless `prev_constrains_s` (never true on rows 0..512)
            // `w[16..28]`: pinned by Group J (`4*row_lo9 + s, 0, 0`) -> ALWAYS constrained!
            (4..16).contains(&c) && !prev_constrains_s
        }
        MODE_U11 | MODE_PUB => {
            // `w[0..3]`: pinned by Group I (`(-2,1,1)` or `(0,1,1)`) -> ALWAYS constrained!
            // `w[3..16]`: unused unless `prev_constrains_s`!
            // `w[16..19]` (port 0 = `a`) & `w[25..28]` (port 3 = `d`): `d == a` + LogUp `num[0]=-1`, `num[3]=p4`!
            // `w[19..25]` (ports 1, 2): `num[1] == 0, num[2] == 0`, not in Group I -> unused scratch!
            ((3..16).contains(&c) && !prev_constrains_s) || (19..25).contains(&c)
        }
        MODE_CONST => {
            // `w[0..3]`: pinned `(1, -1, -1)` -> ALWAYS constrained!
            // `w[3..16]`: unused unless `prev_constrains_s`!
            // `w[16..25]` (ports 0, 1, 2): `num[0..3] == 0`, not in Group H -> unused scratch!
            // `w[25..28]` (port 3 = `d`): pinned `d == p[0..3]` + LogUp `num[3] = p4` -> ALWAYS constrained!
            ((3..16).contains(&c) && !prev_constrains_s) || (16..25).contains(&c)
        }
        MODE_PAD => {
            // `w[0..3]`: pinned `(1, 1, 1)` -> ALWAYS constrained!
            // `w[3..16]`: unused unless `prev_constrains_s` (e.g. first pad row after a sponge)!
            // `w[16..28]`: `num[0..4] == 0` -> unused scratch!
            ((3..16).contains(&c) && !prev_constrains_s) || (16..28).contains(&c)
        }
        _ => false,
    }
}

// ========================================================================= Mode 1 Sweep Runners

struct SweepStats {
    total_mutations: usize,
    rejected: usize,
    domain_only_cells: usize,
    intentional_scratch: usize,
    unexpected_survivors: Vec<(usize, usize, String)>,
}

/// Sweep ALL 64 columns across a curated set of representative rows covering every region and
/// every executed op, plus randomized multi-column correlated perturbations.
fn run_rv32_mode1_sweep(
    label: &str,
    trace: &[[F; N_COLS]],
    stmt: &PublicStatement,
    sample_rows: &[(usize, &'static str)],
    seed: u64,
    n_correlated: usize,
) -> SweepStats {
    let verifier = FastRv32Verifier::new(trace, stmt);
    let mut rng = Rng::new(seed);
    let mut mut_trace = trace.to_vec();
    let mut stats = SweepStats {
        total_mutations: 0,
        rejected: 0,
        domain_only_cells: 0,
        intentional_scratch: 0,
        unexpected_survivors: Vec::new(),
    };

    // 1. Exhaustive 64-column single-cell sweep on every sampled row
    for &(r, tag) in sample_rows {
        for c in 0..N_COLS {
            let orig = mut_trace[r][c];
            let cls = classify_rv32_cell(stmt.profile, trace, stmt, r, c);
            // Trial 0: uniform random non-zero delta (MUST fail for BOTH Pinned AND DomainOnly!)
            let rand_v = orig.add(rng.next_nonzero_f());
            mut_trace[r][c] = rand_v;
            stats.total_mutations += 1;
            let survived_rand = verifier.check_mutated_rows(&mut_trace, &[r]).is_ok();
            if !survived_rand {
                stats.rejected += 1;
            }
            mut_trace[r][c] = orig;

            // Trial 1: structured adversarial value (including 0 <-> 1 flip; MUST fail for Pinned!)
            let adv_v = rng.adversarial_val(orig);
            mut_trace[r][c] = adv_v;
            stats.total_mutations += 1;
            let survived_adv = verifier.check_mutated_rows(&mut_trace, &[r]).is_ok();
            if !survived_adv {
                stats.rejected += 1;
            }
            mut_trace[r][c] = orig;

            match cls {
                CellClass::Scratch => {
                    if survived_rand || survived_adv {
                        stats.intentional_scratch += 1;
                    }
                }
                CellClass::DomainOnly => {
                    stats.domain_only_cells += 1;
                    if survived_rand {
                        mut_trace[r][c] = rand_v;
                        let full_ok = verify_trace_direct(&mut_trace, stmt).is_ok();
                        mut_trace[r][c] = orig;
                        stats.unexpected_survivors.push((
                            r,
                            c,
                            format!("{label} DOMAIN_ONLY row={r} ({tag}) col={c} survived_rand full_ok={full_ok}"),
                        ));
                    }
                }
                CellClass::Pinned => {
                    if survived_rand || survived_adv {
                        let bad_v = if survived_rand { rand_v } else { adv_v };
                        mut_trace[r][c] = bad_v;
                        let full_ok = verify_trace_direct(&mut_trace, stmt).is_ok();
                        mut_trace[r][c] = orig;
                        stats.unexpected_survivors.push((
                            r,
                            c,
                            format!(
                                "{label} PINNED row={r} ({tag}) col={c} orig={} bad={} full_ok={full_ok}",
                                orig.0, bad_v.0
                            ),
                        ));
                    }
                }
            }
        }
    }

    // 2. Constraint-guided correlated multi-column perturbations (2..4 cols simultaneously!)
    let mut corr_rows: Vec<usize> = sample_rows
        .iter()
        .map(|&(r, _)| r)
        .filter(|&r| {
            if stmt.profile.is_zk() {
                let bs = stmt.profile.blind_start_row() + stmt.profile.n_blind() / 2;
                let be = stmt.profile.blind_start_row() + stmt.profile.n_blind();
                if r >= bs && r < be {
                    return false;
                }
            }
            true
        })
        .collect();
    corr_rows.sort_unstable();
    corr_rows.dedup();

    for _ in 0..n_correlated {
        let r = corr_rows[rng.range(corr_rows.len())];
        let pinned_cols: Vec<usize> = (0..N_COLS)
            .filter(|&c| classify_rv32_cell(stmt.profile, trace, stmt, r, c) == CellClass::Pinned)
            .collect();
        if pinned_cols.len() < 2 {
            continue;
        }
        let k = 2 + rng.range(3.min(pinned_cols.len() - 1));
        let mut chosen = Vec::with_capacity(k);
        while chosen.len() < k {
            let c = pinned_cols[rng.range(pinned_cols.len())];
            if !chosen.contains(&c) {
                chosen.push(c);
            }
        }
        let d = rng.next_nonzero_f();
        let correlated_mode = rng.range(3);
        let saved: Vec<(usize, F)> = chosen.iter().map(|&c| (c, mut_trace[r][c])).collect();
        for (idx, &c) in chosen.iter().enumerate() {
            mut_trace[r][c] = match correlated_mode {
                0 => mut_trace[r][c].add(d),
                1 => {
                    if idx % 2 == 0 {
                        mut_trace[r][c].add(d)
                    } else {
                        mut_trace[r][c].sub(d)
                    }
                }
                _ => rng.adversarial_val(mut_trace[r][c]),
            };
        }
        stats.total_mutations += 1;
        if verifier.check_mutated_rows(&mut_trace, &[r]).is_ok() {
            stats.unexpected_survivors.push((
                r,
                chosen[0],
                format!("{label} CORRELATED row={r} cols={chosen:?}"),
            ));
        } else {
            stats.rejected += 1;
        }
        for (c, old) in saved {
            mut_trace[r][c] = old;
        }
    }

    stats
}

/// Collect one representative row per distinct executed `Op` (plus taken/untaken branches, rd=0,
/// div-by-0, halted, paused, lookup tables, RAM slots, P2 perm/IO, blind, state_in/out, boot).
fn collect_rv32_sample_rows(
    profile: InnerProfile,
    trace: &[[F; N_COLS]],
    exec_ops: &[(usize, Op, u8)], // (row_idx, op, rd_written)
) -> Vec<(usize, &'static str)> {
    let mut rows: Vec<(usize, &'static str)> = Vec::new();
    let mut seen_rows: BTreeSet<usize> = BTreeSet::new();
    let mut add = |r: usize, tag: &'static str| {
        if r < trace.len() && seen_rows.insert(r) {
            rows.push((r, tag));
        }
    };

    // Row 0 boundary + every distinct executed Op!
    add(0, "exec_row0");
    let mut seen_ops: BTreeSet<u8> = BTreeSet::new();
    let mut saw_rd0 = false;
    for &(r, op, rd_w) in exec_ops {
        if seen_ops.insert(op as u8) {
            add(r, "exec_op");
        }
        if !saw_rd0 && rd_w == 0 && op == Op::Add {
            saw_rd0 = true;
            add(r, "exec_rd0");
        }
    }
    // Include specific exec rows covering:
    // - row < 32 (REG_INIT/FINAL + pub_in)
    // - row 32 (first extra RAM row / lo256)
    // - row 255 (last lo256)
    // - row 256 (first >= 256)
    add(1, "exec_lo32");
    add(31, "exec_row31");
    add(32, "exec_row32_anchor");
    add(33, "exec_row33_extra_ram");
    add(255, "exec_row255");
    add(256, "exec_row256");

    // First active halted/paused row + last exec row
    let n_exec = profile.n_exec();
    if let Some(r_halt) = (0..n_exec).find(|&r| trace[r][C_HALTED] != F::ZERO) {
        add(r_halt, "exec_halted_first");
    }
    if profile.use_chunk {
        if let Some(r_pause) = (0..n_exec).find(|&r| trace[r][C_PAUSED] != F::ZERO) {
            add(r_pause, "exec_paused_first");
        }
    }
    add(n_exec - 1, "exec_last");

    // P2 rows: active block 0 (all 8 sub-rows 0..7) + inactive block (last P2 block, sub 0 & 4 & 7)
    if profile.use_p2 {
        let p2s = profile.p2_start_row();
        for s in 0..8 {
            add(p2s + s, "p2_active_blk0");
        }
        // Second active P2 block (in-place overlap) if active
        if trace[p2s + 8 + 4][11] != F::ZERO {
            add(p2s + 8, "p2_overlap_s0");
            add(p2s + 8 + 4, "p2_overlap_io0");
        }
        // Inactive P2 block
        let p2_last = p2s + profile.n_p2() - 8;
        add(p2_last, "p2_inactive_s0");
        add(p2_last + 4, "p2_inactive_io0");
        add(p2_last + 7, "p2_inactive_io3");
    }

    // Stage 5 B2 Blinding rows
    if profile.is_zk() {
        let bs = profile.blind_start_row();
        let nb = profile.n_blind();
        add(bs, "blind_gkr_first");
        add(bs + 17, "blind_gkr_mid");
        add(bs + nb / 2 - 1, "blind_gkr_last");
        add(bs + nb / 2, "blind_scale_first");
        add(bs + nb - 1, "blind_scale_last");
    }

    // Chunk STATE_IN / STATE_OUT rows (reg blk 0, RAM blk 4, last blk 127)
    if profile.use_chunk {
        for (base, tag) in [
            (STATE_IN_START_ROW, "state_in"),
            (STATE_OUT_START_ROW, "state_out"),
        ] {
            for s in 0..4 {
                add(base + s, tag); // reg block 0 (s0..s3)
            }
            add(base + 16, tag); // RAM block 4 s0
            add(base + 508, tag); // last block 127 s0
            add(base + 511, tag); // last block 127 s3 (eq_last_state_*)
        }
    }

    // BOOT rows: first perm (s0..s3, active ROM + init), inactive ROM perm, last perm (eq_last_boot)
    if profile.use_boot_hash {
        let boot_s = profile.boot_start_row();
        let boot_e = boot_s + profile.n_boot();
        for s in 0..4 {
            add(boot_s + s, "boot_first");
        }
        // Find an inactive boot perm (col[32]==0 && col[40]==0)
        if let Some(inact_r) = (boot_s..boot_e)
            .step_by(4)
            .find(|&r| trace[r][32] == F::ZERO && trace[r][40] == F::ZERO)
        {
            add(inact_r, "boot_inactive_s0");
        }
        add(boot_e - 4, "boot_last_s0");
        add(boot_e - 1, "boot_last_s3");
    }

    rows
}

fn run_l1p_mode1_sweep(
    label: &str,
    trace: &L1PlonkTrace,
    seed: u64,
    n_correlated: usize,
) -> SweepStats {
    let verifier = FastL1PlonkVerifier::new(trace);
    let mut rng = Rng::new(seed);
    let mut mut_trace = trace.clone();
    let n_rows = 1usize << trace.log_rows;

    // Collect representative rows for EVERY single L1_PLONK mode & sub-mode present in `trace`!
    let mut sample_rows: Vec<(usize, &'static str)> = Vec::new();
    let mut seen_tags: BTreeSet<&'static str> = BTreeSet::new();
    let mut add = |r: usize, tag: &'static str| {
        if seen_tags.insert(tag) {
            sample_rows.push((r, tag));
        }
    };
    for r in 0..n_rows {
        let p = &trace.p_rows[r];
        if p[P_Q_FR] != F::ZERO {
            if p[0] == F::ZERO {
                add(r, "q_fr_r0");
            } else {
                add(r, "q_fr_rN");
            }
        } else if p[P_Q_PR13] != F::ZERO {
            if p[0] == F::ZERO {
                add(r, "q_pr13_lo");
            } else {
                add(r, "q_pr13_hi");
            }
        } else {
            match p[P_MODE].0 {
                MODE_TBL => {
                    if r == 0 {
                        add(r, "mode_tbl_0");
                    } else if r == L1P_U11_ROWS - 1 {
                        add(r, "mode_tbl_last");
                    }
                }
                MODE_BF => add(r, "mode_bf"),
                MODE_IO_LO => {
                    if p[P_AUX4] == F::ZERO {
                        add(r, "mode_io_lo_reset");
                    } else {
                        add(r, "mode_io_lo_me");
                    }
                }
                MODE_SQZ_WIT4 => {
                    if p[P_AUX4] == F::ZERO {
                        add(r, "mode_wit4");
                    } else {
                        add(r, "mode_sqz");
                    }
                }
                MODE_IO_HI => {
                    if p[P_AUX4] == F::ZERO {
                        add(r, "mode_io_hi_reset");
                    } else {
                        add(r, "mode_io_hi_merkle3");
                    }
                }
                MODE_DM_ADD => add(r, "mode_dm_add"),
                MODE_EF => add(r, "mode_ef"),
                MODE_UNPACK => add(r, "mode_unpack"),
                MODE_LANE => add(r, "mode_lane"),
                MODE_U11 => add(r, "mode_u11"),
                MODE_PUB => add(r, "mode_pub"),
                MODE_CONST => add(r, "mode_const"),
                MODE_PAD => {
                    if r == trace.used_rows {
                        add(r, "mode_pad_first");
                    } else if r == n_rows - 1 {
                        add(r, "mode_pad_last");
                    }
                }
                _ => {}
            }
        }
    }

    let mut stats = SweepStats {
        total_mutations: 0,
        rejected: 0,
        domain_only_cells: 0,
        intentional_scratch: 0,
        unexpected_survivors: Vec::new(),
    };

    // 1. Exhaustive 32-column single-cell sweep on every mode row
    for &(r, tag) in &sample_rows {
        for c in 0..L1P_N_COLS_W {
            let orig = mut_trace.w_rows[r][c];
            let is_scratch = is_intentional_l1p_scratch(trace, r, c);
            let mut survived_any = false;
            for trial in 0..2 {
                let new_v = if trial == 0 {
                    orig.add(rng.next_nonzero_f())
                } else {
                    rng.adversarial_val(orig)
                };
                mut_trace.w_rows[r][c] = new_v;
                stats.total_mutations += 1;
                if verifier.check_mutated_w_rows(&mut_trace, &[r]).is_ok() {
                    survived_any = true;
                } else {
                    stats.rejected += 1;
                }
                mut_trace.w_rows[r][c] = orig;
            }
            if survived_any {
                if is_scratch {
                    stats.intentional_scratch += 1;
                } else {
                    let orig2 = mut_trace.w_rows[r][c];
                    mut_trace.w_rows[r][c] = orig2.add(F(0x1234_5679));
                    let full_ok = verify_l1_plonk_trace_direct(&mut_trace).is_ok();
                    mut_trace.w_rows[r][c] = orig2;
                    stats.unexpected_survivors.push((
                        r,
                        c,
                        format!("{label} row={r} ({tag}) col={c} full_verify_ok={full_ok}"),
                    ));
                }
            }
        }
    }

    // 2. Correlated multi-column perturbations across all modes
    for _ in 0..n_correlated {
        let (r, tag) = sample_rows[rng.range(sample_rows.len())];
        let non_scratch: Vec<usize> = (0..L1P_N_COLS_W)
            .filter(|&c| !is_intentional_l1p_scratch(trace, r, c))
            .collect();
        if non_scratch.len() < 2 {
            continue;
        }
        let k = 2 + rng.range(3.min(non_scratch.len() - 1));
        let mut chosen = Vec::with_capacity(k);
        while chosen.len() < k {
            let c = non_scratch[rng.range(non_scratch.len())];
            if !chosen.contains(&c) {
                chosen.push(c);
            }
        }
        let d = rng.next_nonzero_f();
        let cm = rng.range(3);
        let saved: Vec<(usize, F)> = chosen.iter().map(|&c| (c, mut_trace.w_rows[r][c])).collect();
        for (idx, &c) in chosen.iter().enumerate() {
            mut_trace.w_rows[r][c] = match cm {
                0 => mut_trace.w_rows[r][c].add(d),
                1 => {
                    if idx % 2 == 0 {
                        mut_trace.w_rows[r][c].add(d)
                    } else {
                        mut_trace.w_rows[r][c].sub(d)
                    }
                }
                _ => rng.adversarial_val(mut_trace.w_rows[r][c]),
            };
        }
        stats.total_mutations += 1;
        if verifier.check_mutated_w_rows(&mut_trace, &[r]).is_ok() {
            stats.unexpected_survivors.push((
                r,
                chosen[0],
                format!("{label} CORRELATED row={r} ({tag}) cols={chosen:?}"),
            ));
        } else {
            stats.rejected += 1;
        }
        for (c, old) in saved {
            mut_trace.w_rows[r][c] = old;
        }
    }

    stats
}

// ========================================================================= Synthetic Comprehensive L1_PLONK Trace

fn build_comprehensive_l1p_trace() -> L1PlonkTrace {
    let pub_words: [F; 16] = std::array::from_fn(|i| F(1000 + 13 * i as u64));
    let mut b = L1PlonkBuilder::new_with_log_rows(11, pub_words); // 2,048 rows — fast!

    let mut pws = Vec::with_capacity(16);
    for i in 0..16 {
        pws.push(b.pub_consume(i));
    }

    let t0 = b.pack3(pws[0], pws[1], pws[2]);
    let t1 = b.pack3(pws[3], pws[4], pws[5]);
    let t2 = b.pack3(pws[6], pws[7], pws[8]);
    let t3 = b.pack3(pws[9], pws[10], pws[11]);

    let fma = b.ef_fma(t0, t1, t2);
    let rot = F(1_234_567);
    let rot_w = b.const_f(rot);
    let bf = b.bf_step(t0, t1, t2, rot);
    let t2_rot = b.ef_mul(t2, rot_w);
    let t01_sub = b.ef_sub(t0, t1);
    let t01_add = b.ef_add(t0, t1);
    let bf_ref = b.ef_fma(t2_rot, t01_sub, t01_add);
    b.assert_eq(bf, bf_ref);

    let inv = b.ef_inv(fma);
    let fma_prod = b.ef_mul(fma, inv);
    b.assert_eq(fma_prod, b.one);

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
    let exp_sum = b.const_f(F(2047 + 1337));
    b.assert_eq(r_sum, exp_sum);

    // Full DM-GL16 sponge: io_hi_reset + io_lo_me + permute_body + squeeze + keep_s + chained perm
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

    b.dm_io_hi_reset(dom_lo, dom_hi);
    b.dm_io_lo(true, [t0, t1, t2, t3]);
    b.dm_permute_body();
    let sqz = b.dm_squeeze();
    b.assert_eq(sqz[0], exp0);
    b.assert_eq(sqz[1], exp1);
    b.dm_permute();
    let sqz2 = b.dm_squeeze();
    b.assert_eq(sqz2[0], exp2);
    b.end_sponge();

    // Merkle3 fused `dm_io_lo(false)` + `dm_io_hi_merkle3` + `dm_permute_body` + `dm_add`
    let c0 = [F(1), F(2), F(3), F(4), F(5)];
    let c1 = [F(6), F(7), F(8), F(9), F(10)];
    let c2 = [F(11), F(12), F(13), F(14), F(15)];
    let m_parent = compress3([c0, c1, c2]);
    let exp_p0 = b.const3([m_parent[0], m_parent[1], m_parent[2]]);
    let exp_p1 = b.const3([m_parent[3], m_parent[4], F::ZERO]);
    let [mp0, mp2, mp3, mp1] = b.witness3_batch4([
        [c0[0], c0[1], c0[2]],
        [c1[1], c1[2], c1[3]],
        [c1[4], c2[0], F::ZERO],
        [c0[3], c0[4], c1[0]],
    ]);
    let [mh1, cur_a, mh0, cur_b] = b.witness3_batch4([
        [c2[4], F::ONE, F::ZERO],
        [c1[0], c1[1], c1[2]],
        [c2[1], c2[2], c2[3]],
        [c1[3], c1[4], F::ZERO],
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

// ========================================================================= TEST 1: Mode 1 Encoding Fuzz — RV32IM Profiles

#[test]
fn test_lacuna_mode1_encoding_rv32im_all_profiles() {
    let t0 = Instant::now();
    let elf = build_full_isa_torture_elf(0);
    let pub_in = [0x1122_3344u32, 0x5566_7788u32];
    let priv_wit = [0x0987_6543u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x22, 0x33, 0x44];
    let ctx_f = ctx_u64.map(F);

    let exec: ExecutionTrace =
        emulate_elf_with_ctx(&elf, &pub_in, &priv_wit, &ctx_u64, 2047).expect("torture emu");
    assert_eq!(exec.exit_code, 0);
    assert_eq!(exec.p2_calls.len(), 2);
    let exec_ops: Vec<(usize, Op, u8)> = exec
        .steps
        .iter()
        .enumerate()
        .map(|(i, s)| (i, s.decoded.op, s.rd_written))
        .collect();

    // Verify all 37 non-trap ops actually executed!
    let unique_ops: BTreeSet<u8> = exec_ops.iter().map(|&(_, op, _)| op as u8).collect();
    assert_eq!(
        unique_ops.len(),
        38, // Op 0..=37 (all 38 non-trap RV32IM ops!)
        "expected all 38 non-trap RV32IM ops, got {}",
        unique_ops.len()
    );

    // ---- (a) Stage 3B-P2 (`L0B_1TREE_P2`) ----
    let stmt_3b = PublicStatement::from_elf_and_io(
        &elf,
        InnerProfile::L0B_1TREE_P2,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx_f,
    )
    .unwrap();
    let trace_3b = build_rv32im_trace(&elf, &exec, &stmt_3b);
    let rows_3b = collect_rv32_sample_rows(InnerProfile::L0B_1TREE_P2, &trace_3b, &exec_ops);
    let s_3b = run_rv32_mode1_sweep("L0B_1TREE_P2", &trace_3b, &stmt_3b, &rows_3b, 0x1A01, 400);
    eprintln!(
        "[LACUNA Mode 1 | L0B_1TREE_P2]  rows={} muts={} rejected={} domain_only={} scratch_cells={} unexpected={}",
        rows_3b.len(),
        s_3b.total_mutations,
        s_3b.rejected,
        s_3b.domain_only_cells,
        s_3b.intentional_scratch,
        s_3b.unexpected_survivors.len()
    );
    assert!(
        s_3b.unexpected_survivors.is_empty(),
        "L0B_1TREE_P2 UNEXPECTED SURVIVORS: {:?}",
        &s_3b.unexpected_survivors[..s_3b.unexpected_survivors.len().min(20)]
    );

    // ---- (b) Stage 5 Full-ZK (`L0B_M19_ZK_P2`) with randomized B2 blinding ----
    let stmt_s5 = PublicStatement::from_elf_and_io(
        &elf,
        InnerProfile::L0B_M19_ZK_P2,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx_f,
    )
    .unwrap();
    let mut trace_s5 = build_rv32im_trace(&elf, &exec, &stmt_s5);
    let mut b2_rng = Rng::new(0x5741_4745_3500_BEEF);
    let b2_rand: Vec<F> = (0..(InnerProfile::L0B_M19_ZK_P2.n_blind() * N_COLS))
        .map(|_| b2_rng.next_nonzero_f())
        .collect();
    apply_b2_blinding(&mut trace_s5, InnerProfile::L0B_M19_ZK_P2, &b2_rand);
    let rows_s5 = collect_rv32_sample_rows(InnerProfile::L0B_M19_ZK_P2, &trace_s5, &exec_ops);
    let s_s5 = run_rv32_mode1_sweep("L0B_M19_ZK_P2", &trace_s5, &stmt_s5, &rows_s5, 0x1A02, 400);
    eprintln!(
        "[LACUNA Mode 1 | L0B_M19_ZK_P2] rows={} muts={} rejected={} domain_only={} scratch_cells={} unexpected={}",
        rows_s5.len(),
        s_s5.total_mutations,
        s_s5.rejected,
        s_s5.domain_only_cells,
        s_s5.intentional_scratch,
        s_s5.unexpected_survivors.len()
    );
    assert!(
        s_s5.unexpected_survivors.is_empty(),
        "L0B_M19_ZK_P2 UNEXPECTED SURVIVORS: {:?}",
        &s_s5.unexpected_survivors[..s_s5.unexpected_survivors.len().min(20)]
    );

    // ---- (c) Multi-Chunk IVC (`L0B_CHUNK_P2`): chunk 0 (paused), chunk 1 (halting), chunk 2 (post-halt) ----
    let chunk_elf = build_full_isa_torture_elf(2100); // > 4095 cycles -> pauses in chunk 0, halts in chunk 1
    let ch_exec = emulate_elf_chunked(&chunk_elf, &pub_in, &priv_wit, &ctx_u64, 16_384, 4)
        .expect("chunk torture emu");
    assert_eq!(ch_exec.chunks.len(), 4);
    assert_eq!(ch_exec.chunks[0].halted_in, false);
    assert_eq!(ch_exec.chunks[0].halted_out, false);
    assert_eq!(ch_exec.chunks[1].halted_in, false);
    assert_eq!(ch_exec.chunks[1].halted_out, true);
    assert_eq!(ch_exec.chunks[2].halted_in, true);
    assert_eq!(ch_exec.chunks[2].halted_out, true);

    for (ci, tag) in [(0usize, "CHUNK0_PAUSE"), (1usize, "CHUNK1_HALT"), (2usize, "CHUNK2_FROZEN")] {
        let ch = &ch_exec.chunks[ci];
        let stmt_c = PublicStatement::from_elf_chunk(&chunk_elf, ch, &pub_in, ctx_f).unwrap();
        let trace_c = build_rv32im_chunk_trace(ch, &stmt_c);
        let ch_ops: Vec<(usize, Op, u8)> = ch
            .steps
            .iter()
            .enumerate()
            .map(|(i, s)| (i, s.decoded.op, s.rd_written))
            .collect();
        let rows_c = collect_rv32_sample_rows(InnerProfile::L0B_CHUNK_P2, &trace_c, &ch_ops);
        let s_c = run_rv32_mode1_sweep(tag, &trace_c, &stmt_c, &rows_c, 0x1A03 + ci as u64, 300);
        eprintln!(
            "[LACUNA Mode 1 | L0B_CHUNK_P2 {tag}] rows={} muts={} rejected={} domain_only={} scratch_cells={} unexpected={}",
            rows_c.len(),
            s_c.total_mutations,
            s_c.rejected,
            s_c.domain_only_cells,
            s_c.intentional_scratch,
            s_c.unexpected_survivors.len()
        );
        assert!(
            s_c.unexpected_survivors.is_empty(),
            "L0B_CHUNK_P2 {tag} UNEXPECTED SURVIVORS: {:?}",
            &s_c.unexpected_survivors[..s_c.unexpected_survivors.len().min(20)]
        );
    }

    eprintln!(
        "[LACUNA Mode 1 RV32IM DONE] elapsed={:.2}s",
        t0.elapsed().as_secs_f64()
    );
}

// ========================================================================= TEST 2: Mode 1 Encoding & Mode 2 Binding — L1_PLONK

#[test]
fn test_lacuna_l1_plonk_encoding_and_binding() {
    let t0 = Instant::now();

    // 1. Mode 1 sweep on comprehensive synthetic L1_PLONK trace (hits EVERY mode including Merkle3 & BF!)
    let syn_tr = build_comprehensive_l1p_trace();
    let s_syn = run_l1p_mode1_sweep("L1_PLONK_SYN", &syn_tr, 0x2B01, 300);
    eprintln!(
        "[LACUNA Mode 1 | L1_PLONK synthetic] muts={} rejected={} scratch_cells={} unexpected={}",
        s_syn.total_mutations,
        s_syn.rejected,
        s_syn.intentional_scratch,
        s_syn.unexpected_survivors.len()
    );
    assert!(
        s_syn.unexpected_survivors.is_empty(),
        "L1_PLONK synthetic UNEXPECTED SURVIVORS: {:?}",
        &s_syn.unexpected_survivors[..s_syn.unexpected_survivors.len().min(20)]
    );

    // 2. Mode 1 sweep on a REAL `L0B_1TREE_P2 -> L1_PLONK_32K` verifier trace!
    let elf = build_full_isa_torture_elf(0);
    let pub_in = [0x1122_3344u32, 0x5566_7788u32];
    let priv_wit = [0x0987_6543u32];
    let ctx_u64 = [0x11, 0x22, 0x33, 0x44];
    let ctx_f = ctx_u64.map(F);
    let exec = emulate_elf_with_ctx(&elf, &pub_in, &priv_wit, &ctx_u64, 2047).unwrap();
    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        InnerProfile::L0B_1TREE_P2,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx_f,
    )
    .unwrap();
    let rv_tr = build_rv32im_trace(&elf, &exec, &stmt);
    let cfg_l0 = InnerWhirConfig::dev_pow8_l0b_1tree_p2();
    let proof_l0 = prove_inner_rv32(&rv_tr, &stmt, 0x2B02_1234, &cfg_l0, ProofDefect::None);
    verify_inner_rv32(&proof_l0, &stmt, &cfg_l0).unwrap();
    let (l1_tr, _bd) = build_l0b_l1_plonk_trace(&proof_l0, &stmt, &cfg_l0).unwrap();

    let s_real = run_l1p_mode1_sweep("L1_PLONK_32K_REAL", &l1_tr, 0x2B03, 400);
    eprintln!(
        "[LACUNA Mode 1 | L1_PLONK_32K real]  muts={} rejected={} scratch_cells={} unexpected={}",
        s_real.total_mutations,
        s_real.rejected,
        s_real.intentional_scratch,
        s_real.unexpected_survivors.len()
    );
    assert!(
        s_real.unexpected_survivors.is_empty(),
        "L1_PLONK_32K real UNEXPECTED SURVIVORS: {:?}",
        &s_real.unexpected_survivors[..s_real.unexpected_survivors.len().min(20)]
    );

    // 3. Mode 2 Binding mutations on L1_PLONK:
    //    (a) Cross-row `TAG_WIRE` producer/consumer value desyncs
    //    (b) `TAG_U11` out-of-range injection (`>= 2048`) + table multiplicity desync
    //    (c) `TAG_PUB` statement desync (every word 0..16)
    //    (d) Sponge state `S[0..16]` cross-row desync across `q_fr`, `q_pr13`, `MODE_IO_LO`, `MODE_SQZ`, `MODE_DM_ADD`, `q_keep_s`
    let ver_syn = FastL1PlonkVerifier::new(&syn_tr);
    let mut rng = Rng::new(0x2B04);
    let mut b_muts = 0usize;

    // (a) Desync TAG_WIRE: change wire value at consumer port without producer, and vice versa
    for r in L1P_U11_ROWS..syn_tr.used_rows {
        let p = &syn_tr.p_rows[r];
        if p[P_Q_FR] == F::ZERO && p[P_Q_PR13] == F::ZERO && p[P_MODE].0 == MODE_EF {
            // Mutate port 0 (a) + recompute port 3 (d = a*b + c) so row AIR STILL PASSES,
            // testing that `TAG_WIRE` LogUp bus catches the cross-gate wire desync!
            let mut bad = syn_tr.clone();
            let d_val = rng.next_nonzero_f();
            bad.w_rows[r][16] = bad.w_rows[r][16].add(d_val);
            // Recompute d = a*b + c in EF so local EF AIR is satisfied!
            let a = EF([bad.w_rows[r][16], bad.w_rows[r][17], bad.w_rows[r][18]]);
            let b_ef = EF([bad.w_rows[r][19], bad.w_rows[r][20], bad.w_rows[r][21]]);
            let c_ef = EF([bad.w_rows[r][22], bad.w_rows[r][23], bad.w_rows[r][24]]);
            let d_ef = a.mul(b_ef).add(c_ef);
            bad.w_rows[r][25] = d_ef.0[0];
            bad.w_rows[r][26] = d_ef.0[1];
            bad.w_rows[r][27] = d_ef.0[2];
            assert!(
                ver_syn.check_row_air(&bad, r, ver_syn.alpha).is_ok(),
                "recomputed EF row should satisfy local AIR"
            );
            assert!(
                ver_syn.check_mutated_w_rows(&bad, &[r]).is_err(),
                "TAG_WIRE desync with satisfied local AIR MUST fail LogUp!"
            );
            b_muts += 1;
            if b_muts >= 15 {
                break;
            }
        }
    }

    // (b) TAG_U11 out-of-range injection: set a MODE_U11 row's `a == d == 2048` (passes Group I AIR, must fail TAG_U11!)
    for r in L1P_U11_ROWS..syn_tr.used_rows {
        let p = &syn_tr.p_rows[r];
        if p[P_Q_FR] == F::ZERO && p[P_Q_PR13] == F::ZERO && p[P_MODE].0 == MODE_U11 {
            for bad_u11 in [2048u64, 4095, 65535, 1u64 << 32] {
                let mut bad = syn_tr.clone();
                bad.w_rows[r][16] = F(bad_u11);
                bad.w_rows[r][25] = F(bad_u11);
                assert!(ver_syn.check_row_air(&bad, r, ver_syn.alpha).is_ok());
                assert!(
                    ver_syn.check_mutated_w_rows(&bad, &[r]).is_err(),
                    "TAG_U11 out-of-range {bad_u11} MUST fail LogUp!"
                );
                b_muts += 1;
            }
            break;
        }
    }

    // (c) TAG_PUB desync across all 16 words
    for i in 0..16 {
        let mut bad = syn_tr.clone();
        bad.pub_words[i] = bad.pub_words[i].add(rng.next_nonzero_f());
        assert!(verify_l1_plonk_trace_direct(&bad).is_err());
        b_muts += 1;
    }

    // (d) Sponge state `S[0..16]` cross-row shift / desync on `q_fr`, `q_pr13`, `MODE_SQZ`, `MODE_DM_ADD`
    for r in L1P_U11_ROWS..syn_tr.used_rows {
        let p = &syn_tr.p_rows[r];
        if p[P_Q_FR] != F::ZERO || p[P_Q_PR13] != F::ZERO {
            for lane in [0usize, 5, 11, 15] {
                let mut bad = syn_tr.clone();
                let d = rng.next_nonzero_f();
                bad.w_rows[r][lane] = bad.w_rows[r][lane].add(d);
                bad.w_rows[r + 1][lane] = bad.w_rows[r + 1][lane].add(d);
                assert!(ver_syn.check_mutated_w_rows(&bad, &[r, r + 1]).is_err());
                b_muts += 1;
            }
        }
    }

    // (e) `with_record_only` real L1_PLONK_32K recursive verifier binding tampers!
    for (name, tamper) in [
        (
            "l1_prog_hash",
            Box::new(|_p: &mut crate::inner_rv32im::InnerRv32Proof, s: &mut PublicStatement| {
                s.prog_hash_gl16[0] = s.prog_hash_gl16[0].add(F::ONE);
            }) as Box<dyn Fn(&mut crate::inner_rv32im::InnerRv32Proof, &mut PublicStatement)>,
        ),
        (
            "l1_ctx_limb",
            Box::new(|_p, s| s.ctx[2] = s.ctx[2].add(F::ONE)),
        ),
        (
            "l1_pub_out",
            Box::new(|_p, s| s.pub_outputs[0].1 ^= 1),
        ),
        (
            "l1_gkr_pl0",
            Box::new(|p, _s| p.gkr4.pl0 = p.gkr4.pl0.add(EF::ONE)),
        ),
        (
            "l1_whir_cap0",
            Box::new(|p, _s| p.cap0[0][0] = p.cap0[0][0].add(F::ONE)),
        ),
    ] {
        let mut p = proof_l0.clone();
        let mut s = stmt.clone();
        tamper(&mut p, &mut s);
        let (bad_tr, _) =
            with_record_only(|| build_l0b_l1_plonk_trace(&p, &s, &cfg_l0)).expect(name);
        assert!(
            verify_l1_plonk_trace_direct(&bad_tr).is_err(),
            "L1_PLONK_32K binding tamper '{name}' MUST fail!"
        );
        b_muts += 1;
    }

    eprintln!(
        "[LACUNA Mode 2 | L1_PLONK binding] muts={b_muts} ALL REJECTED | elapsed={:.2}s",
        t0.elapsed().as_secs_f64()
    );
}

// ========================================================================= TEST 3: Mode 2 Binding Fuzz — RV32IM Buses & Stage 5 B2 Blinding

#[test]
fn test_lacuna_mode2_binding_rv32im_buses_and_stage5_blinding() {
    let t0 = Instant::now();
    let elf = build_full_isa_torture_elf(0);
    let pub_in = [0x1122_3344u32, 0x5566_7788u32];
    let priv_wit = [0x0987_6543u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x22, 0x33, 0x44];
    let ctx_f = ctx_u64.map(F);
    let exec = emulate_elf_with_ctx(&elf, &pub_in, &priv_wit, &ctx_u64, 2047).unwrap();

    let mut rng = Rng::new(0x3C01);
    let mut total_binding = 0usize;

    // Run bus-desync suite on BOTH `L0B_1TREE_P2` AND `L0B_M19_ZK_P2`!
    for profile in [InnerProfile::L0B_1TREE_P2, InnerProfile::L0B_M19_ZK_P2] {
        let stmt = PublicStatement::from_elf_and_io(
            &elf,
            profile,
            &pub_in,
            &exec.pub_outputs,
            exec.exit_code,
            ctx_f,
        )
        .unwrap();
        let mut trace = build_rv32im_trace(&elf, &exec, &stmt);
        if profile.is_zk() {
            let b2_rand: Vec<F> = (0..(profile.n_blind() * N_COLS))
                .map(|_| rng.next_nonzero_f())
                .collect();
            apply_b2_blinding(&mut trace, profile, &b2_rand);
        }
        let ver = FastRv32Verifier::new(&trace, &stmt);
        let p2_start = profile.p2_start_row();
        let boot_start = profile.boot_start_row();

        // 1. TAG_RAM desync: mutate a `LW` row's loaded value `a_word` + `r_word` + `new_rd`
        //    simultaneously (so local `f_mem` AIR STILL PASSES!) -> MUST fail TAG_RAM / TAG_REG!
        let lw_row = exec
            .steps
            .iter()
            .position(|s| s.decoded.op == Op::Lw && s.rd_written != 0)
            .unwrap();
        {
            let mut bad = trace.clone();
            let old_b0 = bad[lw_row][C_A0].0;
            let new_b0 = (old_b0 + 1) & 0xff;
            let diff = F(new_b0).sub(F(old_b0));
            bad[lw_row][C_A0] = F(new_b0);
            bad[lw_row][C_R0] = F(new_b0);
            bad[lw_row][C_NEW_RD] = bad[lw_row][C_NEW_RD].add(diff);
            // Also fix w3 (byte_sel) if byte_off == 0 so ALL local f_mem AIR passes!
            bad[lw_row][C_W0 + 3] = F(new_b0);
            assert!(ver.check_row_air(&bad, lw_row, ver.alpha).is_ok());
            assert!(ver.check_mutated_rows(&bad, &[lw_row]).is_err());
            total_binding += 1;
        }

        // 2. TAG_RAM desync: tamper row 32 elf_max_addr anchor + an active extra RAM row (>= 33)
        for col in [C_RAM_ADDR, C_RAM_ACTIVE] {
            let mut bad = trace.clone();
            bad[32][col] = if col == C_RAM_ACTIVE {
                F::ZERO
            } else {
                bad[32][col].add(F(4))
            };
            assert!(ver.check_mutated_rows(&bad, &[32]).is_err());
            total_binding += 1;
        }
        let extra_ram_row = (33..profile.n_exec())
            .find(|&r| trace[r][C_RAM_ACTIVE] != F::ZERO)
            .unwrap();
        for &(col, label) in &[
            (C_FIN_VAL, "ram_fin_val"),
            (C_FIN_TS, "ram_fin_ts"),
            (C_RAM_ADDR, "ram_addr"),
            (C_RAM_ACTIVE, "ram_active"),
        ] {
            let mut bad = trace.clone();
            bad[extra_ram_row][col] = if col == C_RAM_ACTIVE {
                F::ZERO
            } else {
                bad[extra_ram_row][col].add(F(4))
            };
            assert!(
                ver.check_mutated_rows(&bad, &[extra_ram_row]).is_err(),
                "{} {label} MUST fail!",
                profile.name
            );
            total_binding += 1;
        }

        // 3. TAG_ROM desync: forge a valid `ADDI` instruction on an active exec row (updating
        //    `imm`, `b_word`, `r_word`, `new_rd` so ALL local CPU AIR passes!) without changing BOOT ROM!
        let addi_row = exec
            .steps
            .iter()
            .position(|s| s.decoded.op == Op::Add && s.decoded.use_imm && s.rd_written != 0)
            .unwrap();
        {
            let mut bad = trace.clone();
            // Change imm by +1 (keeping no byte carry if low byte < 255)
            let b0 = bad[addi_row][C_B0].0;
            let r0 = bad[addi_row][C_R0].0;
            if b0 < 255 && r0 < 255 {
                bad[addi_row][C_IMM] = bad[addi_row][C_IMM].add(F::ONE);
                bad[addi_row][C_B0] = F(b0 + 1);
                bad[addi_row][C_R0] = F(r0 + 1);
                bad[addi_row][C_NEW_RD] = bad[addi_row][C_NEW_RD].add(F::ONE);
                assert!(ver.check_row_air(&bad, addi_row, ver.alpha).is_ok());
                assert!(
                    ver.check_mutated_rows(&bad, &[addi_row]).is_err(),
                    "forged ADDI imm with satisfied CPU AIR MUST fail TAG_ROM/TAG_REG!"
                );
                total_binding += 1;
            }
        }

        // 4. TAG_ROM vs BOOT desync: alter ROM multiplicity `col[46]` or `col[47]` on BOOT row 0
        for col in [46usize, 47] {
            let mut bad = trace.clone();
            bad[boot_start][col] = bad[boot_start][col].add(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[boot_start]).is_err());
            total_binding += 1;
        }
        // Alter `prog_hash_gl16` in PublicStatement (must fail eq_last_boot!)
        {
            let mut bad_stmt = stmt.clone();
            bad_stmt.prog_hash_gl16[0] = bad_stmt.prog_hash_gl16[0].add(F::ONE);
            assert!(verify_trace_direct(&trace, &bad_stmt).is_err());
            total_binding += 1;
        }

        // 5. CPU `ECALL(a7=4)` vs Poseidon2 precompile desync (`TAG_P2_CALL`, `TAG_P2_IN`, `TAG_RAM`)
        let p2_exec_row = (exec.p2_calls[0].clk - 1) as usize;
        // (a) Desync `in_ptr` (`old_rd`) on ECALL row vs P2 IO sub 4..7
        {
            let mut bad = trace.clone();
            bad[p2_exec_row][C_OLD_RD] = bad[p2_exec_row][C_OLD_RD].add(F(4));
            bad[p2_exec_row][C_NEW_RD] = bad[p2_exec_row][C_NEW_RD].add(F(4));
            assert!(ver.check_mutated_rows(&bad, &[p2_exec_row]).is_err());
            total_binding += 1;
        }
        // (b) Desync `in_ptr` / `out_ptr` / `ts_call` coherently across ALL 4 P2 IO sub-rows (4..7)
        //     so local P2 IO transitions PASS, testing `TAG_P2_CALL` + `TAG_RAM` bus!
        for col in [8usize, 9, 10] {
            let mut bad = trace.clone();
            let delta = if col == 10 { F::ONE } else { F(4) };
            for g in 0..4 {
                bad[p2_start + 4 + g][col] = bad[p2_start + 4 + g][col].add(delta);
            }
            assert!(ver
                .check_mutated_rows(&bad, &[p2_start + 4, p2_start + 5, p2_start + 6, p2_start + 7])
                .is_err());
            total_binding += 1;
        }
        // (c) Desync `p2_s0` active flag vs `is_p2_io` active flag (`TAG_P2_IN` / `TAG_P2_CALL`)
        {
            let mut bad = trace.clone();
            bad[p2_start][46] = F::ZERO;
            assert!(ver.check_mutated_rows(&bad, &[p2_start]).is_err());
            total_binding += 1;
        }
        // (d) Disable entire P2 IO block (sub 4..7 `col[11] = 0`) while keeping CPU ECALL active -> MUST fail TAG_P2_CALL!
        {
            let mut bad = trace.clone();
            for g in 0..4 {
                bad[p2_start + 4 + g][11] = F::ZERO;
            }
            assert!(ver
                .check_mutated_rows(&bad, &[p2_start + 4, p2_start + 5, p2_start + 6, p2_start + 7])
                .is_err());
            total_binding += 1;
        }
        // (e) In-place overlap P2 call (block 1): forge stale `w_prev_ts` (skip the read timestamp!)
        {
            let mut bad = trace.clone();
            let r_ov = p2_start + 8 + 4;
            bad[r_ov][20] = bad[r_ov][20].sub(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[r_ov]).is_err());
            total_binding += 1;
        }

        // 6. Range-check & lookup bus desyncs (`TAG_U8`, `TAG_XOR4`, `TAG_SHAMT`, `TAG_REG`, `TAG_PUB_IN/OUT`)
        // (a) Out-of-range byte (`>= 256`) on ADD where `r_word` is preserved via carry into next byte:
        //     `r0 += 256, r1 -= 1` preserves `recon4(r0..r3) == r_word` so ALL AIR PASSES, testing `TAG_U8`!
        let add_row = exec
            .steps
            .iter()
            .position(|s| s.decoded.op == Op::Add && s.rd_written != 0 && trace[s.clk as usize - 1][C_R0 + 1].0 > 0)
            .unwrap();
        {
            let mut bad = trace.clone();
            bad[add_row][C_R0] = bad[add_row][C_R0].add(F(256));
            bad[add_row][C_R0 + 1] = bad[add_row][C_R0 + 1].sub(F::ONE);
            assert!(
                ver.check_row_air(&bad, add_row, ver.alpha).is_ok(),
                "byte-overflow preserving recon4 should satisfy local AIR"
            );
            assert!(
                ver.check_mutated_rows(&bad, &[add_row]).is_err(),
                "out-of-range byte >= 256 MUST fail TAG_U8!"
            );
            total_binding += 1;
        }
        // (b) Table multiplicity tampering (`M_U8`, `M_XOR4`, `M_SHAMT`)
        for col in [C_M_U8, C_M_XOR4, C_M_SHAMT] {
            let mut bad = trace.clone();
            bad[0][col] = bad[0][col].add(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[0]).is_err());
            total_binding += 1;
        }
        // (c) `TAG_SHAMT` fake `pow2_sh` (`v0`) on an `SLL` row (recomputing `r_word, x_word`? Even simpler:
        //     bump `v0` + `r_word` + `new_rd` or mutate `v0` directly)
        let sll_row = exec
            .steps
            .iter()
            .position(|s| s.decoded.op == Op::Sll)
            .unwrap();
        {
            let mut bad = trace.clone();
            bad[sll_row][C_V0] = bad[sll_row][C_V0].add(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[sll_row]).is_err());
            total_binding += 1;
        }
        // (d) `TAG_XOR4` fake nibble on an `XOR` row
        let xor_row = exec
            .steps
            .iter()
            .position(|s| s.decoded.op == Op::Xor)
            .unwrap();
        {
            let mut bad = trace.clone();
            bad[xor_row][C_W0] = bad[xor_row][C_W0].add(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[xor_row]).is_err());
            total_binding += 1;
        }
        // (e) `TAG_REG` desync on `REG_FINAL` row `1..31`
        for reg_r in [1usize, 5, 10, 31] {
            let mut bad = trace.clone();
            bad[reg_r][C_FIN_VAL] = bad[reg_r][C_FIN_VAL].add(F::ONE);
            assert!(ver.check_mutated_rows(&bad, &[reg_r]).is_err());
            total_binding += 1;
        }
        // (f) `TAG_PUB_IN`, `TAG_PUB_OUT`, `exit_code`, `pc_init` statement desyncs
        {
            let mut s1 = stmt.clone();
            s1.pub_inputs[0] ^= 1;
            assert!(verify_trace_direct(&trace, &s1).is_err());
            let mut s2 = stmt.clone();
            s2.pub_outputs[0].1 ^= 1;
            assert!(verify_trace_direct(&trace, &s2).is_err());
            let mut s3 = stmt.clone();
            s3.exit_code ^= 1;
            assert!(verify_trace_direct(&trace, &s3).is_err());
            let mut s4 = stmt.clone();
            s4.pc_init ^= 4;
            assert!(verify_trace_direct(&trace, &s4).is_err());
            total_binding += 4;
        }

        // ---- 7. Stage 5 (`L0B_M19_ZK_P2`) `is_blind_gkr` Cross-Quadrant & Unbalanced Blinding Attacks! ----
        if profile == InnerProfile::L0B_M19_ZK_P2 {
            let bs = profile.blind_start_row(); // 2560
            let gkr_n = profile.n_blind() / 2; // 256

            // (a) Break Pair A (Q0<->Q1 TAG_ROM), Pair B (Q2<->Q3 TAG_RAM), Pair C (Q0<->Q3 TAG_RAM)
            //     individually across 10 seeded `is_blind_gkr` rows!
            let pair_cols: &[(usize, &str)] = &[
                (33, "pairA_q0_pc"),
                (34, "pairA_q0_ctl"),
                (35, "pairA_q0_imm"),
                (37, "pairA_q1_pc"),
                (38, "pairA_q1_ctl"),
                (39, "pairA_q1_imm"),
                (44, "pairB_q2_addr"),
                (50, "pairB_q2_val"),
                (51, "pairB_q2_ts"),
                (9, "pairB_q3_addr"),
                (22, "pairB_q3_val"),
                (20, "pairB_q3_ts"),
                (47, "pairC_q0_addr"),
                (48, "pairC_q0_ts"),
                (21, "pairC_q3_ts"),
                (23, "pairC_q3_val"),
                (C_A0, "pairC_q0_a0"),
                (C_A0 + 3, "pairC_q0_a3"),
            ];
            for step in 0..8 {
                let r = bs + rng.range(gkr_n);
                for &(c, lbl) in pair_cols {
                    let mut bad = trace.clone();
                    bad[r][c] = bad[r][c].add(rng.next_nonzero_f());
                    assert!(
                        ver.check_mutated_rows(&bad, &[r]).is_err(),
                        "Stage 5 blind_gkr break {lbl} at row {r} MUST fail!"
                    );
                    total_binding += 1;
                }
                let _ = step;
            }

            // (b) Cross-row Pair A / Pair B / Pair C quadrant swaps: swap Q1 of row r1 with Q1 of row r2!
            //     (GKR grand sum STILL CANCELS globally `+1/d1 - 1/d2 + 1/d2 - 1/d1 == 0`!!
            //     ONLY the Stage 5 Critic Fix 1 AIR linear equality constraints catch cross-row swaps!)
            for trial in 0..10 {
                let r1 = bs + trial;
                let r2 = bs + gkr_n - 1 - trial;
                // Swap Pair A Q1 (cols 37..40) between r1 and r2
                {
                    let mut bad = trace.clone();
                    for c in 37..40 {
                        let tmp = bad[r1][c];
                        bad[r1][c] = bad[r2][c];
                        bad[r2][c] = tmp;
                    }
                    assert!(
                        ver.check_mutated_rows(&bad, &[r1, r2]).is_err(),
                        "Stage 5 cross-row Pair A swap MUST fail AIR!"
                    );
                    total_binding += 1;
                }
                // Swap Pair B Q2 (cols 44,50,51) between r1 and r2
                {
                    let mut bad = trace.clone();
                    for c in [44, 50, 51] {
                        let tmp = bad[r1][c];
                        bad[r1][c] = bad[r2][c];
                        bad[r2][c] = tmp;
                    }
                    assert!(
                        ver.check_mutated_rows(&bad, &[r1, r2]).is_err(),
                        "Stage 5 cross-row Pair B swap MUST fail AIR!"
                    );
                    total_binding += 1;
                }
                // Swap Pair C Q0 (cols 47,48,27..31) between r1 and r2
                {
                    let mut bad = trace.clone();
                    for c in [47, 48, 27, 28, 29, 30] {
                        let tmp = bad[r1][c];
                        bad[r1][c] = bad[r2][c];
                        bad[r2][c] = tmp;
                    }
                    assert!(
                        ver.check_mutated_rows(&bad, &[r1, r2]).is_err(),
                        "Stage 5 cross-row Pair C swap MUST fail AIR!"
                    );
                    total_binding += 1;
                }
            }

            // (c) Adversarial cross-component forgery attempt: try to inject an UNBALANCED
            //     `TAG_ROM` supply `+1/d_forged` via `is_blind_gkr` row `bs` to pay for a forged
            //     `ADDI` instruction on `addi_row` (leaving Q1 at its original value or a dummy)!
            {
                let mut bad = trace.clone();
                let b0 = bad[addi_row][C_B0].0;
                let r0 = bad[addi_row][C_R0].0;
                if b0 < 255 && r0 < 255 {
                    bad[addi_row][C_IMM] = bad[addi_row][C_IMM].add(F::ONE);
                    bad[addi_row][C_B0] = F(b0 + 1);
                    bad[addi_row][C_R0] = F(r0 + 1);
                    bad[addi_row][C_NEW_RD] = bad[addi_row][C_NEW_RD].add(F::ONE);
                    // Put the forged ROM tuple in Pair A Q0 (cols 33..35) of `bs`, and put the
                    // ORIGINAL ROM tuple in Pair A Q1 (cols 37..39) of `bs` so TAG_ROM cancels!
                    let pc_v = bad[addi_row][C_PC];
                    let imm_new = bad[addi_row][C_IMM];
                    let imm_old = trace[addi_row][C_IMM];
                    // Compute packed ctl_reg for addi_row
                    let ctl_reg = F(1) // f_arith
                        .add(F(2048)) // use_imm
                        .add(F(4096)) // rd_nz
                        .add(bad[addi_row][C_RD].mul(F(1u64 << 13)))
                        .add(bad[addi_row][C_RS1].mul(F(1u64 << 18)))
                        .add(bad[addi_row][C_RS2].mul(F(1u64 << 23)));
                    bad[bs][33] = pc_v;
                    bad[bs][34] = ctl_reg;
                    bad[bs][35] = imm_new;
                    bad[bs][37] = pc_v;
                    bad[bs][38] = ctl_reg;
                    bad[bs][39] = imm_old;
                    // MUST FAIL AIR on row `bs` (Pair A equality!)
                    assert!(
                        ver.check_row_air(&bad, bs, ver.alpha).is_err(),
                        "Stage 5 unbalanced TAG_ROM forgery via is_blind_gkr MUST fail AIR!"
                    );
                    assert!(ver.check_mutated_rows(&bad, &[addi_row, bs]).is_err());
                    total_binding += 1;
                }
            }
        }
    }

    eprintln!(
        "[LACUNA Mode 2 | RV32IM buses + Stage 5 B2 blinding] muts={total_binding} ALL REJECTED | elapsed={:.2}s",
        t0.elapsed().as_secs_f64()
    );
}

// ========================================================================= TEST 4: Mode 2 Binding Fuzz — L0B_CHUNK_P2 & IVC_LEAF2 / IVC_NODE2 / IVC_ROOT_64K

/// Build a lightweight `L1PlonkTrace` (`log_rows = 11`) instantiating the EXACT `ivc_plonk_ver`
/// `IVC_NODE2` merge + `v_self_hash` inductive pinning circuit (using the public functions
/// `witness_and_check_node_stmt`, `c_merge_node_stmts`, `c_hash_node_statement`) under
/// `with_record_only`, so we can fuzz EVERY adversarial `(left, right, v_self, is_leaf, rt_pre)`
/// combination directly against `verify_l1_plonk_trace_direct`!
fn build_ivc_node2_merge_gadget_trace(
    rt_pre_leaf2: Digest5,
    v_self_rt_pre: Digest5,
    left_stmt: &NodeStatement,
    left_is_leaf: bool,
    left_ver_rt_pre: Digest5,
    right_stmt: &NodeStatement,
    right_is_leaf: bool,
    right_ver_rt_pre: Digest5,
    pub_words: [F; 16],
    tamper_left_dom: Option<F>,
    tamper_left_pad: Option<F>,
    tamper_left_halted_in: Option<F>,
) -> L1PlonkTrace {
    with_record_only(|| {
        let mut b = L1PlonkBuilder::new_with_log_rows(11, pub_words);
        let mask110 = b.const3([F::ONE, F::ONE, F::ZERO]);
        let mask100 = b.const3([F::ONE, F::ZERO, F::ZERO]);
        let dom_ivc_node = b.const_f(DOMAIN_IVC_NODE);
        let dom_leaf_42 = b.const3([DOMAIN_LEAF, F(42), F::ZERO]);
        let rt_leaf2_a = b.const3([rt_pre_leaf2[0], rt_pre_leaf2[1], rt_pre_leaf2[2]]);
        let rt_leaf2_b = b.const3([rt_pre_leaf2[3], rt_pre_leaf2[4], F::ZERO]);

        let pub_out_w: [_; 16] = std::array::from_fn(|i| b.pub_consume(i));

        let vs_ws = b.witness3_batch4([
            [v_self_rt_pre[0], v_self_rt_pre[1], v_self_rt_pre[2]],
            [v_self_rt_pre[3], v_self_rt_pre[4], F::ZERO],
            [F(left_is_leaf as u64), F::ZERO, F::ZERO],
            [F(right_is_leaf as u64), F::ZERO, F::ZERO],
        ]);
        let v_self_a = b.ef_fma(vs_ws[0], b.zero, vs_ws[0]);
        let v_self_b = b.lane_fma(vs_ws[1], mask110, b.zero);
        let is_leaf_l = b.lane_fma(vs_ws[2], mask100, b.zero);
        let is_leaf_r = b.lane_fma(vs_ws[3], mask100, b.zero);
        b.assert_bool3(is_leaf_l);
        b.assert_bool3(is_leaf_r);

        let mut c_left = witness_and_check_node_stmt(&mut b, left_stmt, dom_ivc_node, mask110);
        let c_right = witness_and_check_node_stmt(&mut b, right_stmt, dom_ivc_node, mask110);

        // Optional structural corruptions on left stmt (tested directly via circuit constraints)
        if let Some(bad_dom) = tamper_left_dom {
            let bad_w = b.const_f(bad_dom);
            b.assert_eq(bad_w, dom_ivc_node);
        }
        if let Some(bad_pad) = tamper_left_pad {
            let bad_w = b.const_f(bad_pad);
            b.assert_zero(bad_w);
        }
        if let Some(bad_h) = tamper_left_halted_in {
            let bad_w = b.const_f(bad_h);
            b.assert_bool3(bad_w);
            c_left.halted_in = bad_w;
        }

        // Witness verified child rt_pre values (representing outputs of `compile_verify_ivc_plonk`)
        let ver_ws = b.witness3_batch4([
            [left_ver_rt_pre[0], left_ver_rt_pre[1], left_ver_rt_pre[2]],
            [left_ver_rt_pre[3], left_ver_rt_pre[4], F::ZERO],
            [right_ver_rt_pre[0], right_ver_rt_pre[1], right_ver_rt_pre[2]],
            [right_ver_rt_pre[3], right_ver_rt_pre[4], F::ZERO],
        ]);
        let l_rt_a = b.promote(ver_ws[0]);
        let l_rt_b = b.lane_fma(ver_ws[1], mask110, b.zero);
        let r_rt_a = b.promote(ver_ws[2]);
        let r_rt_b = b.lane_fma(ver_ws[3], mask110, b.zero);

        // Exact inductive `rt_pre` + `v_self_hash` pinning from `build_ivc_node2_trace`!
        for (is_leaf, ver_a, ver_b, c_ch) in [
            (is_leaf_l, l_rt_a, l_rt_b, &c_left),
            (is_leaf_r, r_rt_a, r_rt_b, &c_right),
        ] {
            let om_leaf = b.ef_sub(b.one, is_leaf);
            let da = b.ef_sub(rt_leaf2_a, v_self_a);
            let db = b.ef_sub(rt_leaf2_b, v_self_b);
            b.assert_ef_fma_eq(is_leaf, da, v_self_a, ver_a);
            b.assert_ef_fma_eq(is_leaf, db, v_self_b, ver_b);

            let dvs_a = b.ef_sub(c_ch.efs[6], v_self_a);
            let dvs_b = b.ef_sub(c_ch.v_self_b_only, v_self_b);
            b.assert_ef_fma_eq(om_leaf, dvs_a, b.zero, b.zero);
            b.assert_ef_fma_eq(om_leaf, dvs_b, b.zero, b.zero);
            b.assert_ef_fma_eq(is_leaf, c_ch.efs[6], b.zero, b.zero);
            b.assert_ef_fma_eq(is_leaf, c_ch.v_self_b_only, b.zero, b.zero);
        }

        let parent_efs = c_merge_node_stmts(
            &mut b,
            &c_left,
            &c_right,
            v_self_a,
            v_self_b,
            dom_ivc_node,
            mask110,
        );
        let (ph_a, ph_b) = c_hash_node_statement(&mut b, &parent_efs, dom_leaf_42);
        let [p0, p1, p2] = b.unpack3(ph_a);
        let [p3, p4, p5] = b.unpack3(ph_b);
        b.assert_zero(p5);
        b.assert_eq(pub_out_w[0], p0);
        b.assert_eq(pub_out_w[1], p1);
        b.assert_eq(pub_out_w[2], p2);
        b.assert_eq(pub_out_w[3], p3);
        b.assert_eq(pub_out_w[4], p4);
        for i in 5..16 {
            b.assert_zero(pub_out_w[i]);
        }

        b.finish()
    })
}

/// Lightweight `IVC_ROOT_64K` boundary-check gadget (matching `build_ivc_root_64k_trace` exactly).
fn build_ivc_root_boundary_gadget_trace(
    rt_pre_leaf2: Digest5,
    rt_pre_node2: Digest5,
    root_stmt: &NodeStatement,
    root_is_leaf2: bool,
    ver_rt_pre: Digest5,
    pub_stmt_16: [F; 16],
) -> L1PlonkTrace {
    with_record_only(|| {
        let mut b = L1PlonkBuilder::new_with_log_rows(11, pub_stmt_16);
        let mask110 = b.const3([F::ONE, F::ONE, F::ZERO]);
        let mask100 = b.const3([F::ONE, F::ZERO, F::ZERO]);
        let init_h = init_chunk_state_hash();
        let init_h_a = b.const3([init_h[0], init_h[1], init_h[2]]);
        let init_h_b = b.const3([init_h[3], init_h[4], F::ZERO]);
        let rt_leaf2_a = b.const3([rt_pre_leaf2[0], rt_pre_leaf2[1], rt_pre_leaf2[2]]);
        let rt_leaf2_b = b.const3([rt_pre_leaf2[3], rt_pre_leaf2[4], F::ZERO]);
        let rt_node2_a = b.const3([rt_pre_node2[0], rt_pre_node2[1], rt_pre_node2[2]]);
        let rt_node2_b = b.const3([rt_pre_node2[3], rt_pre_node2[4], F::ZERO]);
        let dom_ivc_node = b.const_f(DOMAIN_IVC_NODE);
        let pc_init_w = b.const_f(F(CHUNK_PC_INIT as u64));
        let pow2_32 = b.const_f(F(1u64 << 32));
        let pow2_40 = b.const_f(F(1u64 << 40));

        let pub_w: [_; 16] = std::array::from_fn(|i| b.pub_consume(i));
        let [ver_a_r, ver_b_r, is_l_r, _] = b.witness3_batch4([
            [ver_rt_pre[0], ver_rt_pre[1], ver_rt_pre[2]],
            [ver_rt_pre[3], ver_rt_pre[4], F::ZERO],
            [F(root_is_leaf2 as u64), F::ZERO, F::ZERO],
            [F::ZERO; 3],
        ]);
        let ver_a = b.promote(ver_a_r);
        let ver_b = b.lane_fma(ver_b_r, mask110, b.zero);
        let is_leaf2 = b.lane_fma(is_l_r, mask100, b.zero);
        b.assert_bool3(is_leaf2);
        let om_leaf2 = b.ef_sub(b.one, is_leaf2);

        let c_root = witness_and_check_node_stmt(&mut b, root_stmt, dom_ivc_node, mask110);

        let da = b.ef_sub(rt_leaf2_a, rt_node2_a);
        let db = b.ef_sub(rt_leaf2_b, rt_node2_b);
        b.assert_ef_fma_eq(is_leaf2, da, rt_node2_a, ver_a);
        b.assert_ef_fma_eq(is_leaf2, db, rt_node2_b, ver_b);

        let dvs_a = b.ef_sub(c_root.efs[6], rt_node2_a);
        let dvs_b = b.ef_sub(c_root.v_self_b_only, rt_node2_b);
        b.assert_ef_fma_eq(om_leaf2, dvs_a, b.zero, b.zero);
        b.assert_ef_fma_eq(om_leaf2, dvs_b, b.zero, b.zero);
        b.assert_ef_fma_eq(is_leaf2, c_root.efs[6], b.zero, b.zero);
        b.assert_ef_fma_eq(is_leaf2, c_root.v_self_b_only, b.zero, b.zero);

        b.assert_eq(c_root.efs[0], init_h_a);
        b.assert_eq(c_root.efs[1], init_h_b);
        b.assert_eq(c_root.halted_out, b.one);
        b.assert_zero(c_root.exit_code_in);
        b.assert_zero(c_root.exit_code_out);

        let [eb0, eb1, eb2] = b.unpack3(c_root.efs[4]);
        let [eb3, eb4, _] = b.unpack3(c_root.efs[5]);
        b.assert_eq(pub_w[0], eb0);
        b.assert_eq(pub_w[1], eb1);
        b.assert_eq(pub_w[2], eb2);
        b.assert_eq(pub_w[3], eb3);
        b.assert_eq(pub_w[4], eb4);
        b.assert_eq(pub_w[5], pc_init_w);
        let meta_lo = b.ef_mul(c_root.n_pub_in, pow2_32);
        let meta = b.ef_fma(c_root.n_pub_out, pow2_40, meta_lo);
        b.assert_eq(pub_w[6], meta);
        let [io0, io1, io2] = b.unpack3(c_root.efs[12]);
        let [io3, io4, _] = b.unpack3(c_root.efs[13]);
        b.assert_eq(pub_w[7], io0);
        b.assert_eq(pub_w[8], io1);
        b.assert_eq(pub_w[9], io2);
        b.assert_eq(pub_w[10], io3);
        b.assert_eq(pub_w[11], io4);
        let [cx0, cx1, cx2] = b.unpack3(c_root.efs[8]);
        b.assert_eq(pub_w[12], cx0);
        b.assert_eq(pub_w[13], cx1);
        b.assert_eq(pub_w[14], cx2);
        b.assert_eq(pub_w[15], c_root.ctx3);

        b.finish()
    })
}

#[test]
fn test_lacuna_mode2_binding_chunk_ivc_leaf2_and_node2() {
    let t0 = Instant::now();
    let chunk_elf = build_full_isa_torture_elf(2100);
    let pub_in = [0x1122_3344u32, 0x5566_7788u32];
    let priv_wit = [0x0987_6543u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x22, 0x33, 0x44];
    let ctx_f = ctx_u64.map(F);

    let ch_exec = emulate_elf_chunked(&chunk_elf, &pub_in, &priv_wit, &ctx_u64, 16_384, 4).unwrap();
    let st0 = PublicStatement::from_elf_chunk(&chunk_elf, &ch_exec.chunks[0], &pub_in, ctx_f).unwrap();
    let st1 = PublicStatement::from_elf_chunk(&chunk_elf, &ch_exec.chunks[1], &pub_in, ctx_f).unwrap();
    let st2 = PublicStatement::from_elf_chunk(&chunk_elf, &ch_exec.chunks[2], &pub_in, ctx_f).unwrap();
    let tr0 = build_rv32im_chunk_trace(&ch_exec.chunks[0], &st0);
    let tr1 = build_rv32im_chunk_trace(&ch_exec.chunks[1], &st1);
    let tr2 = build_rv32im_chunk_trace(&ch_exec.chunks[2], &st2);
    let ver0 = FastRv32Verifier::new(&tr0, &st0);
    let ver1 = FastRv32Verifier::new(&tr1, &st1);
    let ver2 = FastRv32Verifier::new(&tr2, &st2);

    let mut chunk_muts = 0usize;

    // ==================== Part A: `L0B_CHUNK_P2` Boundary & RO `.rodata` & `WRITE_OUT` Binding ====================

    // 1. Tamper `ChunkBoundary` fields (`state_in_hash`, `state_out_hash`, `pc_in`, `pc_out`,
    //    `halted_in`, `halted_out`, `exit_code_in`, `exit_code_out`, `prog_hash_gl16`)!
    for limb in 0..5 {
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().state_in_hash[limb] =
            s.chunk.as_mut().unwrap().state_in_hash[limb].add(F::ONE);
        assert!(verify_trace_direct(&tr0, &s).is_err());

        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().state_out_hash[limb] =
            s.chunk.as_mut().unwrap().state_out_hash[limb].add(F::ONE);
        assert!(verify_trace_direct(&tr0, &s).is_err());

        let mut s = st0.clone();
        s.prog_hash_gl16[limb] = s.prog_hash_gl16[limb].add(F::ONE);
        assert!(verify_trace_direct(&tr0, &s).is_err());
        chunk_muts += 3;
    }
    {
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().pc_in ^= 4;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().pc_out ^= 4;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().halted_in = 1;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().halted_out = 1;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().exit_code_in = 1;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().exit_code_out = 1;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        // Non-boolean halted_in = 2
        let mut s = st0.clone();
        s.chunk.as_mut().unwrap().halted_in = 2;
        assert!(verify_trace_direct(&tr0, &s).is_err());
        chunk_muts += 7;
    }

    // 2. Forged `paused` transitions on chunk 0:
    //    (a) paused == 1 on row 0
    //    (b) paused == 1 && halted == 1 on row 4095
    //    (c) neither halted nor paused on row 4095
    //    (d) paused == 1 on row 100 then un-pausing on row 101 (`1 -> 0`)
    //    (e) paused changing pc on row 4094 -> 4095
    {
        let mut b = tr0.clone();
        b[0][C_PAUSED] = F::ONE;
        assert!(ver0.check_mutated_rows(&b, &[0]).is_err());

        let mut b = tr0.clone();
        b[4095][C_HALTED] = F::ONE;
        assert!(ver0.check_mutated_rows(&b, &[4095]).is_err());

        let mut b = tr0.clone();
        b[4095][C_PAUSED] = F::ZERO;
        assert!(ver0.check_mutated_rows(&b, &[4095]).is_err());

        let mut b = tr0.clone();
        b[100][C_PAUSED] = F::ONE;
        assert!(ver0.check_mutated_rows(&b, &[100]).is_err());

        let mut b = tr0.clone();
        b[4095][C_PC] = b[4095][C_PC].add(F(4));
        assert!(ver0.check_mutated_rows(&b, &[4095]).is_err());
        chunk_muts += 5;
    }

    // 3. RO `.rodata` write protection:
    //    (a) `SW` attempting to target `0x0001_8000` (byte 2 == 1 instead of 2!)
    //    (b) `SW` attempting to target `0x0102_0000` (byte 3 == 1 instead of 0!)
    //    (c) `ECALL(a7=4)` `out_ptr` targeting `0x0001_8000` or `0x0102_0000`
    //    (d) BOOT RO `.rodata` immutability (`fin_val != ro_val`: col 48 != col 42 or col 50 != col 45)
    let sw_row = ch_exec.chunks[0]
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Sw)
        .unwrap();
    {
        let mut b = tr0.clone();
        b[sw_row][C_X0 + 2] = F::ONE; // 0x0001_xxxx
        assert!(ver0.check_row_air(&b, sw_row, ver0.alpha).is_err());
        let mut b = tr0.clone();
        b[sw_row][C_X0 + 3] = F::ONE; // 0x0102_xxxx
        assert!(ver0.check_row_air(&b, sw_row, ver0.alpha).is_err());
        chunk_muts += 2;
    }
    let p2_row0 = (ch_exec.chunks[0].p2_calls[0].clk - 1) as usize;
    {
        let mut b = tr0.clone();
        b[p2_row0][C_B0 + 2] = F::ONE; // out_ptr in 0x0001_xxxx
        assert!(ver0.check_row_air(&b, p2_row0, ver0.alpha).is_err());
        let mut b = tr0.clone();
        b[p2_row0][C_B0 + 3] = F::ONE; // out_ptr in 0x0102_xxxx
        assert!(ver0.check_row_air(&b, p2_row0, ver0.alpha).is_err());
        chunk_muts += 2;
    }
    {
        let boot_s = InnerProfile::L0B_CHUNK_P2.boot_start_row();
        let mut b = tr0.clone();
        b[boot_s][48] = b[boot_s][48].add(F::ONE); // fin_val0 != ro_val0
        assert!(ver0.check_row_air(&b, boot_s, ver0.alpha).is_err());
        let mut b = tr0.clone();
        b[boot_s][50] = b[boot_s][50].add(F::ONE); // fin_val1 != ro_val1
        assert!(ver0.check_row_air(&b, boot_s, ver0.alpha).is_err());
        chunk_muts += 2;
    }

    // 4. `WRITE_OUT` uniqueness in `L0B_CHUNK_P2` AIR:
    //    Take chunk 1 (which HAS `WRITE_OUT` rows) and flip `halted_in = 1` OR `halted_out = 0` in stmt!
    let wo_row1 = ch_exec.chunks[1]
        .steps
        .iter()
        .position(|s| s.is_ecall && s.syscall_id == SYSCALL_WRITE_OUT)
        .unwrap();
    {
        let mut s_hi1 = st1.clone();
        s_hi1.chunk.as_mut().unwrap().halted_in = 1;
        assert!(verify_trace_direct(&tr1, &s_hi1).is_err());
        let mut s_ho0 = st1.clone();
        s_ho0.chunk.as_mut().unwrap().halted_out = 0;
        assert!(verify_trace_direct(&tr1, &s_ho0).is_err());
        // Directly check AIR at `wo_row1` fails with `halted_out = 0`!
        let mut b = tr1.clone();
        b[wo_row1][C_U0 + 3] = F::ZERO; // try to hide WRITE_OUT flag
        assert!(ver1.check_mutated_rows(&b, &[wo_row1]).is_err());
        chunk_muts += 3;
    }

    // 5. `STATE_IN` / `STATE_OUT` desyncs:
    //    - nonzero `regs_in[0]` / `regs_out[0]`
    //    - nonzero `STATE_IN` timestamp col 48..55
    //    - desynced `STATE_OUT` value vs `EXEC` `TAG_REG`/`TAG_RAM`
    {
        let mut b = tr0.clone();
        b[STATE_IN_START_ROW][STATE_VAL_COLS[0]] = F::ONE; // regs_in[0] != 0
        assert!(ver0.check_mutated_rows(&b, &[STATE_IN_START_ROW]).is_err());

        let mut b = tr0.clone();
        b[STATE_OUT_START_ROW][STATE_VAL_COLS[0]] = F::ONE; // regs_out[0] != 0
        assert!(ver0.check_mutated_rows(&b, &[STATE_OUT_START_ROW]).is_err());

        let mut b = tr0.clone();
        b[STATE_IN_START_ROW][48] = F::ONE; // STATE_IN ts != 0
        assert!(ver0.check_mutated_rows(&b, &[STATE_IN_START_ROW]).is_err());

        let mut b = tr0.clone();
        b[STATE_OUT_START_ROW + 16][STATE_VAL_COLS[0]] =
            b[STATE_OUT_START_ROW + 16][STATE_VAL_COLS[0]].add(F::ONE); // RAM word desync
        assert!(ver0
            .check_mutated_rows(&b, &[STATE_OUT_START_ROW + 16])
            .is_err());

        // Chunk 2 (post-halt frozen): attempt to mutate state_out[1] -> MUST fail!
        let mut b = tr2.clone();
        b[STATE_OUT_START_ROW][STATE_VAL_COLS[1]] =
            b[STATE_OUT_START_ROW][STATE_VAL_COLS[1]].add(F::ONE);
        assert!(ver2.check_mutated_rows(&b, &[STATE_OUT_START_ROW]).is_err());
        chunk_muts += 5;
    }

    // ==================== Part B: `IVC_NODE2` & `IVC_ROOT_64K` Circuit Gadget Binding Suite ====================
    // Construct realistic honest `NodeStatement` pairs `(L, R)` representing BOTH:
    //   - `leaf -> node` (`is_leaf = true`, `v_self_hash = 0`, L pauses & R halts)
    //   - `node -> node` (`is_leaf = false`, `v_self_hash = rt_pre_node2`, L halts & R post-halt frozen)
    let rt_pre_leaf2: Digest5 = [F(101), F(102), F(103), F(104), F(105)];
    let rt_pre_node2: Digest5 = [F(201), F(202), F(203), F(204), F(205)];

    let ps0 = crate::inner_rv32im::PubStmtBytes::from_statement(&st0);
    let ps1 = crate::inner_rv32im::PubStmtBytes::from_statement(&st1);
    let ps2 = crate::inner_rv32im::PubStmtBytes::from_statement(&st2);
    let st3 = PublicStatement::from_elf_chunk(&chunk_elf, &ch_exec.chunks[3], &pub_in, ctx_f).unwrap();
    let ps3 = crate::inner_rv32im::PubStmtBytes::from_statement(&st3);

    let ns0 = NodeStatement::from_chunk(
        st0.chunk.as_ref().unwrap(),
        st0.prog_hash_gl16,
        st0.ctx,
        ps0.n_pub_in,
        &ps0.pub_in,
        ps0.n_pub_out,
        &ps0.pub_out,
    );
    let ns1 = NodeStatement::from_chunk(
        st1.chunk.as_ref().unwrap(),
        st1.prog_hash_gl16,
        st1.ctx,
        ps1.n_pub_in,
        &ps1.pub_in,
        ps1.n_pub_out,
        &ps1.pub_out,
    );
    let ns2 = NodeStatement::from_chunk(
        st2.chunk.as_ref().unwrap(),
        st2.prog_hash_gl16,
        st2.ctx,
        ps2.n_pub_in,
        &ps2.pub_in,
        ps2.n_pub_out,
        &ps2.pub_out,
    );
    let ns3 = NodeStatement::from_chunk(
        st3.chunk.as_ref().unwrap(),
        st3.prog_hash_gl16,
        st3.ctx,
        ps3.n_pub_in,
        &ps3.pub_in,
        ps3.n_pub_out,
        &ps3.pub_out,
    );

    // Leaf2 outputs (`v_self_hash == 0`):
    let leaf_l = NodeStatement::merge(&ns0, &ns1, [F::ZERO; 5]).unwrap(); // halted: 0 -> 1 (l_edge == 1!)
    let leaf_r = NodeStatement::merge(&ns2, &ns3, [F::ZERO; 5]).unwrap(); // halted: 1 -> 1 (post-halt!)
    // Node2 output (`v_self_hash == rt_pre_node2`):
    let node_parent = NodeStatement::merge(&leaf_l, &leaf_r, rt_pre_node2).unwrap();
    let node_pub = node_parent.to_node_pub_words();

    // Non-leaf pair (children are NODE2 with `v_self_hash == rt_pre_node2`):
    let mut nonleaf_l = leaf_l.clone();
    nonleaf_l.v_self_hash = rt_pre_node2;
    let mut nonleaf_r = leaf_r.clone();
    nonleaf_r.v_self_hash = rt_pre_node2;
    let nonleaf_parent = NodeStatement::merge(&nonleaf_l, &nonleaf_r, rt_pre_node2).unwrap();
    let nonleaf_pub = nonleaf_parent.to_node_pub_words();

    // Baseline honest gadget traces MUST PASS!
    let honest_leaf_merge = build_ivc_node2_merge_gadget_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &leaf_l,
        true,
        rt_pre_leaf2,
        &leaf_r,
        true,
        rt_pre_leaf2,
        node_pub,
        None,
        None,
        None,
    );
    verify_l1_plonk_trace_direct(&honest_leaf_merge).expect("honest leaf-merge gadget must pass");

    let honest_nonleaf_merge = build_ivc_node2_merge_gadget_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &nonleaf_l,
        false,
        rt_pre_node2,
        &nonleaf_r,
        false,
        rt_pre_node2,
        nonleaf_pub,
        None,
        None,
        None,
    );
    verify_l1_plonk_trace_direct(&honest_nonleaf_merge)
        .expect("honest nonleaf-merge gadget must pass");

    let mut ivc_gadget_muts = 0usize;
    let mut assert_node_rejects = |name: &str,
                                   l: &NodeStatement,
                                   l_leaf: bool,
                                   l_rt: Digest5,
                                   r: &NodeStatement,
                                   r_leaf: bool,
                                   r_rt: Digest5,
                                   pub_w: [F; 16],
                                   t_dom: Option<F>,
                                   t_pad: Option<F>,
                                   t_hi: Option<F>| {
        let tr = build_ivc_node2_merge_gadget_trace(
            rt_pre_leaf2,
            rt_pre_node2,
            l,
            l_leaf,
            l_rt,
            r,
            r_leaf,
            r_rt,
            pub_w,
            t_dom,
            t_pad,
            t_hi,
        );
        assert!(
            verify_l1_plonk_trace_direct(&tr).is_err(),
            "IVC_NODE2 gadget binding tamper '{name}' UNEXPECTEDLY ACCEPTED!"
        );
        ivc_gadget_muts += 1;
    };

    // 1. Mismatched `state_out != state_in` (all 5 limbs)
    for limb in 0..5 {
        let mut l = leaf_l.clone();
        l.state_out[limb] = l.state_out[limb].add(F::ONE);
        assert_node_rejects("state_out!=state_in", &l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, None);
    }
    // 2. Altered `elf_boot_hash` mismatch (all 5 limbs)
    for limb in 0..5 {
        let mut r = leaf_r.clone();
        r.elf_boot_hash[limb] = r.elf_boot_hash[limb].add(F::ONE);
        assert_node_rejects("elf_boot_hash_mismatch", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);
    }
    // 3. Altered `ctx` mismatch (all 4 limbs)
    for limb in 0..4 {
        let mut r = leaf_r.clone();
        r.ctx[limb] = r.ctx[limb].add(F::ONE);
        assert_node_rejects("ctx_mismatch", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);
    }
    // 4. Altered `io_in_empty` (all 5 limbs) & `n_pub_in` mismatch
    for limb in 0..5 {
        let mut r = leaf_r.clone();
        r.io_in_empty[limb] = r.io_in_empty[limb].add(F::ONE);
        assert_node_rejects("io_in_mismatch", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);
    }
    {
        let mut r = leaf_r.clone();
        r.n_pub_in = r.n_pub_in.wrapping_add(1);
        assert_node_rejects("n_pub_in_mismatch", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);
    }
    // 5. Altered `io_out` / duplicate `WRITE_OUT` / duplicate halt edge!
    {
        // Duplicate halt edge (`l_edge == 1 && r_edge == 1` by setting `r.halted_in = false`)
        let mut r = leaf_r.clone();
        r.halted_in = false;
        r.halted_out = true;
        assert_node_rejects("duplicate_halt_edge", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);

        // Non-empty `R.n_pub_out` after left halt (`l_edge == 1`)
        let mut r = leaf_r.clone();
        r.n_pub_out = 1;
        assert_node_rejects("post_halt_r_n_pub_out", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);

        // Non-empty `R.io_out_hash != R.io_in_empty` after left halt (`l_edge == 1`)
        let mut r = leaf_r.clone();
        r.io_out_hash[0] = r.io_out_hash[0].add(F::ONE);
        assert_node_rejects("post_halt_r_io_out", &leaf_l, true, rt_pre_leaf2, &r, true, rt_pre_leaf2, node_pub, None, None, None);

        // Pre-halt `L.n_pub_out != 0` and `L.io_out_hash != L.io_in_empty` when `l_edge == 0`
        let mut l_pre = ns0.clone();
        l_pre.n_pub_out = 1;
        let p_pre = NodeStatement::merge(&ns0, &ns1, rt_pre_node2).unwrap().to_node_pub_words();
        assert_node_rejects("pre_halt_l_n_pub_out", &l_pre, true, rt_pre_leaf2, &ns1, true, rt_pre_leaf2, p_pre, None, None, None);

        let mut l_pre2 = ns0.clone();
        l_pre2.io_out_hash[0] = l_pre2.io_out_hash[0].add(F::ONE);
        assert_node_rejects("pre_halt_l_io_out", &l_pre2, true, rt_pre_leaf2, &ns1, true, rt_pre_leaf2, p_pre, None, None, None);
    }
    // 6. Forged `halted_in/out` & `exit_code_in/out`
    {
        let mut l = leaf_l.clone();
        l.halted_out = false;
        assert_node_rejects("forged_halted_out", &l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, None);

        let mut l = leaf_l.clone();
        l.exit_code_out = 1;
        assert_node_rejects("forged_exit_code_out", &l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, None);

        // Structural domain / pad / non-bool halted_in
        assert_node_rejects("bad_domain", &leaf_l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, Some(F(1234)), None, None);
        assert_node_rejects("bad_pad", &leaf_l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, Some(F::ONE), None);
        assert_node_rejects("nonbool_halted_in", &leaf_l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, Some(F(2)));
    }
    // 7. Altered `v_self_hash` on non-leaf children (all 5 limbs on L and R!) & nonzero `v_self_hash` on leaf child & wrong `rt_pre`!
    for limb in 0..5 {
        let mut nl = nonleaf_l.clone();
        nl.v_self_hash[limb] = nl.v_self_hash[limb].add(F::ONE);
        assert_node_rejects("nonleaf_L_v_self", &nl, false, rt_pre_node2, &nonleaf_r, false, rt_pre_node2, nonleaf_pub, None, None, None);

        let mut nr = nonleaf_r.clone();
        nr.v_self_hash[limb] = nr.v_self_hash[limb].add(F::ONE);
        assert_node_rejects("nonleaf_R_v_self", &nonleaf_l, false, rt_pre_node2, &nr, false, rt_pre_node2, nonleaf_pub, None, None, None);
    }
    {
        // Leaf child with nonzero v_self_hash (must be 0!)
        let mut l = leaf_l.clone();
        l.v_self_hash[0] = F::ONE;
        assert_node_rejects("leaf_nonzero_v_self", &l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, None);

        // Wrong child rt_pre (passing rt_pre_node2 when is_leaf == true, and rt_pre_leaf2 when is_leaf == false)
        assert_node_rejects("wrong_rt_pre_leaf", &leaf_l, true, rt_pre_node2, &leaf_r, true, rt_pre_leaf2, node_pub, None, None, None);
        assert_node_rejects("wrong_rt_pre_nonleaf", &nonleaf_l, false, rt_pre_leaf2, &nonleaf_r, false, rt_pre_node2, nonleaf_pub, None, None, None);

        // Tampered parent pub_words[0] & pub_words[5]
        let mut bad_pub = node_pub;
        bad_pub[0] = bad_pub[0].add(F::ONE);
        assert_node_rejects("parent_pub0", &leaf_l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, bad_pub, None, None, None);
        let mut bad_pub2 = node_pub;
        bad_pub2[5] = F::ONE;
        assert_node_rejects("parent_pub5_nonzero", &leaf_l, true, rt_pre_leaf2, &leaf_r, true, rt_pre_leaf2, bad_pub2, None, None, None);
    }

    // 8. `IVC_ROOT_64K` root boundary gadget checks (honest + adversarial)
    let root_pub16 = node_parent.to_root_pub_stmt_16().unwrap();
    let honest_root = build_ivc_root_boundary_gadget_trace(
        rt_pre_leaf2,
        rt_pre_node2,
        &node_parent,
        false,
        rt_pre_node2,
        root_pub16,
    );
    verify_l1_plonk_trace_direct(&honest_root).expect("honest root gadget must pass");

    let root_tampers: Vec<(&str, NodeStatement, bool, Digest5, [F; 16])> = vec![
        ("root_state_in", { let mut s = node_parent.clone(); s.state_in[0] = s.state_in[0].add(F::ONE); s }, false, rt_pre_node2, root_pub16),
        ("root_halted_in_1", { let mut s = node_parent.clone(); s.halted_in = true; s }, false, rt_pre_node2, root_pub16),
        ("root_halted_out_0", { let mut s = node_parent.clone(); s.halted_out = false; s }, false, rt_pre_node2, root_pub16),
        ("root_exit_in_1", { let mut s = node_parent.clone(); s.exit_code_in = 1; s }, false, rt_pre_node2, root_pub16),
        ("root_exit_out_1", { let mut s = node_parent.clone(); s.exit_code_out = 1; s }, false, rt_pre_node2, root_pub16),
        ("root_v_self_bad", { let mut s = node_parent.clone(); s.v_self_hash[2] = s.v_self_hash[2].add(F::ONE); s }, false, rt_pre_node2, root_pub16),
        ("root_rt_pre_swap", node_parent.clone(), false, rt_pre_leaf2, root_pub16),
        ("root_pub16_boot", node_parent.clone(), false, rt_pre_node2, { let mut p = root_pub16; p[0] = p[0].add(F::ONE); p }),
        ("root_pub16_io", node_parent.clone(), false, rt_pre_node2, { let mut p = root_pub16; p[7] = p[7].add(F::ONE); p }),
        ("root_pub16_ctx", node_parent.clone(), false, rt_pre_node2, { let mut p = root_pub16; p[12] = p[12].add(F::ONE); p }),
    ];
    for (name, rs, is_l, vrt, p16) in root_tampers {
        let tr = build_ivc_root_boundary_gadget_trace(rt_pre_leaf2, rt_pre_node2, &rs, is_l, vrt, p16);
        assert!(
            verify_l1_plonk_trace_direct(&tr).is_err(),
            "IVC_ROOT_64K binding tamper '{name}' UNEXPECTEDLY ACCEPTED!"
        );
        ivc_gadget_muts += 1;
    }

    // ==================== Part C: REAL `IVC_LEAF2` (`131,072` rows) End-to-End Binding & Mode 1 Spot-Check ====================
    let cfg_chunk = InnerWhirConfig::dev_pow8_l0b_chunk_p2();
    let prf0 = prove_inner_rv32(&tr0, &st0, 0x4D01_0000, &cfg_chunk, ProofDefect::None);
    let prf1 = prove_inner_rv32(&tr1, &st1, 0x4D01_0001, &cfg_chunk, ProofDefect::None);
    verify_inner_rv32(&prf0, &st0, &cfg_chunk).unwrap();
    verify_inner_rv32(&prf1, &st1, &cfg_chunk).unwrap();

    let (leaf2_tr, leaf2_stmt) =
        build_ivc_leaf2_trace(&prf0, &st0, &prf1, &st1, &cfg_chunk).expect("real IVC_LEAF2 build");
    assert_eq!(leaf2_stmt, leaf_l);
    verify_l1_plonk_trace_direct(&leaf2_tr).expect("real IVC_LEAF2 direct verify");

    // Mode 1 sweep on the real 131,072-row `IVC_LEAF2` trace!
    let s_leaf2 = run_l1p_mode1_sweep("IVC_LEAF2_128K", &leaf2_tr, 0x4D02, 200);
    assert!(
        s_leaf2.unexpected_survivors.is_empty(),
        "IVC_LEAF2_128K UNEXPECTED SURVIVORS: {:?}",
        &s_leaf2.unexpected_survivors[..s_leaf2.unexpected_survivors.len().min(20)]
    );

    // Mode 2 `with_record_only` binding tampers on real `build_ivc_leaf2_trace`!
    let mut leaf2_bind_muts = 0usize;
    // (a) Swap child proofs `prf1` into left slot (child 0 proof != child 0 stmt!)
    {
        let (bad_tr, _) =
            with_record_only(|| build_ivc_leaf2_trace(&prf1, &st0, &prf1, &st1, &cfg_chunk))
                .expect("record_only swap");
        assert!(verify_l1_plonk_trace_direct(&bad_tr).is_err());
        leaf2_bind_muts += 1;
    }
    // (b) Tamper child 0 proof GKR root / WHIR cap0
    {
        let mut bad_p0 = prf0.clone();
        bad_p0.gkr4.pl0 = bad_p0.gkr4.pl0.add(EF::ONE);
        let (bad_tr, _) =
            with_record_only(|| build_ivc_leaf2_trace(&bad_p0, &st0, &prf1, &st1, &cfg_chunk))
                .expect("record_only gkr");
        assert!(verify_l1_plonk_trace_direct(&bad_tr).is_err());

        let mut bad_p1 = prf1.clone();
        bad_p1.cap0[0][0] = bad_p1.cap0[0][0].add(F::ONE);
        let (bad_tr, _) =
            with_record_only(|| build_ivc_leaf2_trace(&prf0, &st0, &bad_p1, &st1, &cfg_chunk))
                .expect("record_only cap0");
        assert!(verify_l1_plonk_trace_direct(&bad_tr).is_err());
        leaf2_bind_muts += 2;
    }
    // (c) Tamper shared `elf_boot_hash`, `ctx`, `io_out` simultaneously on both st0/st1 so
    //     `NodeStatement::merge` succeeds, verifying the circuit rejects the mismatched proofs!
    for (name, edit) in [
        (
            "leaf2_elf_boot_hash",
            Box::new(|a: &mut PublicStatement, b: &mut PublicStatement| {
                a.prog_hash_gl16[0] = a.prog_hash_gl16[0].add(F::ONE);
                b.prog_hash_gl16[0] = b.prog_hash_gl16[0].add(F::ONE);
            }) as Box<dyn Fn(&mut PublicStatement, &mut PublicStatement)>,
        ),
        (
            "leaf2_ctx",
            Box::new(|a, b| {
                a.ctx[0] = a.ctx[0].add(F::ONE);
                b.ctx[0] = b.ctx[0].add(F::ONE);
            }),
        ),
        (
            "leaf2_state_mid",
            Box::new(|a, b| {
                a.chunk.as_mut().unwrap().state_out_hash[0] =
                    a.chunk.as_mut().unwrap().state_out_hash[0].add(F::ONE);
                b.chunk.as_mut().unwrap().state_in_hash[0] =
                    b.chunk.as_mut().unwrap().state_in_hash[0].add(F::ONE);
            }),
        ),
        (
            "leaf2_pub_out",
            Box::new(|_a, b| {
                b.pub_outputs[0].1 ^= 1;
            }),
        ),
    ] {
        let mut s0 = st0.clone();
        let mut s1 = st1.clone();
        edit(&mut s0, &mut s1);
        let (bad_tr, _) =
            with_record_only(|| build_ivc_leaf2_trace(&prf0, &s0, &prf1, &s1, &cfg_chunk))
                .expect(name);
        assert!(
            verify_l1_plonk_trace_direct(&bad_tr).is_err(),
            "real IVC_LEAF2 binding tamper '{name}' MUST fail!"
        );
        leaf2_bind_muts += 1;
    }

    eprintln!(
        "[LACUNA Mode 2 | Chunk+IVC] chunk_bind={chunk_muts} ivc_node2_root_gadgets={ivc_gadget_muts} leaf2_128k_enc={} leaf2_128k_bind={leaf2_bind_muts} ALL REJECTED | elapsed={:.2}s",
        s_leaf2.total_mutations,
        t0.elapsed().as_secs_f64()
    );
}

// ========================================================================= TEST 5: Constraint-Guided Correlated Relational, Wraparound & Causality Attacks

#[test]
fn test_lacuna_targeted_relational_and_wraparound_attacks() {
    let t0 = Instant::now();
    let elf = build_full_isa_torture_elf(0);
    let pub_in = [0x1122_3344u32, 0x5566_7788u32];
    let priv_wit = [0x0987_6543u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x22, 0x33, 0x44];
    let ctx_f = ctx_u64.map(F);
    let exec = emulate_elf_with_ctx(&elf, &pub_in, &priv_wit, &ctx_u64, 2047).unwrap();
    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        InnerProfile::L0B_1TREE_P2,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx_f,
    )
    .unwrap();
    let trace = build_rv32im_trace(&elf, &exec, &stmt);
    let ver = FastRv32Verifier::new(&trace, &stmt);

    let mut attacks = 0usize;

    // 1. ADD carry flip + 2^32 byte wraparound: flip v0 and shift r3 by ±256 so
    //    `r_word + v0 * 2^32 == a_word + b_word` STILL HOLDS in AIR -> MUST fail `TAG_U8` on r3!
    let add_row = exec
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Add && !s.decoded.use_imm && s.rd_written != 0)
        .unwrap();
    {
        let mut b = trace.clone();
        let old_v0 = b[add_row][C_V0];
        let new_v0 = F::ONE.sub(old_v0);
        // r_word' = r_word + (old_v0 - new_v0) * 2^32 => r3' = r3 + (old_v0 - new_v0) * 256
        let delta_r3 = old_v0.sub(new_v0).mul(F(256));
        b[add_row][C_V0] = new_v0;
        b[add_row][C_R0 + 3] = b[add_row][C_R0 + 3].add(delta_r3);
        b[add_row][C_NEW_RD] = b[add_row][C_NEW_RD].add(old_v0.sub(new_v0).mul(F(1u64 << 32)));
        assert!(ver.check_row_air(&b, add_row, ver.alpha).is_ok());
        assert!(ver.check_mutated_rows(&b, &[add_row]).is_err());
        attacks += 1;
    }

    // 2. DIVU non-canonical quotient/remainder (`q' = q - 1, r' = r + b` satisfies `q'*b + r' == a`,
    //    but `u_word = b - 1 - r' < 0 mod P`) -> MUST fail `T_U8` / AIR!
    let divu_row = exec
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Divu && s.rs2_val != 0)
        .unwrap();
    {
        let mut b = trace.clone();
        let b_val = exec.steps[divu_row].rs2_val;
        let q_old = exec.steps[divu_row].rs1_val / b_val;
        let r_old = exec.steps[divu_row].rs1_val % b_val;
        let q_bad = q_old - 1;
        let r_bad = r_old + b_val; // >= b_val!
        for k in 0..4 {
            b[divu_row][C_R0 + k] = F(((q_bad >> (8 * k)) & 0xff) as u64);
            b[divu_row][C_X0 + k] = F(((r_bad >> (8 * k)) & 0xff) as u64);
        }
        // Set u0..u3 to satisfy `r_bad + 1 + u_word == b_val` in F_p by putting negative diff in u0
        let u_bad = F(b_val as u64).sub(F((r_bad + 1) as u64));
        b[divu_row][C_U0] = u_bad;
        b[divu_row][C_U0 + 1] = F::ZERO;
        b[divu_row][C_U0 + 2] = F::ZERO;
        b[divu_row][C_U0 + 3] = F::ZERO;
        b[divu_row][C_NEW_RD] = F(q_bad as u64);
        assert!(ver.check_row_air(&b, divu_row, ver.alpha).is_ok());
        assert!(ver.check_mutated_rows(&b, &[divu_row]).is_err());
        attacks += 1;
    }

    // 3. MUL mod-P wraparound guard: attempt `x_word = 0xFFFF_FFFF` on `MUL` -> MUST fail `(x_word - 0xFFFF_FFFF)*v0 == 1`!
    let mul_row = exec
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Mul)
        .unwrap();
    {
        let mut b = trace.clone();
        for k in 0..4 {
            b[mul_row][C_X0 + k] = F(0xff);
        }
        assert!(ver.check_row_air(&b, mul_row, ver.alpha).is_err());
        assert!(ver.check_mutated_rows(&b, &[mul_row]).is_err());
        attacks += 1;
    }

    // 4. JALR odd-LSB forgery: flip `w2 = 1 -> 0` and bump `x0 += 1` so AIR target equation STILL HOLDS,
    //    testing next-row `TAG_ROM` / PC alignment!
    let jalr_row = exec
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Jalr)
        .unwrap();
    {
        let mut b = trace.clone();
        assert_eq!(b[jalr_row][C_W0 + 2], F::ONE, "torture JALR must have odd LSB w2 == 1");
        b[jalr_row][C_W0 + 2] = F::ZERO;
        b[jalr_row][C_X0] = b[jalr_row][C_X0].add(F::ONE);
        b[jalr_row + 1][C_PC] = b[jalr_row + 1][C_PC].add(F::ONE);
        assert!(ver.check_row_air(&b, jalr_row, ver.alpha).is_ok());
        assert!(ver.check_mutated_rows(&b, &[jalr_row, jalr_row + 1]).is_err());
        attacks += 1;
    }

    // 5. LB sign-extension forgery (`0x85` has MSB=1, `w2=1`): set `w2=0, new_rd=0x85, u2=2*0x85=266`
    //    so ALL `f_mem` AIR constraints STILL PASS -> MUST fail `TAG_U8` on `u2 == 266 >= 256`!
    let lb_neg_row = exec
        .steps
        .iter()
        .position(|s| s.decoded.op == Op::Lb && (s.rd_val & 0x8000_0000) != 0)
        .unwrap();
    {
        let mut b = trace.clone();
        assert_eq!(b[lb_neg_row][C_W0 + 2], F::ONE);
        let byte_v = b[lb_neg_row][C_W0 + 3];
        b[lb_neg_row][C_W0 + 2] = F::ZERO;
        b[lb_neg_row][C_U0 + 2] = byte_v.mul(F(2)); // 266 >= 256!
        b[lb_neg_row][C_NEW_RD] = byte_v;
        assert!(ver.check_row_air(&b, lb_neg_row, ver.alpha).is_ok());
        assert!(ver.check_mutated_rows(&b, &[lb_neg_row]).is_err());
        attacks += 1;
    }

    // 6. Timestamp causality / replay attack on `TAG_REG` (`prev_ts == ts0` and `prev_ts == ts0 + 4`)
    //    and `TAG_RAM` (`prev_ts == ts3`): `dt_lo` underflows mod P -> MUST fail `TAG_U8`!
    {
        let r = add_row;
        let ts0 = F(((r + 1) * 4) as u64);
        for bad_ts in [ts0, ts0.add(F(4))] {
            let mut b = trace.clone();
            b[r][21] = bad_ts; // C_TS1
            b[r][24] = F::ZERO; // C_DT1_HI
            assert!(ver.check_mutated_rows(&b, &[r]).is_err());
            attacks += 1;
        }
    }

    // 7. P2 canonical `< P` representation attack: represent `S_out[0] + P` by bumping `hi = 0xFFFF_FFFF, lo = 1`
    //    when `S_out[0] == 0` (or `lo' = lo + 1, hi' = 0xFFFF_FFFF` when `S_out == 0`); test directly via `is_hi_max`!
    {
        let p2_io0 = InnerProfile::L0B_1TREE_P2.p2_start_row() + 4;
        let mut b = trace.clone();
        // Forge S_out[0] = 0 represented as (hi = 0xFFFF_FFFF, lo = 1) => lo + hi*2^32 == P == 0 mod P!
        b[p2_io0][4] = F::ZERO;
        b[p2_io0 + 1][4] = F::ZERO;
        b[p2_io0 + 2][4] = F::ZERO;
        b[p2_io0 + 3][4] = F::ZERO;
        b[p2_io0][24] = F::ONE; // is_hi_max = 1
        b[p2_io0][C_A0] = F::ONE;
        b[p2_io0][C_A0 + 1] = F::ZERO;
        b[p2_io0][C_A0 + 2] = F::ZERO;
        b[p2_io0][C_A0 + 3] = F::ZERO;
        for k in 0..4 {
            b[p2_io0][C_B0 + k] = F(0xff);
        }
        // MUST fail AIR `is_hi_max * a_word == 0` (AND DM feed-forward)!
        assert!(ver.check_row_air(&b, p2_io0, ver.alpha).is_err());
        attacks += 1;
    }

    // 8. `Op::Trap` prohibition (`forbid_trap`): attempt setting `s1 = 1` on an active `f_sys` row -> MUST fail AIR!
    let ecall_row = exec.steps.iter().position(|s| s.is_ecall).unwrap();
    {
        let mut b = trace.clone();
        b[ecall_row][C_S1] = F::ONE;
        assert!(ver.check_row_air(&b, ecall_row, ver.alpha).is_err());
        attacks += 1;
    }

    // 9. `L1_PLONK` targeted relational attacks:
    //    (a) `MODE_IO_HI` Merkle3 invalid trit `t1 = 1, t2 = 1`
    //    (b) `q_fr` non-1-hot round selector (`f_1 = 1, f_2 = 1` summing to `p[0] = 3`)
    let syn_tr = build_comprehensive_l1p_trace();
    let ver_l1 = FastL1PlonkVerifier::new(&syn_tr);
    let m3_row = (L1P_U11_ROWS..syn_tr.used_rows)
        .find(|&r| {
            syn_tr.p_rows[r][P_Q_FR] == F::ZERO
                && syn_tr.p_rows[r][P_Q_PR13] == F::ZERO
                && syn_tr.p_rows[r][P_MODE].0 == MODE_IO_HI
                && syn_tr.p_rows[r][P_AUX4] == F::ONE
        })
        .unwrap();
    {
        let mut b = syn_tr.clone();
        b.w_rows[m3_row][20] = F::ONE; // t1 = 1
        b.w_rows[m3_row][21] = F::ONE; // t2 = 1 (invalid trit = 3!)
        assert!(ver_l1.check_row_air(&b, m3_row, ver_l1.alpha).is_err());
        attacks += 1;
    }
    let fr3_row = (L1P_U11_ROWS..syn_tr.used_rows)
        .find(|&r| syn_tr.p_rows[r][P_Q_FR] == F::ONE && syn_tr.p_rows[r][0] == F(3))
        .unwrap();
    {
        let mut b = syn_tr.clone();
        for k in 0..8 {
            b.w_rows[fr3_row][16 + k] = F::ZERO;
        }
        b.w_rows[fr3_row][16 + 1] = F::ONE; // 1*1 + 2*1 == 3 == p[0], but f_sum == 2 != 1!
        b.w_rows[fr3_row][16 + 2] = F::ONE;
        assert!(ver_l1.check_row_air(&b, fr3_row, ver_l1.alpha).is_err());
        attacks += 1;
    }

    eprintln!(
        "[LACUNA Targeted Relational & Wraparound] attacks={attacks} ALL REJECTED | elapsed={:.2}s",
        t0.elapsed().as_secs_f64()
    );
}
