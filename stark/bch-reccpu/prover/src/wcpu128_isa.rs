#![allow(dead_code)]
//! Unified `128`-Column **`WCPU-128`** ISA, In-Trace `DM-GL16` ROM Hash, Labeled Assembler,
//! and Trace Builder supporting BOTH:
//! - **`WCPU-128(4K)`** (`LOG_ROWS = 12`, `4,096 × 128`, `m0 = 19`, `1,792` `DM-GL16` perm capacity)
//!   — Phase 1 final shrinker verified by 100%-unchanged On-Chain `L1_PLONK_32K` (`32,768 × 32w + 8p`)!
//! - **`WCPU-128(8K)`** (`LOG_ROWS = 13`, `8,192 × 128`, `m0 = 20`, `3,840` `DM-GL16` perm capacity)
//!   — Phase 2 binary-tree aggregator!
//!
//! ## Exact Unified Geometry (`1-Tree Non-ZK`, ZERO `Tree_pre`, ZERO `M_E^{-1}` / `M_I^{-1}`)
//! - `N_COLS = 128`, `LOG_COLS = 7`, `N_NEXT = 32`, `LOG_NEXT = 5`, `DEG_ZC = 9`.
//! - Fixed binary-aligned table/boot windows (`EXEC_START_ROW = 512`):
//!     * Rows `0..256`   (`256` rows): `T_U10` (`0..1023`, 4/row -> powers exact `RANGE_U11` `0..2047` & `RANGE_U33`!)
//!     * Rows `256..384` (`128` rows): `T_RAM` (`256` EF RAM slots `0..255`, 2 slots/row init `+1` + final `-1`)
//!     * Rows `384..512` (`128` rows): `BOOT` (`32` blocks × 4 rows/block, `8` ROM words/block -> `N_ROM = 256` ROM words!)
//!     * Rows `512..N`   (`3,584` rows on `4K` / `7,680` rows on `8K`): `EXEC` (`2` rows per full `DM-GL16` perm!)
//! - **2-Row Shared `DM-GL16` (`R_F = 8, R_P = 26`) Permutation:**
//!     * Row-A (`IS_PERM_A = 1`, fused with `OP_PERM` / `OP_MERKLE3_STEP` / `BOOT_PERM_A`):
//!       `M_E` + 4 initial full rounds + 13 low partial rounds -> `nxt[0..16]` = mid-state.
//!     * Row-B (`IS_PERM_B = 1` standard, or `IS_PERM_B_DM = 1` Davies-Meyer feed-forward into `R5[0..3], R6[0..2]`):
//!       13 high partial rounds + 4 final full rounds -> `nxt[0..16]` (or `nxt[16..21]` + `saved_x[0..5]`).

use std::collections::HashMap;

use crate::dm_gl16::{
    apply_me, apply_mi, permute, sbox7, Digest5, DOMAIN_FS_IN, DOMAIN_LEAF, DOMAIN_NODE_3,
    RC_FINAL, RC_INIT, RC_INT, T,
};
use crate::field::{EF, F, P};

pub const N_COLS: usize = 128;
pub const LOG_COLS: usize = 7;
pub const N_NEXT: usize = 32;
pub const LOG_NEXT: usize = 5;
pub const DEG_ZC: usize = 9;

pub const U10_ROWS: usize = 256;
pub const U10_SIZE: usize = 1024; // 4 per row across 256 rows
pub const RAM_START_ROW: usize = 256;
pub const BOOT_RATE: usize = 8; // 8 ROM words per 4-row boot block (2 emit rows + PERM_A + PERM_B)
pub const MAX_RAM_SLOTS: usize = 512;
pub const MAX_N_ROM: usize = 3072;

pub const DOMAIN_WCPU_ROM: F = F(0x5743_5055_3132_3852); // "WCPU128R"
pub const BUF_ADDR_BASE: u64 = 2048; // Disjoint from T_U10 (0..1023) under tag = 4!

pub const TAG_ROM: F = F(1);
pub const TAG_RAM: F = F(2);
pub const TAG_PUB: F = F(3);
pub const TAG_U10: F = F(4);
pub const TAG_BUF: F = F(4); // Shares tag 4 with T_U10, keyed at A = 2048 + ptr (zero leaf-eval changes!)

// ========================================================================= Exact 128-Column Layout

// Shifted state columns `0..32` (`N_NEXT = 32`)
pub const COL_S0: usize = 0; // S[0..16] = R0[0..3], R1[3..6], R2[6..9], R3[9..12], R4[12..15], IDX=15
pub const COL_R0: usize = 0;
pub const COL_R1: usize = 3;
pub const COL_R2: usize = 6;
pub const COL_R3: usize = 9;
pub const COL_R4: usize = 12;
pub const COL_IDX: usize = 15;
pub const COL_R5: usize = 16;
pub const COL_R6: usize = 19;
pub const COL_R7: usize = 22;
pub const COL_PC: usize = 25;
pub const COL_LC: usize = 26;
pub const COL_PTR0: usize = 27;
pub const COL_PTR1: usize = 28;
pub const COL_IS_PERM_A: usize = 29;
pub const COL_IS_PERM_B: usize = 30;
pub const COL_IS_PERM_B_DM: usize = 31;

// Mode-multiplexed unshifted scratch columns `32..109` (`77` cols):
//   Mode 1 (`is_perm = IS_PERM_A + IS_PERM_B + IS_PERM_B_DM == 1`):
pub const COL_T0: usize = 32;    // 32..48  (16 cols: post-FR0 state)
pub const COL_T1: usize = 48;    // 48..64  (16 cols: post-FR1 state)
pub const COL_T2: usize = 64;    // 64..80  (16 cols: post-FR2 state)
pub const COL_PR_IN: usize = 80; // 80..96  (16 cols: shared PR0..12 input state)
pub const COL_Y: usize = 96;     // 96..109 (13 cols: shared PR0..12 S-box outputs)

//   Mode 0 (`is_perm == 0`):
pub const COL_F1_A: usize = 32;
pub const COL_F1_V0: usize = 33;
pub const COL_F1_V1: usize = 34;
pub const COL_F1_V2: usize = 35;
pub const COL_F1_TS: usize = 36;
pub const COL_F2_A: usize = 37;
pub const COL_F2_V0: usize = 38;
pub const COL_F2_V1: usize = 39;
pub const COL_F2_V2: usize = 40;
pub const COL_F2_TS: usize = 41;
pub const COL_F3_A: usize = 42;
pub const COL_F3_V0: usize = 43;
pub const COL_F3_V1: usize = 44;
pub const COL_F3_V2: usize = 45;
pub const COL_F3_TS: usize = 46;
pub const COL_U11_B0: usize = 47; // U11 MSB bit 0 / RAM dt bit 10
pub const COL_U11_B1: usize = 48; // U11 MSB bit 1 / RAM dt bit 11
pub const COL_U11_B2: usize = 49; // U11 MSB bit 2 / RAM dt bit 12
pub const COL_TAG_F12: usize = 50; // LogUp tag for F1 & F2 on non-perm rows
pub const COL_AUX_B1: usize = 51;  // BUF_POP3 sub-mode bit 1 (HORNER3)
pub const COL_AUX_B2: usize = 52;  // BUF_POP3 sub-mode bit 2 (EQ_BASE3)
pub const COL_SCR: usize = 53;     // 53..81 (28 cols: non-perm SIMD scratch witnesses)

// Persistent unshifted columns `109..128` (`19` cols — NEVER overwritten by PERM_A/B!):
pub const COL_M0: usize = 109;
pub const COL_M1: usize = 110;
pub const COL_M2: usize = 111;
pub const COL_M3: usize = 112;
pub const COL_C_ALU: usize = 113;
pub const COL_C_BF: usize = 114;
pub const COL_C_DM: usize = 115;
pub const COL_OP_S0: usize = 116;
pub const COL_OP_S1: usize = 117;
pub const COL_RB0: usize = 118;
pub const COL_RB1: usize = 119;
pub const COL_IMM: usize = 120;
pub const COL_INSTR_PACK: usize = 121;
pub const COL_MEM_LD: usize = 122;
pub const COL_MEM_ST: usize = 123;
pub const COL_USE_PTR1: usize = 124;
pub const COL_INC_PTR: usize = 125;
pub const COL_M3_T0: usize = 126; // Merkle3 trit==1 bit
pub const COL_M3_T1: usize = 127; // Merkle3 trit==2 bit

// ========================================================================= Unified Profile Geometry

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Wcpu128Profile {
    pub name: &'static str,
    pub id: u8,
    pub log_rows: usize,
    pub ram_rows: usize,    // 128 (256 slots) on W4K/W8K; 256 (512 slots) on W16K
    pub boot_blocks: usize, // 64 (512 ROM words) on W4K/W8K; 128 (1,024 ROM words) on W16K
    pub lb0: usize,
    pub k: [usize; 3],
    pub ds: [usize; 2],
    pub q: [usize; 3],
    pub cap_d3: usize,
    pub prod_fold_pow: [u32; 3],
    pub prod_query_pow: [u32; 3],
}

impl Wcpu128Profile {
    /// **`WCPU-128(4K)`** (`4,096 × 128`, `m0 = 19`, `3,456` exec rows):
    pub const W4K: Self = Self {
        name: "WCPU-128(4K)",
        id: 0,
        log_rows: 12,
        ram_rows: 128,
        boot_blocks: 128,
        lb0: 10,
        k: [5, 4, 4],
        ds: [2, 2],
        q: [22, 17, 15],
        cap_d3: 2,
        prod_fold_pow: [27, 26, 25],
        prod_query_pow: [27, 25, 24],
    };

    /// **`WCPU-128(8K)`** (`8,192 × 128`, `m0 = 20`, `7,296` exec rows, `1,024` ROM words, `130.94 b` at `lb0=10, ds=[2,3]`):
    /// Final shrinker compiled directly into 100%-unchanged On-Chain `L1_PLONK_32K` (`95,986 B`)!
    pub const W8K: Self = Self {
        name: "WCPU-128(8K)",
        id: 1,
        log_rows: 13,
        ram_rows: 128,
        boot_blocks: 128,
        lb0: 10,
        k: [5, 4, 4],
        ds: [2, 3],
        q: [22, 17, 15],
        cap_d3: 2, // cap_len = [8, 4, 4]
        prod_fold_pow: [28, 28, 28],
        prod_query_pow: [28, 28, 28],
    };

    /// **`WCPU-128(16K)`** (`16,384 × 128`, `m0 = 21`, `14,336` exec rows, `3,072` ROM words, `132.48 b` at `lb0=9, ds=[2,2]`):
    /// Tier-1 verifier for `L0b_M20_LB7` AND Phase 2 2-to-1 IVC binary-tree aggregator!
    pub const W16K: Self = Self {
        name: "WCPU-128(16K)",
        id: 2,
        log_rows: 14,
        ram_rows: 256,
        boot_blocks: 384,
        lb0: 9,
        k: [5, 4, 4],
        ds: [2, 2],
        q: [25, 19, 16],
        cap_d3: 0, // direct MERKLE3_STEP to root inside W8K!
        prod_fold_pow: [28, 28, 28],
        prod_query_pow: [28, 28, 28],
    };

    #[inline]
    pub const fn n_rows(&self) -> usize {
        1usize << self.log_rows
    }

    #[inline]
    pub const fn ram_slots(&self) -> usize {
        self.ram_rows * 2
    }

    #[inline]
    pub const fn boot_start_row(&self) -> usize {
        RAM_START_ROW + self.ram_rows
    }

    #[inline]
    pub const fn boot_rows(&self) -> usize {
        self.boot_blocks * 4
    }

    #[inline]
    pub const fn n_rom(&self) -> usize {
        self.boot_blocks * BOOT_RATE
    }

    #[inline]
    pub const fn exec_start_row(&self) -> usize {
        self.boot_start_row() + self.boot_rows()
    }

    #[inline]
    pub const fn m0(&self) -> usize {
        self.log_rows + LOG_COLS
    }

    #[inline]
    pub const fn m_final(&self) -> usize {
        self.m0() - self.k[0] - self.k[1] - self.k[2]
    }

    #[inline]
    pub const fn max_exec_rows(&self) -> usize {
        self.n_rows() - self.exec_start_row()
    }

    /// Maximum full `DM-GL16` (`R_P = 26`) permutations fitting inside the execution window (2 rows/perm).
    #[inline]
    pub const fn perm_capacity(&self) -> usize {
        self.max_exec_rows() / 2
    }

    /// `true` for `4K` (`4^6 = 4,096` -> 4-ary root), `false` for `8K` (`2 × 4^6 = 8,192` -> binary root).
    #[inline]
    pub const fn gkr_root_is_4(&self) -> bool {
        (self.log_rows % 2) == 0
    }

    #[inline]
    pub const fn gkr_r0_len(&self) -> usize {
        if self.gkr_root_is_4() { 2 } else { 1 }
    }

    #[inline]
    pub const fn gkr_layers(&self) -> usize {
        (self.log_rows - self.gkr_r0_len()) / 2
    }

    #[inline]
    pub const fn cap_len(&self) -> usize {
        let mut p = 1usize;
        let mut i = 0;
        while i < self.cap_d3 {
            p *= 3;
            i += 1;
        }
        p
    }
}

// ========================================================================= 16-Opcode ISA

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Op {
    // cls = 0 (C_ALU) — VLIW parallel RAM LOAD/STORE allowed
    Fma, // R0 <- R1 * R2 + R0
    Add, // R0 <- R1 + R2
    Sub, // R0 <- R1 - R2
    Mul, // R0 <- R1 * R2
    // cls = 1 (C_BF) — VLIW parallel RAM LOAD/STORE allowed except Rot6
    NopMisc, // (rb0, rb1): 00=NOP, 10=EQ_STEP, 01=ASSERT_ZERO (use_ptr1=1: ASSERT_EQ_PTR0)
    BfStep,  // R0 <- (R1 + R2) + (R3 * IMM) * (R1 - R2)
    Rot6,    // (R0, R3, R4, R5, R6, R7) <- (R7, R0, R3, R4, R5, R6)
    SetR0,   // rb0=0: R0 <- (IMM, 0, 0); rb0=1: ADV_EF (unconstrained prover witness R0_next)
    // cls = 2 (C_DM) — no RAM ops
    Perm,        // 2-row DM-GL16 perm on S[0..16]! rb0=0: standard; rb0=1: DM feed-forward into R5..R6!
    DmAbsorb,    // rb0=0: S[0..9] += R5..R7 (1 row); rb0=1: M3_START (copy S[0..5]->R5..R6, unlock nxt[0..16])
    Merkle3Step, // 2-row fused 3-ary Merkle3 step + DM feed-forward + PTR0/PTR1/R7[0..2] update!
    SetScalar,   // (rb0, rb1): 00=IDX, 10=LC, 01=PTR0, 11=PTR1 <- IMM
    // cls = 3 (C_SYS) — no RAM ops
    RangeU11,   // rb0=0: U11 check on R0[0]; rb0=1: U33 (3 × U11) check on R0[0]
    PubConsume, // emit -1 to TAG_PUB at (IDX, R0[0]), IDX += 1
    LoopDec,    // if LC==0 { PC+=1 } else { LC-=1; PC=IMM }
    Halt,       // assert PC==0, freeze PC=0 forever
}

impl Op {
    #[inline]
    pub const fn encoding(self) -> (u8, u8, u8) {
        match self {
            Op::Fma => (0, 0, 0),
            Op::Add => (0, 1, 0),
            Op::Sub => (0, 0, 1),
            Op::Mul => (0, 1, 1),
            Op::NopMisc => (1, 0, 0),
            Op::BfStep => (1, 1, 0),
            Op::Rot6 => (1, 0, 1),
            Op::SetR0 => (1, 1, 1),
            Op::Perm => (2, 0, 0),
            Op::DmAbsorb => (2, 1, 0),
            Op::Merkle3Step => (2, 0, 1),
            Op::SetScalar => (2, 1, 1),
            Op::RangeU11 => (3, 0, 0),
            Op::PubConsume => (3, 1, 0),
            Op::LoopDec => (3, 0, 1),
            Op::Halt => (3, 1, 1),
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Instr {
    pub op: Op,
    pub reg: u8, // rb0 = reg & 1, rb1 = (reg >> 1) & 1
    pub mem_ld: bool,
    pub mem_st: bool,
    pub use_ptr1: bool,
    pub inc_ptr: bool,
    pub imm: F,
}

impl Default for Instr {
    fn default() -> Self {
        Self::nop()
    }
}

impl Instr {
    #[inline]
    pub const fn new(op: Op) -> Self {
        Self {
            op,
            reg: 0,
            mem_ld: false,
            mem_st: false,
            use_ptr1: false,
            inc_ptr: false,
            imm: F::ZERO,
        }
    }

    #[inline]
    pub const fn nop() -> Self {
        Self::new(Op::NopMisc)
    }

    #[inline]
    pub const fn with_reg(mut self, reg: u8) -> Self {
        self.reg = reg;
        self
    }

    #[inline]
    pub const fn with_imm(mut self, imm: F) -> Self {
        self.imm = imm;
        self
    }

    #[inline]
    pub const fn ld_r1(mut self, use_ptr1: bool, inc_ptr: bool, imm: u64) -> Self {
        self.mem_ld = true;
        self.mem_st = false;
        self.reg = self.reg & 2; // rb0 = 0 -> load into R1
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self.imm = F::new(imm);
        self
    }

    #[inline]
    pub const fn ld_r2(mut self, use_ptr1: bool, inc_ptr: bool, imm: u64) -> Self {
        self.mem_ld = true;
        self.mem_st = false;
        self.reg = (self.reg & 2) | 1; // rb0 = 1 -> load into R2
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self.imm = F::new(imm);
        self
    }

    #[inline]
    pub const fn st_r0(mut self, use_ptr1: bool, inc_ptr: bool, imm: u64) -> Self {
        self.mem_ld = false;
        self.mem_st = true;
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self.imm = F::new(imm);
        self
    }

    #[inline]
    pub const fn eq_step() -> Self {
        Self::new(Op::NopMisc).with_reg(1)
    }

    #[inline]
    pub const fn assert_zero() -> Self {
        Self::new(Op::NopMisc).with_reg(2)
    }

    #[inline]
    pub const fn assert_eq_ptr0() -> Self {
        let mut ins = Self::new(Op::NopMisc).with_reg(2);
        ins.use_ptr1 = true;
        ins
    }

    /// `ASSERT_R56_EQ_R12` (`NopMisc`, `rb1=1, rb0=0, use_ptr1=0, inc_ptr=1`): asserts `R5 == R1 && R6 == R2`.
    #[inline]
    pub const fn assert_r56_eq_r12() -> Self {
        let mut ins = Self::new(Op::NopMisc).with_reg(2);
        ins.inc_ptr = true;
        ins
    }

    /// `ASSERT_R1_EQ_PTR0` (`NopMisc`, `rb1=1, rb0=0, use_ptr1=1, inc_ptr=1`): asserts `R1 == [PTR0, 0, 0]`.
    #[inline]
    pub const fn assert_r1_eq_ptr0() -> Self {
        let mut ins = Self::new(Op::NopMisc).with_reg(2);
        ins.use_ptr1 = true;
        ins.inc_ptr = true;
        ins
    }

    /// `BUF_POP2_BF_PUSH` (`NopMisc`, `rb0=1, rb1=1`):
    /// Pops `v0, v1` at `2048+PTR0, +1`, computes `out = (v0+v1) + (R3*rot)*(v0-v1)`.
    /// If `!to_r0` (`use_ptr1=0`): pushes `out` at `2048+PTR1` (`PTR0+=2, PTR1+=1` if `inc_ptr`).
    /// If `to_r0` (`use_ptr1=1`): writes `out -> R0` (`PTR0+=2` if `inc_ptr`).
    #[inline]
    pub const fn buf_pop2_bf(rot: F, to_r0: bool, inc_ptr: bool) -> Self {
        let mut ins = Self::new(Op::NopMisc).with_reg(3).with_imm(rot);
        ins.use_ptr1 = to_r0;
        ins.inc_ptr = inc_ptr;
        ins
    }

    #[inline]
    pub const fn bf_step(rot: F) -> Self {
        Self::new(Op::BfStep).with_imm(rot)
    }

    /// `MLE_PAIR` (`BfStep`, `rb1=1, rb0=0`):
    /// Pops `v0, v1` from `2048+PTR0, +1`, computes `out = v0 + R3 * v1`.
    /// If `!to_r0` (`use_ptr1=0`): pushes `out` to `2048+PTR1` (`PTR0+=2, PTR1+=1` if `inc_ptr`).
    /// If `to_r0` (`use_ptr1=1`): writes `out -> R0` (`PTR0+=2` if `inc_ptr`).
    #[inline]
    pub const fn mle_pair(to_r0: bool, inc_ptr: bool) -> Self {
        let mut ins = Self::new(Op::BfStep).with_reg(2);
        ins.use_ptr1 = to_r0;
        ins.inc_ptr = inc_ptr;
        ins
    }

    /// `SC2_STEP` (`BfStep`, `rb1=1, rb0=1`):
    /// 1-row deg-2 sumcheck step with `R0 = claim, R1 = r, R5 = c0, R6 = c2`:
    /// `c1 = R0 - 2*R5 - R6`, `R0 <- R5 + R1 * (c1 + R1 * R6)`.
    #[inline]
    pub const fn sc2_step() -> Self {
        Self::new(Op::BfStep).with_reg(3)
    }

    #[inline]
    pub const fn rot6() -> Self {
        Self::new(Op::Rot6)
    }

    /// `U_POW_INV` (`Rot6`, `rb1=1`, `rb0 = is_k5`):
    /// From `y = R7[0]` and `u = R0[0]`: verifies `(is_k5 ? y^32 : y^16) * u == 1`, and writes
    /// `R0=[1,0,0], R1=[u,u^2,u^4], R3=[y,0,0], R4=[y^2,0,0], R5=[y^4,0,0], R6=[y^8,0,0], R7=[y^16,0,0]`.
    #[inline]
    pub const fn u_pow_inv(is_k5: bool) -> Self {
        Self::new(Op::Rot6).with_reg(if is_k5 { 3 } else { 2 })
    }

    #[inline]
    pub const fn set_r0(imm: F) -> Self {
        Self::new(Op::SetR0).with_imm(imm)
    }

    #[inline]
    pub const fn adv_ef() -> Self {
        Self::new(Op::SetR0).with_reg(1)
    }

    /// `ABS11_PACK4` (`SetR0`, `rb1=1, rb0=0`, `chunk ∈ 0..=3` encoded in `(use_ptr1, inc_ptr)`):
    /// Absorbs `11` base-F elements (`chunk 0..=2`) or `1` salt (`chunk 3`) into `S[0..11]`
    /// and packs the `32` base-F Tree-0 leaf values into `8` aligned `4`-F `TAG_BUF` tuples at `2048+PTR0..+7`!
    #[inline]
    pub const fn abs11_pack4(chunk: u8) -> Self {
        let mut ins = Self::new(Op::SetR0).with_reg(2);
        ins.use_ptr1 = (chunk & 1) != 0;
        ins.inc_ptr = ((chunk >> 1) & 1) != 0;
        ins
    }

    /// `BF_BASE8_TO_1` (`SetR0`, `rb1=1, rb0=1`):
    /// Pops `2` aligned `4`-F tuples (`8` base-F leaf elems) from `2048+PTR0, +1`, folds 3 stages `8->4->2->1`
    /// unscaled using `R3=tw0, R4=tw1, R5=tw2` and `imm = w_5^{-bitrev(g,2)}`, pushes 1 EF to `2048+PTR1`!
    #[inline]
    pub const fn bf_base8_to_1(rot_g: F, inc_ptr: bool) -> Self {
        let mut ins = Self::new(Op::SetR0).with_reg(3).with_imm(rot_g);
        ins.inc_ptr = inc_ptr;
        ins
    }

    #[inline]
    pub const fn perm() -> Self {
        Self::new(Op::Perm)
    }

    #[inline]
    pub const fn perm_dm() -> Self {
        Self::new(Op::Perm).with_reg(1)
    }

    #[inline]
    pub const fn dm_absorb() -> Self {
        Self::new(Op::DmAbsorb)
    }

    #[inline]
    pub const fn m3_start() -> Self {
        Self::new(Op::DmAbsorb).with_reg(1)
    }

    /// `BUF_PUSH3_ABS` (`DmAbsorb`, `rb1=1, rb0=0`):
    /// Adds `F1_V, F2_V, F3_V` (`3` advice EFs) into `S[0..9]` AND pushes them to `TAG_BUF` at `2048+ptr..+2`
    /// with static multiplicity `mult` (`0` = absorb-only, `1` = push once, `N` = push `N` copies)!
    #[inline]
    pub const fn buf_push3_abs(mult: u64, use_ptr1: bool, inc_ptr: bool) -> Self {
        let mut ins = Self::new(Op::DmAbsorb).with_reg(2).with_imm(F(mult));
        ins.use_ptr1 = use_ptr1;
        ins.inc_ptr = inc_ptr;
        ins
    }

    /// `BUF_POP3` (`DmAbsorb`, `rb1=1, rb0=1`):
    /// - `mode = 0`: pop `F1, F2, F3 -> R5, R6, R7`
    /// - `mode = 1` (`HORNER3`): `R0 <- ((R0*R3 + F1)*R3 + F2)*R3 + F3`, `R4 <- R4 + F1 + F2 + F3`
    /// - `mode = 2` (`EQ_BASE3`): `R0 <- R0 * prod_{k=0..3} eq(F_{k+1}, R1[k])`, `R1 <- [R1[2]^2, R1[2]^4, R1[2]^8]`
    #[inline]
    pub const fn buf_pop3(mode: u64, use_ptr1: bool, inc_ptr: bool) -> Self {
        let mut ins = Self::new(Op::DmAbsorb).with_reg(3).with_imm(F(mode));
        ins.use_ptr1 = use_ptr1;
        ins.inc_ptr = inc_ptr;
        ins
    }

    #[inline]
    pub const fn merkle3_step() -> Self {
        Self::new(Op::Merkle3Step)
    }

    #[inline]
    pub const fn set_idx(imm: u64) -> Self {
        Self::new(Op::SetScalar).with_reg(0).with_imm(F::new(imm))
    }

    #[inline]
    pub const fn set_lc(imm: u64) -> Self {
        Self::new(Op::SetScalar).with_reg(1).with_imm(F::new(imm))
    }

    #[inline]
    pub const fn set_ptr0(imm: u64) -> Self {
        Self::new(Op::SetScalar).with_reg(2).with_imm(F::new(imm))
    }

    #[inline]
    pub const fn set_ptr1(imm: u64) -> Self {
        Self::new(Op::SetScalar).with_reg(3).with_imm(F::new(imm))
    }

    /// `SPONGE_INIT_LEAF(len)` (`SetScalar`, `use_ptr1=1, rb=0`): `S <- [0..0, DOMAIN_LEAF, len, 0, 0, 0]`.
    #[inline]
    pub const fn sponge_init_leaf(len: u64) -> Self {
        let mut ins = Self::new(Op::SetScalar).with_reg(0).with_imm(F(len));
        ins.use_ptr1 = true;
        ins
    }

    /// `SPONGE_INIT_FS` (`SetScalar`, `use_ptr1=1, rb=1`): `S <- [DOMAIN_FS_IN[0..4], 0..0]`.
    #[inline]
    pub const fn sponge_init_fs() -> Self {
        let mut ins = Self::new(Op::SetScalar).with_reg(1);
        ins.use_ptr1 = true;
        ins
    }

    /// `SPONGE_ZERO` (`SetScalar`, `use_ptr1=1, rb=2`): `S <- [0; 16]`.
    #[inline]
    pub const fn sponge_zero() -> Self {
        let mut ins = Self::new(Op::SetScalar).with_reg(2);
        ins.use_ptr1 = true;
        ins
    }

    /// `SQUEEZE_R567` (`SetScalar`, `use_ptr1=1, rb=3`): `R5, R6, R7 <- S[0..9]`.
    #[inline]
    pub const fn squeeze_r567() -> Self {
        let mut ins = Self::new(Op::SetScalar).with_reg(3);
        ins.use_ptr1 = true;
        ins
    }

    #[inline]
    pub const fn range_u11() -> Self {
        Self::new(Op::RangeU11)
    }

    #[inline]
    pub const fn range_u33() -> Self {
        Self::new(Op::RangeU11).with_reg(1)
    }

    #[inline]
    pub const fn pub_consume() -> Self {
        Self::new(Op::PubConsume)
    }

    #[inline]
    pub const fn loop_dec(target_pc: u64) -> Self {
        Self::new(Op::LoopDec).with_imm(F::new(target_pc))
    }

    #[inline]
    pub const fn halt() -> Self {
        Self::new(Op::Halt)
    }
}

/// Bit-pack a `WCPU-128` instruction into a single Goldilocks field element.
#[inline]
pub fn pack_instr(ins: &Instr) -> F {
    let (cls, s0, s1) = ins.op.encoding();
    let c_alu: u64 = if cls == 0 { 1 } else { 0 };
    let c_bf: u64 = if cls == 1 { 1 } else { 0 };
    let c_dm: u64 = if cls == 2 { 1 } else { 0 };
    let rb0 = (ins.reg & 1) as u64;
    let rb1 = ((ins.reg >> 1) & 1) as u64;
    let lo = c_alu
        + 2 * c_bf
        + 4 * c_dm
        + 8 * (s0 as u64)
        + 16 * (s1 as u64)
        + 32 * rb0
        + 64 * rb1
        + 128 * (ins.mem_ld as u64)
        + 256 * (ins.mem_st as u64)
        + 512 * (ins.use_ptr1 as u64)
        + 1024 * (ins.inc_ptr as u64);
    F(lo).add(ins.imm.mul(F(2048)))
}

/// Compute `ROM_HASH[0..5]` via `profile.boot_blocks` × `BOOT_RATE (8)` add-into-rate `DM-GL16` sponge.
pub fn compute_rom_hash_for_profile(profile: Wcpu128Profile, rom_words: &[F]) -> Digest5 {
    let n_rom = profile.n_rom();
    assert!(
        rom_words.len() <= n_rom,
        "WCPU-128 ROM len {} exceeds n_rom {} for {}",
        rom_words.len(),
        n_rom,
        profile.name
    );
    let nop_word = pack_instr(&Instr::nop());
    let mut st = [F::ZERO; T];
    st[11] = DOMAIN_WCPU_ROM;
    for blk in 0..profile.boot_blocks {
        for j in 0..BOOT_RATE {
            let idx = blk * BOOT_RATE + j;
            let w = if idx < rom_words.len() {
                rom_words[idx]
            } else {
                nop_word
            };
            st[j] = st[j].add(w);
        }
        permute(&mut st);
    }
    [st[0], st[1], st[2], st[3], st[4]]
}

/// Backward-compatible helper using `WCPU-128(8K)`'s `512`-word boot window.
pub fn compute_rom_hash(rom_words: &[F]) -> Digest5 {
    compute_rom_hash_for_profile(Wcpu128Profile::W8K, rom_words)
}

// ========================================================================= Labeled Macro-Assembler

#[derive(Clone, Debug, Default)]
pub struct WcpuAsm {
    pub prog: Vec<Instr>,
    labels: HashMap<String, usize>,
    fixups: Vec<(usize, String)>,
}

impl WcpuAsm {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn pc(&self) -> usize {
        self.prog.len() + 1
    }

    #[inline]
    pub fn emit(&mut self, ins: Instr) -> usize {
        let pc = self.pc();
        self.prog.push(ins);
        pc
    }

    pub fn label(&mut self, name: &str) -> usize {
        let pc = self.pc();
        let prev = self.labels.insert(name.to_string(), pc);
        assert!(prev.is_none(), "Duplicate label '{}'", name);
        pc
    }

    pub fn loop_dec_label(&mut self, name: &str) {
        let idx = self.prog.len();
        self.prog.push(Instr::loop_dec(0));
        self.fixups.push((idx, name.to_string()));
    }

    pub fn emit_halt(&mut self) {
        self.emit(Instr::set_lc(1));
        self.emit(Instr::loop_dec(0));
    }

    pub fn finish(mut self) -> Vec<Instr> {
        for (idx, name) in self.fixups.drain(..) {
            let target = *self
                .labels
                .get(&name)
                .unwrap_or_else(|| panic!("Unresolved label '{}'", name));
            self.prog[idx].imm = F(target as u64);
        }
        self.prog
    }
}

// ========================================================================= Witness Advice & Trace Builder

/// Fixed `w_5 = two_adic_generator(5).inv()` stage rotations for `BF_BASE8_TO_1`:
/// - Stage 0 (`j = 0..4`): `C0 = [1, w_5^8, w_5^4, w_5^{12}]`
/// - Stage 1 (`j = 1`):    `C1_1 = w_5^8`
pub fn bf8_stage_consts() -> ([F; 4], F) {
    let w5 = F::two_adic_generator(5).inv();
    let w4 = w5.pow(4);
    let w8 = w4.square();
    let w12 = w8.mul(w4);
    ([F::ONE, w8, w4, w12], w8)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Merkle3Advice {
    pub trit: u8, // 0, 1, or 2
    pub sib0: Digest5,
    pub sib1: Digest5,
}

#[derive(Clone, Debug, Default)]
pub struct Wcpu128Advice {
    pub adv_ef: Vec<EF>,
    pub merkle_steps: Vec<Merkle3Advice>,
    /// 3-EF blocks fed to `BUF_PUSH3_ABS`
    pub buf_push3: Vec<[EF; 3]>,
    /// Base-F chunks fed to `ABS11_PACK4` (len 11 for chunks 0..=2, len 1 padded with zeros for chunk 3)
    pub abs11_chunks: Vec<[F; 11]>,
}

#[derive(Clone, Debug)]
pub struct Wcpu128Trace {
    pub profile: Wcpu128Profile,
    pub rows: Vec<[F; N_COLS]>,
    pub rom_hash: Digest5,
    pub rom_words: Vec<F>,
    pub pub_words: [F; 16],
    pub exec_rows_used: usize,
    pub perms_executed: usize,
}

impl Wcpu128Trace {
    /// Column-LSB encoding (`f0[(row << 7) | col] = rows[row][col]`) matching `eval_w0_wcpu128`.
    pub fn to_f0_evals(&self) -> Vec<F> {
        let n_rows = self.profile.n_rows();
        let mut out = vec![F::ZERO; n_rows * N_COLS];
        for r in 0..n_rows {
            let base = r << LOG_COLS;
            out[base..base + N_COLS].copy_from_slice(&self.rows[r]);
        }
        out
    }
}

/// Populate the `77` permutation witness columns `T0, T1, T2, PR_IN, Y` for Row-A (`M_E -> 4 FR_init -> 13 PR_lo`)
/// and return the mid-state after 13 partial rounds.
#[inline]
fn fill_perm_a_witness(row: &mut [F; N_COLS], s_in: [F; T]) -> [F; T] {
    let mut st = s_in;
    apply_me(&mut st);
    let mut t_out = [[F::ZERO; T]; 4];
    for r in 0..4 {
        for j in 0..T {
            st[j] = sbox7(st[j].add(RC_INIT[r][j]));
        }
        apply_me(&mut st);
        t_out[r] = st;
    }
    row[COL_T0..COL_T0 + T].copy_from_slice(&t_out[0]);
    row[COL_T1..COL_T1 + T].copy_from_slice(&t_out[1]);
    row[COL_T2..COL_T2 + T].copy_from_slice(&t_out[2]);
    row[COL_PR_IN..COL_PR_IN + T].copy_from_slice(&t_out[3]);

    for k in 0..13 {
        let yk = sbox7(st[0].add(RC_INT[k]));
        row[COL_Y + k] = yk;
        st[0] = yk;
        apply_mi(&mut st);
    }
    st
}

/// Populate the `77` permutation witness columns `T0, T1, T2, PR_IN, Y` for Row-B (`13 PR_hi -> 4 FR_final`)
/// and return the final permuted state.
#[inline]
fn fill_perm_b_witness(row: &mut [F; N_COLS], mid_in: [F; T]) -> [F; T] {
    let mut st = mid_in;
    row[COL_PR_IN..COL_PR_IN + T].copy_from_slice(&st);
    for k in 0..13 {
        let yk = sbox7(st[0].add(RC_INT[13 + k]));
        row[COL_Y + k] = yk;
        st[0] = yk;
        apply_mi(&mut st);
    }
    let mut t_out = [[F::ZERO; T]; 4];
    for r in 0..4 {
        for j in 0..T {
            st[j] = sbox7(st[j].add(RC_FINAL[r][j]));
        }
        apply_me(&mut st);
        t_out[r] = st;
    }
    row[COL_T0..COL_T0 + T].copy_from_slice(&t_out[0]);
    row[COL_T1..COL_T1 + T].copy_from_slice(&t_out[1]);
    row[COL_T2..COL_T2 + T].copy_from_slice(&t_out[2]);
    t_out[3]
}

/// Execute `prog` (1-indexed `PC = 1..=prog.len()`, `PC = 0` = `HALT`) on `WCPU-128` (`4K` or `8K`)
/// and produce a complete, verified-by-construction `2^LOG_ROWS × 128` trace!
pub fn execute_wcpu128(
    profile: Wcpu128Profile,
    prog: &[Instr],
    advice: &Wcpu128Advice,
) -> Result<Wcpu128Trace, String> {
    let n_rows = profile.n_rows();
    let n_rom = profile.n_rom();
    let ram_rows = profile.ram_rows;
    let ram_slots = profile.ram_slots();
    let boot_start_row = profile.boot_start_row();
    let boot_blocks = profile.boot_blocks;
    let exec_start_row = profile.exec_start_row();
    if prog.len() > n_rom {
        return Err(format!(
            "WCPU-128 ROM len {} exceeds n_rom {} for {}",
            prog.len(),
            n_rom,
            profile.name
        ));
    }

    let mut rom_words: Vec<F> = prog.iter().map(pack_instr).collect();
    let nop_word = pack_instr(&Instr::nop());
    rom_words.resize(n_rom, nop_word);
    let rom_hash = compute_rom_hash_for_profile(profile, &rom_words);

    let mut rows = vec![[F::ZERO; N_COLS]; n_rows];
    let mut rom_mult = vec![0u64; n_rom + 1]; // 1-indexed 1..=n_rom
    let mut u10_mult = vec![0u64; U10_SIZE];
    let mut ram_val = vec![[F::ZERO; 3]; ram_slots];
    let mut ram_ts = vec![0u64; ram_slots];
    let mut pub_words = [F::ZERO; 16];
    let mut pub_seen = [false; 16];

    // ==================== 1. BOOT WINDOW ====================
    let mut rom_slot_loc = vec![(0usize, 0usize); n_rom + 1];
    let boot_final_s: [F; T];
    {
        let mut r = boot_start_row;
        let mut st = [F::ZERO; T];
        st[11] = DOMAIN_WCPU_ROM;
        for blk in 0..boot_blocks {
            let base_pc = blk * BOOT_RATE + 1;
            // sub = 0 (boot_emit0): emit w0..w3, absorb into S[0..4]
            {
                let row = &mut rows[r];
                row[0..T].copy_from_slice(&st);
                row[COL_PC] = F(base_pc as u64);
                row[COL_F1_A] = F((base_pc + 1) as u64);
                row[COL_F2_A] = F((base_pc + 2) as u64);
                row[COL_F3_A] = F((base_pc + 3) as u64);
                row[COL_TAG_F12] = TAG_ROM;
                let ws = [
                    rom_words[base_pc - 1],
                    rom_words[base_pc],
                    rom_words[base_pc + 1],
                    rom_words[base_pc + 2],
                ];
                row[COL_INSTR_PACK] = ws[0];
                row[COL_F1_V0] = ws[1];
                row[COL_F2_V0] = ws[2];
                row[COL_F3_V0] = ws[3];
                for k in 0..4 {
                    rom_slot_loc[base_pc + k] = (r, k);
                    st[k] = st[k].add(ws[k]);
                }
                r += 1;
            }
            // sub = 1 (boot_emit1): emit w4..w7, absorb into S[4..8]
            {
                let row = &mut rows[r];
                row[0..T].copy_from_slice(&st);
                row[COL_PC] = F((base_pc + 4) as u64);
                row[COL_F1_A] = F((base_pc + 5) as u64);
                row[COL_F2_A] = F((base_pc + 6) as u64);
                row[COL_F3_A] = F((base_pc + 7) as u64);
                row[COL_TAG_F12] = TAG_ROM;
                let ws = [
                    rom_words[base_pc + 3],
                    rom_words[base_pc + 4],
                    rom_words[base_pc + 5],
                    rom_words[base_pc + 6],
                ];
                row[COL_INSTR_PACK] = ws[0];
                row[COL_F1_V0] = ws[1];
                row[COL_F2_V0] = ws[2];
                row[COL_F3_V0] = ws[3];
                for k in 0..4 {
                    rom_slot_loc[base_pc + 4 + k] = (r, k);
                    st[4 + k] = st[4 + k].add(ws[k]);
                }
                r += 1;
            }
            // sub = 2 (boot_perm_a): Row-A of DM-GL16
            let mid = {
                let row = &mut rows[r];
                row[0..T].copy_from_slice(&st);
                row[COL_IS_PERM_A] = F::ONE;
                fill_perm_a_witness(row, st)
            };
            r += 1;
            // sub = 3 (boot_perm_b): Row-B of DM-GL16
            {
                let row = &mut rows[r];
                row[0..T].copy_from_slice(&mid);
                row[COL_IS_PERM_B] = F::ONE;
                st = fill_perm_b_witness(row, mid);
            }
            r += 1;
        }
        debug_assert_eq!(r, exec_start_row);
        debug_assert_eq!([st[0], st[1], st[2], st[3], st[4]], rom_hash);
        boot_final_s = st;
    }

    // ==================== 2. EXECUTION WINDOW (`512..n_rows`) ====================
    let mut s = boot_final_s;
    let mut r567 = [F::ZERO; 9]; // R5[0..3], R6[3..6], R7[6..9]
    let mut pc: usize = 1;
    let mut lc = F::ZERO;
    let mut ptr0 = F::ZERO;
    let mut ptr1 = F::ZERO;
    let mut adv_idx = 0usize;
    let mut m3_idx = 0usize;
    let mut push3_idx = 0usize;
    let mut abs11_idx = 0usize;
    // Live `TAG_BUF` store: `addr -> (val4: [F; 4], remaining_count: i64)` (verifies exact balance!)
    let mut buf_store: HashMap<u64, ([F; 4], i64)> = HashMap::new();
    let (bf8_c0, bf8_c1_1) = bf8_stage_consts();
    let mut halted_at: Option<usize> = None;
    let mut perms_executed = 0usize;
    // Track whether the previous row left `S[0..16]` unconstrained (from `M3_START` or `IS_PERM_B_DM`)
    // so we can pre-populate `[ch0, ch1, ch2, DOMAIN_NODE_3]` cleanly!
    let mut s_unlocked_from_row: Option<usize> = None;

    let get_ef = |s: &[F; T], r567: &[F; 9], k: usize| -> EF {
        if k < 5 {
            EF([s[3 * k], s[3 * k + 1], s[3 * k + 2]])
        } else {
            let o = 3 * (k - 5);
            EF([r567[o], r567[o + 1], r567[o + 2]])
        }
    };
    let set_ef = |s: &mut [F; T], r567: &mut [F; 9], k: usize, v: EF| {
        if k < 5 {
            s[3 * k] = v.0[0];
            s[3 * k + 1] = v.0[1];
            s[3 * k + 2] = v.0[2];
        } else {
            let o = 3 * (k - 5);
            r567[o] = v.0[0];
            r567[o + 1] = v.0[1];
            r567[o + 2] = v.0[2];
        }
    };

    let mut r = exec_start_row;
    while r < n_rows {
        let ins = if pc == 0 {
            if halted_at.is_none() {
                halted_at = Some(r);
            }
            Instr::halt()
        } else if pc <= prog.len() {
            prog[pc - 1]
        } else {
            Instr::nop()
        };

        let (cls, s0, s1) = ins.op.encoding();
        let rb0 = ins.reg & 1;
        let rb1 = (ins.reg >> 1) & 1;
        let is_mem = ins.mem_ld || ins.mem_st;
        if ins.mem_ld && ins.mem_st {
            return Err(format!("pc={} row={}: MEM_LD & MEM_ST both set", pc, r));
        }
        if is_mem && (cls == 2 || cls == 3 || ins.op == Op::Rot6 || (cls == 1 && rb1 == 1)) {
            return Err(format!("pc={} row={}: illegal RAM op on {:?} (rb1={})", pc, r, ins.op, rb1));
        }
        if matches!(ins.op, Op::Perm | Op::Merkle3Step) && r + 2 > n_rows {
            return Err(format!("row {}: {:?} needs 2 rows (n_rows={})", r, ins.op, n_rows));
        }

        // If executing `Merkle3Step`, prepare ordered `[ch0, ch1, ch2, DOMAIN_NODE_3]` from advice
        // and backfill it through any preceding `LOOP_DEC` / unlocked rows back to `s_unlocked_from_row`!
        let mut m3_trit = 0u8;
        if ins.op == Op::Merkle3Step {
            let adv = *advice
                .merkle_steps
                .get(m3_idx)
                .ok_or_else(|| format!("missing Merkle3Advice at step {}", m3_idx))?;
            m3_idx += 1;
            if adv.trit > 2 {
                return Err(format!("invalid Merkle3 trit {}", adv.trit));
            }
            m3_trit = adv.trit;
            let cur: Digest5 = [r567[0], r567[1], r567[2], r567[3], r567[4]];
            let children = match adv.trit {
                0 => [cur, adv.sib0, adv.sib1],
                1 => [adv.sib0, cur, adv.sib1],
                _ => [adv.sib0, adv.sib1, cur],
            };
            let mut m3_s = [F::ZERO; T];
            m3_s[0..5].copy_from_slice(&children[0]);
            m3_s[5..10].copy_from_slice(&children[1]);
            m3_s[10..15].copy_from_slice(&children[2]);
            m3_s[15] = DOMAIN_NODE_3;
            let unlock_start = s_unlocked_from_row.ok_or_else(|| {
                format!(
                    "row {} pc={}: Merkle3Step must follow M3_START or previous Merkle3Step!",
                    r, pc
                )
            })?;
            for back_r in unlock_start..r {
                rows[back_r][0..T].copy_from_slice(&m3_s);
            }
            s = m3_s;
            s_unlocked_from_row = None;
        }

        let is_perm_a = matches!(ins.op, Op::Perm | Op::Merkle3Step);
        let row = &mut rows[r];
        row[0..T].copy_from_slice(&s);
        row[COL_R5..COL_R5 + 9].copy_from_slice(&r567);
        row[COL_PC] = F(pc as u64);
        row[COL_LC] = lc;
        row[COL_PTR0] = ptr0;
        row[COL_PTR1] = ptr1;
        row[COL_IS_PERM_A] = if is_perm_a { F::ONE } else { F::ZERO };
        row[COL_C_ALU] = if cls == 0 { F::ONE } else { F::ZERO };
        row[COL_C_BF] = if cls == 1 { F::ONE } else { F::ZERO };
        row[COL_C_DM] = if cls == 2 { F::ONE } else { F::ZERO };
        row[COL_OP_S0] = F(s0 as u64);
        row[COL_OP_S1] = F(s1 as u64);
        row[COL_RB0] = F(rb0 as u64);
        row[COL_RB1] = F(rb1 as u64);
        row[COL_IMM] = ins.imm;
        row[COL_INSTR_PACK] = pack_instr(&ins);
        row[COL_MEM_LD] = if ins.mem_ld { F::ONE } else { F::ZERO };
        row[COL_MEM_ST] = if ins.mem_st { F::ONE } else { F::ZERO };
        row[COL_USE_PTR1] = if ins.use_ptr1 { F::ONE } else { F::ZERO };
        row[COL_INC_PTR] = if ins.inc_ptr { F::ONE } else { F::ZERO };

        if ins.op != Op::Halt {
            if pc == 0 || pc > n_rom {
                return Err(format!("PC {} out of ROM bounds 1..={}", pc, n_rom));
            }
            rom_mult[pc] += 1;
            row[COL_M0] = F(P - 1);
        }

        let cur_r: [EF; 8] = std::array::from_fn(|k| get_ef(&s, &r567, k));

        // Parallel VLIW RAM LOAD / STORE (only on non-perm CPU rows!)
        let mut loaded_val: Option<EF> = None;
        if is_mem {
            let ptr_v = if ins.use_ptr1 { ptr1 } else { ptr0 };
            let addr_u64 = if ins.op == Op::BfStep {
                ptr_v.0
            } else {
                ptr_v.add(ins.imm).0
            };
            if addr_u64 >= ram_slots as u64 {
                return Err(format!("RAM addr {} >= {} at row {}", addr_u64, ram_slots, r));
            }
            let addr = addr_u64 as usize;
            let prev_v = ram_val[addr];
            let prev_ts = ram_ts[addr];
            let dt = (r as u64)
                .checked_sub(prev_ts)
                .ok_or_else(|| format!("RAM ts regression at addr {} row {}", addr, r))?;
            if dt >= 16384 {
                return Err(format!("RAM dt {} >= 16384 at addr {} row {}", dt, addr, r));
            }
            let dt_lo = (dt & 0x3ff) as usize;
            u10_mult[dt_lo] += 1;

            let new_v = if ins.mem_st { cur_r[0].0 } else { prev_v };
            row[COL_TAG_F12] = TAG_RAM;
            row[COL_F1_A] = F(addr_u64);
            row[COL_F1_V0] = prev_v[0];
            row[COL_F1_V1] = prev_v[1];
            row[COL_F1_V2] = prev_v[2];
            row[COL_F1_TS] = F(prev_ts);
            row[COL_F2_A] = F(addr_u64);
            row[COL_F2_V0] = new_v[0];
            row[COL_F2_V1] = new_v[1];
            row[COL_F2_V2] = new_v[2];
            row[COL_F2_TS] = F((r + 1) as u64);
            row[COL_F3_A] = F(dt_lo as u64);
            row[COL_U11_B0] = F((dt >> 10) & 1);
            row[COL_U11_B1] = F((dt >> 11) & 1);
            row[COL_U11_B2] = F((dt >> 12) & 1);
            row[COL_AUX_B1] = F((dt >> 13) & 1);
            row[COL_M1] = F(P - 1);
            row[COL_M2] = F::ONE;
            row[COL_M3] = F(P - 1);

            ram_val[addr] = new_v;
            ram_ts[addr] = (r + 1) as u64;
            if ins.mem_ld {
                loaded_val = Some(EF(prev_v));
            }
            if ins.inc_ptr {
                if ins.use_ptr1 {
                    ptr1 = ptr1.add(F::ONE);
                } else {
                    ptr0 = ptr0.add(F::ONE);
                }
            }
        }

        // Execute opcode
        match ins.op {
            Op::Fma => {
                set_ef(&mut s, &mut r567, 0, cur_r[1].mul(cur_r[2]).add(cur_r[0]));
                pc += 1;
            }
            Op::Add => {
                set_ef(&mut s, &mut r567, 0, cur_r[1].add(cur_r[2]));
                pc += 1;
            }
            Op::Sub => {
                set_ef(&mut s, &mut r567, 0, cur_r[1].sub(cur_r[2]));
                pc += 1;
            }
            Op::Mul => {
                set_ef(&mut s, &mut r567, 0, cur_r[1].mul(cur_r[2]));
                pc += 1;
            }
            Op::NopMisc => {
                if rb0 == 1 && rb1 == 0 && !ins.mem_ld {
                    // EQ_STEP: R0 <- R0 * (1 - R1 - R2 + 2 * R1 * R2)
                    let p = cur_r[1].mul(cur_r[2]);
                    let term = EF::ONE.sub(cur_r[1]).sub(cur_r[2]).add(p.add(p));
                    set_ef(&mut s, &mut r567, 0, cur_r[0].mul(term));
                } else if rb1 == 1 && rb0 == 0 {
                    // ASSERT_ZERO / ASSERT_EQ_PTR0 / ASSERT_R56_EQ_R12 / ASSERT_R1_EQ_PTR0
                    if !ins.inc_ptr {
                        let target = if ins.use_ptr1 {
                            EF::from_base(ptr0)
                        } else {
                            EF::ZERO
                        };
                        if cur_r[0] != target {
                            return Err(format!(
                                "ASSERT failed at pc={} row={}: R0={:?} != {:?}",
                                pc, r, cur_r[0], target
                            ));
                        }
                    } else if !ins.use_ptr1 {
                        if cur_r[5] != cur_r[1] || cur_r[6] != cur_r[2] {
                            return Err(format!(
                                "ASSERT_R56_EQ_R12 failed at pc={} row={}: (R5,R6) != (R1,R2)",
                                pc, r
                            ));
                        }
                    } else {
                        let target = EF::from_base(ptr0);
                        if cur_r[1] != target {
                            return Err(format!(
                                "ASSERT_R1_EQ_PTR0 failed at pc={} row={}: R1={:?} != {:?}",
                                pc, r, cur_r[1], target
                            ));
                        }
                    }
                } else if rb0 == 1 && rb1 == 1 {
                    // BUF_POP2_BF_PUSH: pop v0, v1 from 2048+PTR0, +1; out = (v0+v1) + (R3*imm)*(v0-v1)
                    let a0 = BUF_ADDR_BASE + ptr0.0;
                    let a1 = a0 + 1;
                    let pop_one = |store: &mut HashMap<u64, ([F; 4], i64)>, addr: u64| -> Result<EF, String> {
                        let entry = store.get_mut(&addr).ok_or_else(|| {
                            format!("BUF_POP2_BF missing addr {} at row {}", addr, r)
                        })?;
                        if entry.1 <= 0 {
                            return Err(format!("BUF_POP2_BF underflow at addr {} row {}", addr, r));
                        }
                        if entry.0[3] != F::ZERO {
                            return Err(format!("BUF_POP2_BF non-zero TS at addr {} row {}", addr, r));
                        }
                        entry.1 -= 1;
                        Ok(EF([entry.0[0], entry.0[1], entry.0[2]]))
                    };
                    let v0 = pop_one(&mut buf_store, a0)?;
                    let v1 = pop_one(&mut buf_store, a1)?;
                    let out = v0.add(v1).add(v0.sub(v1).mul(cur_r[3].scale(ins.imm)));
                    row[COL_TAG_F12] = TAG_BUF;
                    row[COL_F1_A] = F(a0);
                    row[COL_F1_V0..COL_F1_V0 + 3].copy_from_slice(&v0.0);
                    row[COL_F1_TS] = F::ZERO;
                    row[COL_F2_A] = F(a1);
                    row[COL_F2_V0..COL_F2_V0 + 3].copy_from_slice(&v1.0);
                    row[COL_F2_TS] = F::ZERO;
                    row[COL_M1] = F(P - 1);
                    row[COL_M2] = F(P - 1);
                    if ins.use_ptr1 {
                        // Write to R0
                        set_ef(&mut s, &mut r567, 0, out);
                    } else {
                        // Push via F3 to 2048 + PTR1
                        let a_out = BUF_ADDR_BASE + ptr1.0;
                        row[COL_F3_A] = F(a_out);
                        row[COL_F3_V0..COL_F3_V0 + 3].copy_from_slice(&out.0);
                        row[COL_F3_TS] = F::ZERO;
                        row[COL_M3] = F::ONE;
                        let val4 = [out.0[0], out.0[1], out.0[2], F::ZERO];
                        let ent = buf_store.entry(a_out).or_insert((val4, 0));
                        if ent.1 > 0 && ent.0 != val4 {
                            return Err(format!("BUF_POP2_BF overwrite mismatch at addr {}", a_out));
                        }
                        ent.0 = val4;
                        ent.1 += 1;
                    }
                    if ins.inc_ptr {
                        ptr0 = ptr0.add(F(2));
                        if !ins.use_ptr1 {
                            ptr1 = ptr1.add(F::ONE);
                        }
                    }
                }
                pc += 1;
            }
            Op::BfStep => {
                if rb1 == 0 {
                    let sum = cur_r[1].add(cur_r[2]);
                    let diff = cur_r[1].sub(cur_r[2]);
                    let rw = cur_r[3].scale(ins.imm);
                    set_ef(&mut s, &mut r567, 0, sum.add(diff.mul(rw)));
                } else if rb0 == 0 {
                    // MLE_PAIR: pop v0, v1 from 2048+PTR0, +1; out = v0 + R3 * v1
                    let a0 = BUF_ADDR_BASE + ptr0.0;
                    let a1 = a0 + 1;
                    let pop_one = |store: &mut HashMap<u64, ([F; 4], i64)>, addr: u64| -> Result<EF, String> {
                        let entry = store.get_mut(&addr).ok_or_else(|| {
                            format!("MLE_PAIR missing addr {} at row {}", addr, r)
                        })?;
                        if entry.1 <= 0 {
                            return Err(format!("MLE_PAIR underflow at addr {} row {}", addr, r));
                        }
                        if entry.0[3] != F::ZERO {
                            return Err(format!("MLE_PAIR non-zero TS at addr {} row {}", addr, r));
                        }
                        entry.1 -= 1;
                        Ok(EF([entry.0[0], entry.0[1], entry.0[2]]))
                    };
                    let v0 = pop_one(&mut buf_store, a0)?;
                    let v1 = pop_one(&mut buf_store, a1)?;
                    let out = v0.add(v1.mul(cur_r[3]));
                    row[COL_TAG_F12] = TAG_BUF;
                    row[COL_F1_A] = F(a0);
                    row[COL_F1_V0..COL_F1_V0 + 3].copy_from_slice(&v0.0);
                    row[COL_F1_TS] = F::ZERO;
                    row[COL_F2_A] = F(a1);
                    row[COL_F2_V0..COL_F2_V0 + 3].copy_from_slice(&v1.0);
                    row[COL_F2_TS] = F::ZERO;
                    row[COL_M1] = F(P - 1);
                    row[COL_M2] = F(P - 1);
                    if ins.use_ptr1 {
                        set_ef(&mut s, &mut r567, 0, out);
                    } else {
                        let a_out = BUF_ADDR_BASE + ptr1.0;
                        row[COL_F3_A] = F(a_out);
                        row[COL_F3_V0..COL_F3_V0 + 3].copy_from_slice(&out.0);
                        row[COL_F3_TS] = F::ZERO;
                        row[COL_M3] = F::ONE;
                        let val4 = [out.0[0], out.0[1], out.0[2], F::ZERO];
                        let ent = buf_store.entry(a_out).or_insert((val4, 0));
                        if ent.1 > 0 && ent.0 != val4 {
                            return Err(format!("MLE_PAIR overwrite mismatch at addr {}", a_out));
                        }
                        ent.0 = val4;
                        ent.1 += 1;
                    }
                    if ins.inc_ptr {
                        ptr0 = ptr0.add(F(2));
                        if !ins.use_ptr1 {
                            ptr1 = ptr1.add(F::ONE);
                        }
                    }
                } else {
                    // SC2_STEP: R0 = claim, R1 = r, R5 = c0, R6 = c2 -> c1 = R0 - 2*R5 - R6; t = c1 + r*c2; R0 = c0 + r*t
                    let c1 = cur_r[0].sub(cur_r[5].add(cur_r[5])).sub(cur_r[6]);
                    let t = c1.add(cur_r[1].mul(cur_r[6]));
                    row[COL_SCR..COL_SCR + 3].copy_from_slice(&t.0);
                    set_ef(&mut s, &mut r567, 0, cur_r[5].add(cur_r[1].mul(t)));
                }
                pc += 1;
            }
            Op::Rot6 => {
                if rb1 == 0 {
                    set_ef(&mut s, &mut r567, 0, cur_r[7]);
                    set_ef(&mut s, &mut r567, 3, cur_r[0]);
                    set_ef(&mut s, &mut r567, 4, cur_r[3]);
                    set_ef(&mut s, &mut r567, 5, cur_r[4]);
                    set_ef(&mut s, &mut r567, 6, cur_r[5]);
                    set_ef(&mut s, &mut r567, 7, cur_r[6]);
                } else {
                    // U_POW_INV (`rb0 = is_k5`)
                    let y = cur_r[7].0[0];
                    let u = cur_r[0].0[0];
                    let y2 = y.square();
                    let y4 = y2.square();
                    let y8 = y4.square();
                    let y16 = y8.square();
                    let y32 = y16.square();
                    let u2 = u.square();
                    let u4 = u2.square();
                    let y_pow = if rb0 == 1 { y32 } else { y16 };
                    if y_pow.mul(u) != F::ONE {
                        return Err(format!(
                            "U_POW_INV failed at pc={} row={}: y^{} * u != 1",
                            pc,
                            r,
                            if rb0 == 1 { 32 } else { 16 }
                        ));
                    }
                    row[COL_SCR] = y2;
                    row[COL_SCR + 1] = y4;
                    row[COL_SCR + 2] = y8;
                    row[COL_SCR + 3] = y16;
                    row[COL_SCR + 4] = y32;
                    row[COL_SCR + 5] = u2;
                    row[COL_SCR + 6] = u4;
                    set_ef(&mut s, &mut r567, 0, EF::ONE);
                    set_ef(&mut s, &mut r567, 1, EF([u, u2, u4]));
                    set_ef(&mut s, &mut r567, 3, EF::from_base(y));
                    set_ef(&mut s, &mut r567, 4, EF::from_base(y2));
                    set_ef(&mut s, &mut r567, 5, EF::from_base(y4));
                    set_ef(&mut s, &mut r567, 6, EF::from_base(y8));
                    set_ef(&mut s, &mut r567, 7, EF::from_base(y16));
                }
                pc += 1;
            }
            Op::SetR0 => {
                if rb1 == 0 {
                    if rb0 == 0 {
                        set_ef(&mut s, &mut r567, 0, EF::from_base(ins.imm));
                    } else {
                        let v = *advice
                            .adv_ef
                            .get(adv_idx)
                            .ok_or_else(|| format!("missing ADV_EF at idx {} row {}", adv_idx, r))?;
                        adv_idx += 1;
                        set_ef(&mut s, &mut r567, 0, v);
                    }
                } else if rb0 == 0 {
                    // ABS11_PACK4 (chunk = use_ptr1 | (inc_ptr << 1))
                    let chunk = (ins.use_ptr1 as u8) | ((ins.inc_ptr as u8) << 1);
                    let a = *advice
                        .abs11_chunks
                        .get(abs11_idx)
                        .ok_or_else(|| format!("missing abs11_chunks at idx {} row {}", abs11_idx, r))?;
                    abs11_idx += 1;
                    row[COL_TAG_F12] = TAG_BUF;
                    let push4 = |store: &mut HashMap<u64, ([F; 4], i64)>, addr: u64, val4: [F; 4]| -> Result<(), String> {
                        let ent = store.entry(addr).or_insert((val4, 0));
                        if ent.1 > 0 && ent.0 != val4 {
                            return Err(format!("ABS11_PACK4 overwrite mismatch at addr {}", addr));
                        }
                        ent.0 = val4;
                        ent.1 += 1;
                        Ok(())
                    };
                    let base = BUF_ADDR_BASE + ptr0.0;
                    match chunk {
                        0 => {
                            let t0 = [a[0], a[1], a[2], a[3]];
                            let t1 = [a[4], a[5], a[6], a[7]];
                            row[COL_F1_A] = F(base);
                            row[COL_F1_V0..COL_F1_V0 + 4].copy_from_slice(&t0);
                            row[COL_F2_A] = F(base + 1);
                            row[COL_F2_V0..COL_F2_V0 + 4].copy_from_slice(&t1);
                            row[COL_M1] = F::ONE;
                            row[COL_M2] = F::ONE;
                            row[COL_SCR] = a[8];
                            row[COL_SCR + 1] = a[9];
                            row[COL_SCR + 2] = a[10];
                            push4(&mut buf_store, base, t0)?;
                            push4(&mut buf_store, base + 1, t1)?;
                            for j in 0..11 {
                                s[j] = s[j].add(a[j]);
                            }
                            r567[0] = a[8];
                            r567[1] = a[9];
                            r567[2] = a[10];
                            ptr0 = ptr0.add(F(2));
                        }
                        1 => {
                            let t0 = [r567[0], r567[1], r567[2], a[0]];
                            let t1 = [a[1], a[2], a[3], a[4]];
                            let t2 = [a[5], a[6], a[7], a[8]];
                            row[COL_F1_A] = F(base);
                            row[COL_F1_V0..COL_F1_V0 + 4].copy_from_slice(&t0);
                            row[COL_F2_A] = F(base + 1);
                            row[COL_F2_V0..COL_F2_V0 + 4].copy_from_slice(&t1);
                            row[COL_F3_A] = F(base + 2);
                            row[COL_F3_V0..COL_F3_V0 + 4].copy_from_slice(&t2);
                            row[COL_M1] = F::ONE;
                            row[COL_M2] = F::ONE;
                            row[COL_M3] = F::ONE;
                            row[COL_SCR] = a[9];
                            row[COL_SCR + 1] = a[10];
                            push4(&mut buf_store, base, t0)?;
                            push4(&mut buf_store, base + 1, t1)?;
                            push4(&mut buf_store, base + 2, t2)?;
                            for j in 0..11 {
                                s[j] = s[j].add(a[j]);
                            }
                            r567[0] = a[9];
                            r567[1] = a[10];
                            r567[2] = F::ZERO;
                            ptr0 = ptr0.add(F(3));
                        }
                        2 => {
                            let t0 = [r567[0], r567[1], a[0], a[1]];
                            let t1 = [a[2], a[3], a[4], a[5]];
                            let t2 = [a[6], a[7], a[8], a[9]];
                            row[COL_F1_A] = F(base);
                            row[COL_F1_V0..COL_F1_V0 + 4].copy_from_slice(&t0);
                            row[COL_F2_A] = F(base + 1);
                            row[COL_F2_V0..COL_F2_V0 + 4].copy_from_slice(&t1);
                            row[COL_F3_A] = F(base + 2);
                            row[COL_F3_V0..COL_F3_V0 + 4].copy_from_slice(&t2);
                            row[COL_M1] = F::ONE;
                            row[COL_M2] = F::ONE;
                            row[COL_M3] = F::ONE;
                            row[COL_SCR] = a[10]; // salt[0]
                            push4(&mut buf_store, base, t0)?;
                            push4(&mut buf_store, base + 1, t1)?;
                            push4(&mut buf_store, base + 2, t2)?;
                            for j in 0..11 {
                                s[j] = s[j].add(a[j]);
                            }
                            ptr0 = ptr0.add(F(3));
                        }
                        _ => {
                            // chunk 3: absorb salt[1] into S[0]
                            row[COL_SCR] = a[0];
                            s[0] = s[0].add(a[0]);
                        }
                    }
                } else {
                    // BF_BASE8_TO_1 (`rb1=1, rb0=1`)
                    let a0 = BUF_ADDR_BASE + ptr0.0;
                    let a1 = a0 + 1;
                    let pop4 = |store: &mut HashMap<u64, ([F; 4], i64)>, addr: u64| -> Result<[F; 4], String> {
                        let ent = store.get_mut(&addr).ok_or_else(|| {
                            format!("BF_BASE8_TO_1 missing addr {} at row {}", addr, r)
                        })?;
                        if ent.1 <= 0 {
                            return Err(format!("BF_BASE8_TO_1 underflow at addr {} row {}", addr, r));
                        }
                        ent.1 -= 1;
                        Ok(ent.0)
                    };
                    let t0 = pop4(&mut buf_store, a0)?;
                    let t1 = pop4(&mut buf_store, a1)?;
                    let v = [t0[0], t0[1], t0[2], t0[3], t1[0], t1[1], t1[2], t1[3]];
                    let imm = ins.imm;
                    let imm2 = imm.square();
                    let imm4 = imm2.square();
                    let tw0_imm = cur_r[3].scale(imm);
                    let mut e = [EF::ZERO; 4];
                    for j in 0..4 {
                        let s0 = v[2 * j].add(v[2 * j + 1]);
                        let d0 = v[2 * j].sub(v[2 * j + 1]);
                        e[j] = tw0_imm.scale(d0.mul(bf8_c0[j])).add_base(s0);
                    }
                    let tw1_rot = cur_r[4].scale(imm2);
                    let c0 = e[0].add(e[1]).add(e[0].sub(e[1]).mul(tw1_rot));
                    let c1 = e[2].add(e[3]).add(e[2].sub(e[3]).mul(tw1_rot.scale(bf8_c1_1)));
                    let tw2_rot = cur_r[5].scale(imm4);
                    let out = c0.add(c1).add(c0.sub(c1).mul(tw2_rot));

                    let a_out = BUF_ADDR_BASE + ptr1.0;
                    row[COL_TAG_F12] = TAG_BUF;
                    row[COL_F1_A] = F(a0);
                    row[COL_F1_V0..COL_F1_V0 + 4].copy_from_slice(&t0);
                    row[COL_F2_A] = F(a1);
                    row[COL_F2_V0..COL_F2_V0 + 4].copy_from_slice(&t1);
                    row[COL_F3_A] = F(a_out);
                    row[COL_F3_V0..COL_F3_V0 + 3].copy_from_slice(&out.0);
                    row[COL_F3_TS] = F::ZERO;
                    row[COL_M1] = F(P - 1);
                    row[COL_M2] = F(P - 1);
                    row[COL_M3] = F::ONE;
                    row[COL_SCR..COL_SCR + 3].copy_from_slice(&tw0_imm.0);
                    for j in 0..4 {
                        row[COL_SCR + 3 + 3 * j..COL_SCR + 6 + 3 * j].copy_from_slice(&e[j].0);
                    }
                    row[COL_SCR + 15..COL_SCR + 18].copy_from_slice(&tw1_rot.0);
                    row[COL_SCR + 18..COL_SCR + 21].copy_from_slice(&c0.0);
                    row[COL_SCR + 21..COL_SCR + 24].copy_from_slice(&c1.0);
                    row[COL_SCR + 24] = imm2;
                    row[COL_SCR + 25..COL_SCR + 28].copy_from_slice(&tw2_rot.0);

                    let val4 = [out.0[0], out.0[1], out.0[2], F::ZERO];
                    let ent = buf_store.entry(a_out).or_insert((val4, 0));
                    if ent.1 > 0 && ent.0 != val4 {
                        return Err(format!("BF_BASE8_TO_1 overwrite mismatch at addr {}", a_out));
                    }
                    ent.0 = val4;
                    ent.1 += 1;

                    if ins.inc_ptr {
                        ptr0 = ptr0.add(F(2));
                        ptr1 = ptr1.add(F::ONE);
                    }
                }
                pc += 1;
            }
            Op::Perm => {
                let is_dm = rb0 == 1;
                let s_orig = s;
                let mid = fill_perm_a_witness(row, s_orig);
                if is_dm {
                    r567[0..5].copy_from_slice(&s_orig[0..5]);
                }
                pc += 1;
                r += 1;
                // Row-B (`IS_PERM_B = 1` or `IS_PERM_B_DM = 1`)
                let row_b = &mut rows[r];
                row_b[0..T].copy_from_slice(&mid);
                row_b[COL_R5..COL_R5 + 9].copy_from_slice(&r567);
                row_b[COL_PC] = F(pc as u64);
                row_b[COL_LC] = lc;
                row_b[COL_PTR0] = ptr0;
                row_b[COL_PTR1] = ptr1;
                if is_dm {
                    row_b[COL_IS_PERM_B_DM] = F::ONE;
                } else {
                    row_b[COL_IS_PERM_B] = F::ONE;
                }
                let final_s = fill_perm_b_witness(row_b, mid);
                if is_dm {
                    for j in 0..5 {
                        r567[j] = final_s[j].add(r567[j]);
                    }
                    s = [F::ZERO; T];
                    s_unlocked_from_row = Some(r + 1);
                } else {
                    s = final_s;
                    s_unlocked_from_row = None;
                }
                perms_executed += 1;
            }
            Op::DmAbsorb => {
                if rb1 == 0 {
                    if rb0 == 0 {
                        for i in 0..9 {
                            s[i] = s[i].add(r567[i]);
                        }
                        s_unlocked_from_row = None;
                    } else {
                        // M3_START: copy S[0..5] -> R5[0..3], R6[0..2], unlock nxt[0..16]
                        r567[0..5].copy_from_slice(&s[0..5]);
                        s = [F::ZERO; T];
                        s_unlocked_from_row = Some(r + 1);
                    }
                } else if rb0 == 0 {
                    // BUF_PUSH3_ABS: absorb 3 advice EFs into S[0..9] + push to TAG_BUF with mult = imm
                    let vals = *advice
                        .buf_push3
                        .get(push3_idx)
                        .ok_or_else(|| format!("missing buf_push3 at idx {} row {}", push3_idx, r))?;
                    push3_idx += 1;
                    let p_sel = if ins.use_ptr1 { ptr1 } else { ptr0 };
                    let base = BUF_ADDR_BASE + p_sel.0;
                    let mult = ins.imm.0;
                    row[COL_TAG_F12] = TAG_BUF;
                    row[COL_F1_A] = F(base);
                    row[COL_F1_V0..COL_F1_V0 + 3].copy_from_slice(&vals[0].0);
                    row[COL_F1_TS] = F::ZERO;
                    row[COL_F2_A] = F(base + 1);
                    row[COL_F2_V0..COL_F2_V0 + 3].copy_from_slice(&vals[1].0);
                    row[COL_F2_TS] = F::ZERO;
                    row[COL_F3_A] = F(base + 2);
                    row[COL_F3_V0..COL_F3_V0 + 3].copy_from_slice(&vals[2].0);
                    row[COL_F3_TS] = F::ZERO;
                    row[COL_M1] = ins.imm;
                    row[COL_M2] = ins.imm;
                    row[COL_M3] = ins.imm;
                    for k in 0..3 {
                        for l in 0..3 {
                            s[3 * k + l] = s[3 * k + l].add(vals[k].0[l]);
                        }
                        if mult > 0 {
                            let val4 = [vals[k].0[0], vals[k].0[1], vals[k].0[2], F::ZERO];
                            let ent = buf_store.entry(base + k as u64).or_insert((val4, 0));
                            if ent.1 > 0 && ent.0 != val4 {
                                return Err(format!("BUF_PUSH3_ABS overwrite mismatch at addr {}", base + k as u64));
                            }
                            ent.0 = val4;
                            ent.1 += mult as i64;
                        }
                    }
                    if ins.inc_ptr {
                        if ins.use_ptr1 {
                            ptr1 = ptr1.add(F(3));
                        } else {
                            ptr0 = ptr0.add(F(3));
                        }
                    }
                    s_unlocked_from_row = None;
                } else {
                    // BUF_POP3 (mode = imm ∈ {0, 1, 2})
                    let mode = ins.imm.0;
                    if mode > 2 {
                        return Err(format!("invalid BUF_POP3 mode {} at row {}", mode, r));
                    }
                    let p_sel = if ins.use_ptr1 { ptr1 } else { ptr0 };
                    let base = BUF_ADDR_BASE + p_sel.0;
                    let mut vs = [EF::ZERO; 3];
                    for k in 0..3 {
                        let addr = base + k as u64;
                        let ent = buf_store.get_mut(&addr).ok_or_else(|| {
                            format!("BUF_POP3 missing addr {} at row {}", addr, r)
                        })?;
                        if ent.1 <= 0 {
                            return Err(format!("BUF_POP3 underflow at addr {} row {}", addr, r));
                        }
                        if ent.0[3] != F::ZERO {
                            return Err(format!("BUF_POP3 non-zero TS at addr {} row {}", addr, r));
                        }
                        ent.1 -= 1;
                        vs[k] = EF([ent.0[0], ent.0[1], ent.0[2]]);
                    }
                    row[COL_TAG_F12] = TAG_BUF;
                    row[COL_F1_A] = F(base);
                    row[COL_F1_V0..COL_F1_V0 + 3].copy_from_slice(&vs[0].0);
                    row[COL_F1_TS] = F::ZERO;
                    row[COL_F2_A] = F(base + 1);
                    row[COL_F2_V0..COL_F2_V0 + 3].copy_from_slice(&vs[1].0);
                    row[COL_F2_TS] = F::ZERO;
                    row[COL_F3_A] = F(base + 2);
                    row[COL_F3_V0..COL_F3_V0 + 3].copy_from_slice(&vs[2].0);
                    row[COL_F3_TS] = F::ZERO;
                    row[COL_M1] = F(P - 1);
                    row[COL_M2] = F(P - 1);
                    row[COL_M3] = F(P - 1);
                    row[COL_AUX_B1] = if mode == 1 { F::ONE } else { F::ZERO };
                    row[COL_AUX_B2] = if mode == 2 { F::ONE } else { F::ZERO };
                    match mode {
                        0 => {
                            // BUF_POP_R567: load into R5, R6, R7
                            set_ef(&mut s, &mut r567, 5, vs[0]);
                            set_ef(&mut s, &mut r567, 6, vs[1]);
                            set_ef(&mut s, &mut r567, 7, vs[2]);
                        }
                        1 => {
                            // BUF_POP_HORNER3: R0 <- ((R0*R3 + v0)*R3 + v1)*R3 + v2, R4 += v0 + v1 + v2
                            let h1 = cur_r[0].mul(cur_r[3]).add(vs[0]);
                            let h2 = h1.mul(cur_r[3]).add(vs[1]);
                            let h3 = h2.mul(cur_r[3]).add(vs[2]);
                            row[COL_SCR..COL_SCR + 3].copy_from_slice(&h1.0);
                            row[COL_SCR + 3..COL_SCR + 6].copy_from_slice(&h2.0);
                            set_ef(&mut s, &mut r567, 0, h3);
                            set_ef(&mut s, &mut r567, 4, cur_r[4].add(vs[0]).add(vs[1]).add(vs[2]));
                        }
                        _ => {
                            // BUF_POP_EQ_BASE3: R0 <- R0 * prod eq(v_k, R1[k]), R1 <- [u2^2, u2^4, u2^8]
                            let u = cur_r[1].0;
                            let mut es = [EF::ZERO; 3];
                            for k in 0..3 {
                                let two_u_m1 = u[k].add(u[k]).sub(F::ONE);
                                let om_u = F::ONE.sub(u[k]);
                                es[k] = vs[k].scale(two_u_m1).add_base(om_u);
                            }
                            let t01 = cur_r[0].mul(es[0]);
                            let t012 = t01.mul(es[1]);
                            let out = t012.mul(es[2]);
                            row[COL_SCR..COL_SCR + 3].copy_from_slice(&t01.0);
                            row[COL_SCR + 3..COL_SCR + 6].copy_from_slice(&t012.0);
                            row[COL_SCR + 6..COL_SCR + 9].copy_from_slice(&es[0].0);
                            row[COL_SCR + 9..COL_SCR + 12].copy_from_slice(&es[1].0);
                            row[COL_SCR + 12..COL_SCR + 15].copy_from_slice(&es[2].0);
                            set_ef(&mut s, &mut r567, 0, out);
                            let u8 = u[2].square();
                            let u16 = u8.square();
                            let u32 = u16.square();
                            set_ef(&mut s, &mut r567, 1, EF([u8, u16, u32]));
                        }
                    }
                    if ins.inc_ptr {
                        if ins.use_ptr1 {
                            ptr1 = ptr1.add(F(3));
                        } else {
                            ptr0 = ptr0.add(F(3));
                        }
                    }
                    s_unlocked_from_row = None;
                }
                pc += 1;
            }
            Op::Merkle3Step => {
                let t0_f = if m3_trit == 1 { F::ONE } else { F::ZERO };
                let t1_f = if m3_trit == 2 { F::ONE } else { F::ZERO };
                row[COL_M3_T0] = t0_f;
                row[COL_M3_T1] = t1_f;
                let s_orig = s;
                let mid = fill_perm_a_witness(row, s_orig);
                // Save ch0[0..5] into R5[0..3], R6[0..2] for Row-B Davies-Meyer feed-forward
                r567[0..5].copy_from_slice(&s_orig[0..5]);
                // Update R7[0] = y_base_inv * w^{trit}, R7[1] = w^3
                let w_cur = r567[7]; // R7[1]
                let w2 = w_cur.square();
                let w3 = w2.mul(w_cur);
                let fac = match m3_trit {
                    0 => F::ONE,
                    1 => w_cur,
                    _ => w2,
                };
                r567[6] = r567[6].mul(fac); // R7[0]
                r567[7] = w3; // R7[1]
                // Update PTR0 += trit * PTR1, PTR1 *= 3
                ptr0 = ptr0.add(F(m3_trit as u64).mul(ptr1));
                ptr1 = ptr1.mul(F(3));
                pc += 1;
                r += 1;
                // Row-B (`IS_PERM_B_DM = 1`)
                let row_b = &mut rows[r];
                row_b[0..T].copy_from_slice(&mid);
                row_b[COL_R5..COL_R5 + 9].copy_from_slice(&r567);
                row_b[COL_PC] = F(pc as u64);
                row_b[COL_LC] = lc;
                row_b[COL_PTR0] = ptr0;
                row_b[COL_PTR1] = ptr1;
                row_b[COL_IS_PERM_B_DM] = F::ONE;
                let final_s = fill_perm_b_witness(row_b, mid);
                for j in 0..5 {
                    r567[j] = final_s[j].add(r567[j]);
                }
                s = [F::ZERO; T];
                s_unlocked_from_row = Some(r + 1);
                perms_executed += 1;
            }
            Op::SetScalar => {
                if !ins.use_ptr1 {
                    match (rb0, rb1) {
                        (0, 0) => s[15] = ins.imm,
                        (1, 0) => lc = ins.imm,
                        (0, 1) => ptr0 = ins.imm,
                        _ => ptr1 = ins.imm,
                    }
                } else {
                    // SPONGE_CTL
                    match (rb0, rb1) {
                        (0, 0) => {
                            // SPONGE_INIT_LEAF(imm)
                            s = [F::ZERO; T];
                            s[11] = DOMAIN_LEAF;
                            s[12] = ins.imm;
                        }
                        (1, 0) => {
                            // SPONGE_INIT_FS
                            s = [F::ZERO; T];
                            s[0..4].copy_from_slice(&DOMAIN_FS_IN);
                        }
                        (0, 1) => {
                            // SPONGE_ZERO
                            s = [F::ZERO; T];
                        }
                        _ => {
                            // SQUEEZE_R567
                            r567[0..9].copy_from_slice(&s[0..9]);
                        }
                    }
                }
                pc += 1;
            }
            Op::RangeU11 => {
                if cur_r[0].0[1] != F::ZERO || cur_r[0].0[2] != F::ZERO {
                    return Err(format!("RANGE_U11/U33 non-base EF {:?} at row {}", cur_r[0], r));
                }
                let v = cur_r[0].0[0].0;
                row[COL_TAG_F12] = TAG_U10;
                if rb0 == 0 {
                    if v >= 2048 {
                        return Err(format!("RANGE_U11 failed: {} >= 2048 at row {}", v, r));
                    }
                    let lo = (v & 0x3ff) as usize;
                    let b0 = (v >> 10) & 1;
                    u10_mult[lo] += 1;
                    row[COL_F1_A] = F(lo as u64);
                    row[COL_U11_B0] = F(b0);
                    row[COL_M1] = F(P - 1);
                } else {
                    if v >= (1u64 << 33) {
                        return Err(format!("RANGE_U33 failed: {} >= 2^33 at row {}", v, r));
                    }
                    let l0 = v & 0x7ff;
                    let l1 = (v >> 11) & 0x7ff;
                    let l2 = (v >> 22) & 0x7ff;
                    u10_mult[(l0 & 0x3ff) as usize] += 1;
                    u10_mult[(l1 & 0x3ff) as usize] += 1;
                    u10_mult[(l2 & 0x3ff) as usize] += 1;
                    row[COL_F1_A] = F(l0 & 0x3ff);
                    row[COL_F2_A] = F(l1 & 0x3ff);
                    row[COL_F3_A] = F(l2 & 0x3ff);
                    row[COL_U11_B0] = F(l0 >> 10);
                    row[COL_U11_B1] = F(l1 >> 10);
                    row[COL_U11_B2] = F(l2 >> 10);
                    row[COL_M1] = F(P - 1);
                    row[COL_M2] = F(P - 1);
                    row[COL_M3] = F(P - 1);
                }
                pc += 1;
            }
            Op::PubConsume => {
                if cur_r[0].0[1] != F::ZERO || cur_r[0].0[2] != F::ZERO {
                    return Err(format!("PUB_CONSUME non-base EF {:?} at row {}", cur_r[0], r));
                }
                let idx_val = s[15].0 as usize;
                if idx_val >= 16 {
                    return Err(format!("PUB_CONSUME idx {} >= 16 at row {}", idx_val, r));
                }
                if pub_seen[idx_val] {
                    return Err(format!("duplicate PUB_CONSUME idx {} at row {}", idx_val, r));
                }
                pub_seen[idx_val] = true;
                pub_words[idx_val] = cur_r[0].0[0];
                row[COL_TAG_F12] = TAG_PUB;
                row[COL_F1_A] = s[15];
                row[COL_F1_V0] = cur_r[0].0[0];
                row[COL_M1] = F(P - 1);
                s[15] = s[15].add(F::ONE);
                pc += 1;
            }
            Op::LoopDec => {
                if lc == F::ZERO {
                    row[COL_F1_V0] = F::ZERO;
                    row[COL_F1_V1] = F::ONE; // lc_zero = 1
                    pc += 1;
                } else {
                    row[COL_F1_V0] = lc.inv();
                    row[COL_F1_V1] = F::ZERO;
                    lc = lc.sub(F::ONE);
                    pc = ins.imm.0 as usize;
                }
            }
            Op::Halt => {
                // Keep PC = 0 forever
            }
        }

        // Apply VLIW LOAD destination (R1 if rb0==0, R2 if rb0==1)
        if let Some(lv) = loaded_val {
            let dst = if rb0 == 0 { 1 } else { 2 };
            set_ef(&mut s, &mut r567, dst, lv);
            s_unlocked_from_row = None;
        } else if !matches!(ins.op, Op::LoopDec | Op::Perm | Op::DmAbsorb | Op::Merkle3Step | Op::Halt) {
            s_unlocked_from_row = None;
        }

        r += 1;
    }

    if halted_at.is_none() {
        return Err(format!(
            "WCPU-128 program did not HALT within {} exec rows (final pc={})",
            profile.max_exec_rows(),
            pc
        ));
    }
    for (&addr, &(_, rem)) in &buf_store {
        if rem != 0 {
            return Err(format!(
                "WCPU-128 TAG_BUF unbalanced at addr {} (remaining count = {})",
                addr, rem
            ));
        }
    }
    for i in 0..16 {
        if !pub_seen[i] {
            return Err(format!("WCPU-128 program did not consume all 16 PubStmt words (missing {})", i));
        }
    }

    // ==================== 3. Backfill `T_U10` (`0..256`), `T_RAM` (`256..384`), and ROM multiplicities ====================
    for tr in 0..U10_ROWS {
        let row = &mut rows[tr];
        row[COL_PC] = F((4 * tr) as u64);
        row[COL_F1_A] = F((4 * tr + 1) as u64);
        row[COL_F2_A] = F((4 * tr + 2) as u64);
        row[COL_F3_A] = F((4 * tr + 3) as u64);
        row[COL_TAG_F12] = TAG_U10;
        row[COL_M0] = F(u10_mult[4 * tr]);
        row[COL_M1] = F(u10_mult[4 * tr + 1]);
        row[COL_M2] = F(u10_mult[4 * tr + 2]);
        row[COL_M3] = F(u10_mult[4 * tr + 3]);
    }

    for k in 0..ram_rows {
        let slot0 = 2 * k;
        let slot1 = 2 * k + 1;
        let row = &mut rows[RAM_START_ROW + k];
        row[COL_PC] = F(slot0 as u64);
        row[COL_F1_A] = F(slot0 as u64);
        row[COL_F1_V0] = ram_val[slot0][0];
        row[COL_F1_V1] = ram_val[slot0][1];
        row[COL_F1_V2] = ram_val[slot0][2];
        row[COL_F1_TS] = F(ram_ts[slot0]);
        row[COL_F2_A] = F(slot1 as u64);
        row[COL_F3_A] = F(slot1 as u64);
        row[COL_F3_V0] = ram_val[slot1][0];
        row[COL_F3_V1] = ram_val[slot1][1];
        row[COL_F3_V2] = ram_val[slot1][2];
        row[COL_F3_TS] = F(ram_ts[slot1]);
        row[COL_TAG_F12] = TAG_RAM;
        row[COL_M0] = F::ONE;
        row[COL_M1] = F(P - 1);
        row[COL_M2] = F::ONE;
        row[COL_M3] = F(P - 1);
    }

    for p_idx in 1..=n_rom {
        let (br, slot) = rom_slot_loc[p_idx];
        rows[br][COL_M0 + slot] = F(rom_mult[p_idx]);
    }

    let exec_rows_used = halted_at.unwrap() - exec_start_row;
    Ok(Wcpu128Trace {
        profile,
        rows,
        rom_hash,
        rom_words,
        pub_words,
        exec_rows_used,
        perms_executed,
    })
}
