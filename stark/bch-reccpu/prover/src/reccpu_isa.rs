#![allow(dead_code)]
//! Exact `64`-Column `BCH-RecCPU` ISA, Assembler, `DM-GL16` ROM Hash, and Trace Builder.
//!
//! 100% bit-exact with `bch-reccpu/SPEC.md` and `bch-reccpu/onchain/lib/reccpu_air_spec.mjs`:
//! - Parametric in `(log_rows, boot_blocks)`:
//!     * `L2_32K`: `log_rows = 15` (`32,768 × 64`), `boot_blocks = 128` (`N_ROM = 1,408`, `exec_start = 3,072`) — LOCKED on-chain!
//!     * `L1_64K`: `log_rows = 16` (`65,536 × 64`), `boot_blocks = 384` (`N_ROM = 4,224`, `exec_start = 5,120`) — off-chain Hop 1!
//!     * `TOY_4K`: `log_rows = 12` (`4,096 × 64`),  `boot_blocks = 128` (`N_ROM = 1,408`, `exec_start = 3,072`) — fast unit test!

use crate::dm_gl16::{
    apply_me, apply_mi, permute, sbox7, Digest5, RATE, RC_FINAL, RC_INIT, RC_INT, R_P, T,
};
use crate::field::{EF, F, P};

pub const N_COLS: usize = 64;
pub const LOG_COLS: usize = 6;
pub const N_NEXT: usize = 32;
pub const LOG_NEXT: usize = 5;
pub const DEG_ZC: usize = 9;

pub const RAM_SLOTS: usize = 2048;
pub const U12_SIZE: usize = 4096;
pub const BOOT_START_ROW: usize = 2048;

pub const DOMAIN_ROM: F = F(0x5245_4343_5055_524f); // "RECCPURO"
pub const DOMAIN_NODE_3: F = F(0x5245_4333_4e4f_4433); // "REC3NOD3"

pub const TAG_ROM: F = F(1);
pub const TAG_RAM: F = F(2);
pub const TAG_PUB: F = F(3);
pub const TAG_U12: F = F(4);

// ========================================================================= Column Layout (`64` cols, `N_NEXT = 32`)

pub const COL_R0: usize = 0;
pub const COL_R1: usize = 3;
pub const COL_R2: usize = 6;
pub const COL_R3: usize = 9;
pub const COL_R4: usize = 12;
pub const COL_IDX: usize = 15;
pub const COL_PC: usize = 16;
pub const COL_PERM_STEP: usize = 17;
pub const COL_IS_FULL2: usize = 18;
pub const COL_IS_PART: usize = 19;
pub const COL_R5: usize = 20;
pub const COL_R6: usize = 23;
pub const COL_R7: usize = 26;
pub const COL_LOOP_CNT: usize = 29;
pub const COL_PTR0: usize = 30;
pub const COL_PTR1: usize = 31;

// Unshifted scratch cols 32..56 (mode-multiplexed)
pub const COL_S0: usize = 32;
pub const COL_S1: usize = 33;
pub const COL_RB0: usize = 34;
pub const COL_RB1: usize = 35;
pub const COL_F3_V0: usize = 35;
pub const COL_TAG12: usize = 36;
pub const COL_MEM_LD: usize = 37;
pub const COL_MEM_ST: usize = 38;
pub const COL_USE_PTR1: usize = 39;
pub const COL_INC_PTR: usize = 40;
pub const COL_IMM: usize = 41;
pub const COL_F1_A: usize = 42;
pub const COL_F1_V0: usize = 43;
pub const COL_F1_V1: usize = 44;
pub const COL_F1_V2: usize = 45;
pub const COL_F1_TS: usize = 46;
pub const COL_F2_A: usize = 47;
pub const COL_F2_V0: usize = 48;
pub const COL_F2_V1: usize = 49;
pub const COL_F2_V2: usize = 50;
pub const COL_F2_TS: usize = 51;
pub const COL_F3_A: usize = 52;
pub const COL_INSTR_PACK: usize = 53;
pub const COL_DT_B0: usize = 54;
pub const COL_DT_B1: usize = 55;
pub const COL_DT_B2: usize = 56;

// Persistent cols 57..63 (never overwritten by is_full2 / is_part)
pub const COL_M0: usize = 57;
pub const COL_M1: usize = 58;
pub const COL_M2: usize = 59;
pub const COL_M3: usize = 60;
pub const COL_C_ALU: usize = 61;
pub const COL_C_BF: usize = 62;
pub const COL_C_DM: usize = 63;

// ========================================================================= Profile Geometry

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct RecCpuProfile {
    pub name: &'static str,
    pub log_rows: usize,
    pub boot_blocks: usize,
}

impl RecCpuProfile {
    /// Toy `4,096 × 64` profile (`N_ROM = 1,408`) matching `reccpu_air_spec.mjs::buildToyTrace({logRows: 12})`.
    pub const TOY_4K: Self = Self {
        name: "RecCPU-4K",
        log_rows: 12,
        boot_blocks: 128,
    };

    /// LOCKED On-Chain `L2` profile: `32,768 × 64`, `M0 = 21`, `BOOT_BLOCKS = 128` (`N_ROM = 1,408`).
    pub const L2_32K: Self = Self {
        name: "RecCPU-L2-32K",
        log_rows: 15,
        boot_blocks: 128,
    };

    /// Off-Chain `L1` Hop-1 profile: `32,768 × 64`, `M0 = 21`, `BOOT_BLOCKS = 384` (`N_ROM = 4,224`, `27,648` exec rows).
    pub const L1_32K: Self = Self {
        name: "RecCPU-L1-32K",
        log_rows: 15,
        boot_blocks: 384,
    };

    /// Off-Chain `L1` 64K profile: `65,536 × 64`, `M0 = 22`, `BOOT_BLOCKS = 384` (`N_ROM = 4,224`).
    pub const L1_64K: Self = Self {
        name: "RecCPU-L1-64K",
        log_rows: 16,
        boot_blocks: 384,
    };

    #[inline]
    pub const fn n_rows(&self) -> usize {
        1usize << self.log_rows
    }

    #[inline]
    pub const fn m0(&self) -> usize {
        self.log_rows + LOG_COLS
    }

    #[inline]
    pub const fn n_rom(&self) -> usize {
        self.boot_blocks * RATE
    }

    #[inline]
    pub const fn boot_rows(&self) -> usize {
        self.boot_blocks * 8
    }

    #[inline]
    pub const fn exec_start_row(&self) -> usize {
        BOOT_START_ROW + self.boot_rows()
    }

    #[inline]
    pub const fn max_exec_rows(&self) -> usize {
        self.n_rows() - self.exec_start_row()
    }
}

// ========================================================================= 16-Opcode ISA

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Op {
    // cls = 0 (C_ALU)
    Mac,
    Add,
    Sub,
    Mul,
    // cls = 1 (C_BF)
    Nop,    // (rb0,rb1): 00=NOP, 10=EQ_STEP (R0*=1-R1-R2+2*R1*R2), 01=ASSERT_ZERO/ASSERT_EQ_PTR0
    BfStep, // R0 = (R1 + R2) + (R3 * IMM) * (R1 - R2) (VLIW RAM at addr=ptr, offset 0!)
    Rot6,   // (R0, R3, R4, R5, R6, R7) <- (R7, R0, R3, R4, R5, R6)
    SetR0,  // rb0=0: R0 <- (imm,0,0); rb0=1: ADV_EF (witness R0_next)
    // cls = 2 (C_DM)
    PermStart,
    DmAbsorb, // rb0=0: R5..R7, rb0=1: cols[42..50] advice; rb1=1: fused PERM_START!
    Merkle3Step, // Fused 6-row 3-ary DM Merkle step + fused y_base_inv powering in R7[0..1]
    SetScalar, // (rb0, rb1): 00=IDX, 10=LOOP_CNT, 01=PTR0, 11=PTR1 <- imm
    // cls = 3 (C_SYS)
    Range36,
    PubConsume,
    LoopDec,
    Halt,
}

impl Op {
    #[inline]
    pub const fn encoding(self) -> (u8, u8, u8) {
        // (cls, s0, s1)
        match self {
            Op::Mac => (0, 0, 0),
            Op::Add => (0, 1, 0),
            Op::Sub => (0, 0, 1),
            Op::Mul => (0, 1, 1),
            Op::Nop => (1, 0, 0),
            Op::BfStep => (1, 1, 0),
            Op::Rot6 => (1, 0, 1),
            Op::SetR0 => (1, 1, 1),
            Op::PermStart => (2, 0, 0),
            Op::DmAbsorb => (2, 1, 0),
            Op::Merkle3Step => (2, 0, 1),
            Op::SetScalar => (2, 1, 1),
            Op::Range36 => (3, 0, 0),
            Op::PubConsume => (3, 1, 0),
            Op::LoopDec => (3, 0, 1),
            Op::Halt => (3, 1, 1),
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Instr {
    pub op: Op,
    pub reg: u8,      // rb0 = reg & 1, rb1 = (reg >> 1) & 1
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
        Self::new(Op::Nop)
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
        self.reg = (self.reg & 2) | 0;
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self.imm = F::new(imm);
        self
    }

    #[inline]
    pub const fn ld_r2(mut self, use_ptr1: bool, inc_ptr: bool, imm: u64) -> Self {
        self.mem_ld = true;
        self.mem_st = false;
        self.reg = (self.reg & 2) | 1;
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
    pub const fn ld_r1_keep_imm(mut self, use_ptr1: bool, inc_ptr: bool) -> Self {
        self.mem_ld = true;
        self.mem_st = false;
        self.reg = (self.reg & 2) | 0;
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self
    }

    #[inline]
    pub const fn ld_r2_keep_imm(mut self, use_ptr1: bool, inc_ptr: bool) -> Self {
        self.mem_ld = true;
        self.mem_st = false;
        self.reg = (self.reg & 2) | 1;
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self
    }

    #[inline]
    pub const fn st_r0_keep_imm(mut self, use_ptr1: bool, inc_ptr: bool) -> Self {
        self.mem_ld = false;
        self.mem_st = true;
        self.use_ptr1 = use_ptr1;
        self.inc_ptr = inc_ptr;
        self
    }

    #[inline]
    pub const fn eq_step() -> Self {
        Self::new(Op::Nop).with_reg(1)
    }

    #[inline]
    pub const fn bf_step(rot_m: F) -> Self {
        Self::new(Op::BfStep).with_imm(rot_m)
    }

    #[inline]
    pub const fn dm_absorb_perm() -> Self {
        Self::new(Op::DmAbsorb).with_reg(2)
    }

    #[inline]
    pub const fn dm_absorb_adv() -> Self {
        Self::new(Op::DmAbsorb).with_reg(1)
    }

    #[inline]
    pub const fn dm_absorb_adv_perm() -> Self {
        Self::new(Op::DmAbsorb).with_reg(3)
    }

    #[inline]
    pub const fn set_r0(imm: F) -> Self {
        Self::new(Op::SetR0).with_imm(imm)
    }

    #[inline]
    pub const fn adv_ef() -> Self {
        Self::new(Op::SetR0).with_reg(1)
    }

    #[inline]
    pub const fn assert_zero() -> Self {
        Self::new(Op::Nop).with_reg(2)
    }

    #[inline]
    pub const fn assert_eq_ptr0() -> Self {
        let mut ins = Self::new(Op::Nop).with_reg(2);
        ins.use_ptr1 = true;
        ins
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

    #[inline]
    pub const fn loop_dec(target_pc: u64) -> Self {
        Self::new(Op::LoopDec).with_imm(F::new(target_pc))
    }
}

/// Exact bit-packing matching `reccpu_air_spec.mjs::packInstr`.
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

/// Compute `ROM_HASH[0..5]` via `boot_blocks` × `RATE (11)` add-into-rate `DM-GL16` sponge
/// (100% bit-exact with `reccpu_air_spec.mjs::computeRomHash`).
pub fn compute_rom_hash(rom_words: &[F], boot_blocks: usize) -> Digest5 {
    let n_rom = boot_blocks * RATE;
    assert!(
        rom_words.len() <= n_rom,
        "ROM len {} exceeds N_ROM = {}",
        rom_words.len(),
        n_rom
    );
    let nop_word = pack_instr(&Instr::nop());
    let mut st = [F::ZERO; T];
    st[11] = DOMAIN_ROM;
    for blk in 0..boot_blocks {
        for j in 0..RATE {
            let idx = blk * RATE + j;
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

// ========================================================================= Witness Advice & Emulator

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct MerkleStepAdvice {
    pub trit: u8, // 0, 1, or 2
    pub sib0: Digest5,
    pub sib1: Digest5,
}

#[derive(Clone, Debug, Default)]
pub struct WitnessAdvice {
    pub adv_ef: Vec<EF>,
    pub dm_adv: Vec<[F; 9]>,
    pub merkle_steps: Vec<MerkleStepAdvice>,
}

/// Complete generated `BCH-RecCPU` trace and metadata.
#[derive(Clone, Debug)]
pub struct RecCpuTrace {
    pub profile: RecCpuProfile,
    /// Row-major `n_rows × 64` trace (`rows[r][c]`).
    pub rows: Vec<[F; N_COLS]>,
    pub rom_hash: Digest5,
    pub rom_words: Vec<F>,
    pub rom_len: usize,
    pub exec_rows_used: usize,
    pub peak_ram_addr: usize,
    pub pub_consumed: Vec<(u64, F)>,
}

impl RecCpuTrace {
    /// Pack into flat column-major hypercube `f0_evals` of length `2^(log_rows + 6)`:
    /// `f0_evals[(col << log_rows) | row] = rows[row][col]`.
    pub fn to_f0_evals(&self) -> Vec<F> {
        let n_rows = self.profile.n_rows();
        let l = self.profile.log_rows;
        let mut out = vec![F::ZERO; n_rows * N_COLS];
        for r in 0..n_rows {
            let row = &self.rows[r];
            for c in 0..N_COLS {
                out[(c << l) | r] = row[c];
            }
        }
        out
    }
}

/// Run `prog` (1-indexed: `PC = 1..=prog.len()`, `PC = 0` = hardcoded `HALT`) on `RecCpuVm`
/// and produce the exact `2^log_rows × 64` trace!
pub fn execute_reccpu(
    profile: RecCpuProfile,
    prog: &[Instr],
    advice: &WitnessAdvice,
) -> Result<RecCpuTrace, String> {
    let n_rows = profile.n_rows();
    let n_rom = profile.n_rom();
    let boot_blocks = profile.boot_blocks;
    let exec_start = profile.exec_start_row();

    if prog.len() > n_rom {
        return Err(format!(
            "ROM len {} exceeds profile '{}' N_ROM {}",
            prog.len(),
            profile.name,
            n_rom
        ));
    }

    let mut rom_words: Vec<F> = prog.iter().map(pack_instr).collect();
    let nop_word = pack_instr(&Instr::nop());
    rom_words.resize(n_rom, nop_word);
    let rom_hash = compute_rom_hash(&rom_words, boot_blocks);

    let mut rows = vec![[F::ZERO; N_COLS]; n_rows];
    let mut rom_mult = vec![0u64; n_rom + 1]; // 1-indexed PC = 1..=n_rom
    let mut u12_mult = vec![0u64; U12_SIZE];
    let mut ram_val = [[F::ZERO; 3]; RAM_SLOTS];
    let mut ram_ts = [0u64; RAM_SLOTS];
    let mut pub_consumed: Vec<(u64, F)> = Vec::new();
    let mut peak_ram_addr = 0usize;

    let emit_perm5 = |rows: &mut [[F; N_COLS]],
                      r0_idx: usize,
                      s_start: [F; T],
                      saved_pc: F,
                      saved_hi: [F; 12]|
     -> [F; T] {
        let mut st = s_start;
        let emit_full2 = |rows: &mut [[F; N_COLS]],
                          st: &mut [F; T],
                          row_idx: usize,
                          p_step: u64,
                          f_idx: usize,
                          rc_a: &[F; T],
                          rc_b: &[F; T]| {
            let row = &mut rows[row_idx];
            row[0..16].copy_from_slice(st);
            row[COL_PC] = saved_pc;
            row[COL_PERM_STEP] = F(p_step);
            row[COL_IS_FULL2] = F::ONE;
            row[20..32].copy_from_slice(&saved_hi);
            let mut t_vec = [F::ZERO; T];
            for i in 0..T {
                t_vec[i] = sbox7(st[i].add(rc_a[i]));
                row[32 + i] = t_vec[i];
            }
            row[48 + f_idx] = F::ONE;
            let mut mt = t_vec;
            apply_me(&mut mt);
            let mut sb = [F::ZERO; T];
            for i in 0..T {
                sb[i] = sbox7(mt[i].add(rc_b[i]));
            }
            apply_me(&mut sb);
            *st = sb;
        };

        emit_full2(rows, &mut st, r0_idx, 1, 0, &RC_INIT[0], &RC_INIT[1]);
        emit_full2(rows, &mut st, r0_idx + 1, 2, 1, &RC_INIT[2], &RC_INIT[3]);
        {
            let row = &mut rows[r0_idx + 2];
            row[0..16].copy_from_slice(&st);
            row[COL_PC] = saved_pc;
            row[COL_PERM_STEP] = F(3);
            row[COL_IS_PART] = F::ONE;
            row[20..32].copy_from_slice(&saved_hi);
            for k in 0..(R_P - 1) {
                let yk = sbox7(st[0].add(RC_INT[k]));
                row[32 + k] = yk;
                st[0] = yk;
                apply_mi(&mut st);
            }
            st[0] = sbox7(st[0].add(RC_INT[R_P - 1]));
            apply_mi(&mut st);
        }
        emit_full2(rows, &mut st, r0_idx + 3, 4, 2, &RC_FINAL[0], &RC_FINAL[1]);
        emit_full2(rows, &mut st, r0_idx + 4, 5, 3, &RC_FINAL[2], &RC_FINAL[3]);
        st
    };

    // 1. Boot Window (`BOOT_START_ROW .. exec_start - 1`): `boot_blocks × 8` rows (`ROM_EMIT4`)
    let mut rom_slot_loc = vec![(0usize, 0usize); n_rom + 1];
    let boot_final_s: [F; T];
    {
        let mut r = BOOT_START_ROW;
        let mut st = [F::ZERO; T];
        st[11] = DOMAIN_ROM;
        for blk in 0..boot_blocks {
            let base_pc = blk * RATE + 1;
            // sub = 0 (bootA): emit 4 words base_pc..base_pc+3, absorb into S[0..3]
            {
                let row = &mut rows[r];
                row[0..16].copy_from_slice(&st);
                row[COL_PC] = F(base_pc as u64);
                row[COL_F1_A] = F((base_pc + 1) as u64);
                row[COL_F2_A] = F((base_pc + 2) as u64);
                row[COL_F3_A] = F((base_pc + 3) as u64);
                row[COL_TAG12] = TAG_ROM;
                let w0 = rom_words[base_pc - 1];
                let w1 = rom_words[base_pc];
                let w2 = rom_words[base_pc + 1];
                let w3 = rom_words[base_pc + 2];
                row[COL_INSTR_PACK] = w0;
                row[COL_F1_V0] = w1;
                row[COL_F2_V0] = w2;
                row[COL_F3_V0] = w3;
                let ws = [w0, w1, w2, w3];
                for k in 0..4 {
                    rom_slot_loc[base_pc + k] = (r, k);
                    st[k] = st[k].add(ws[k]);
                }
                r += 1;
            }
            // sub = 1 (bootB): emit 4 words base_pc+4..base_pc+7, absorb into S[4..7]
            {
                let row = &mut rows[r];
                row[0..16].copy_from_slice(&st);
                row[COL_PC] = F((base_pc + 4) as u64);
                row[COL_F1_A] = F((base_pc + 5) as u64);
                row[COL_F2_A] = F((base_pc + 6) as u64);
                row[COL_F3_A] = F((base_pc + 7) as u64);
                row[COL_TAG12] = TAG_ROM;
                let w0 = rom_words[base_pc + 3];
                let w1 = rom_words[base_pc + 4];
                let w2 = rom_words[base_pc + 5];
                let w3 = rom_words[base_pc + 6];
                row[COL_INSTR_PACK] = w0;
                row[COL_F1_V0] = w1;
                row[COL_F2_V0] = w2;
                row[COL_F3_V0] = w3;
                let ws = [w0, w1, w2, w3];
                for k in 0..4 {
                    rom_slot_loc[base_pc + 4 + k] = (r, k);
                    st[4 + k] = st[4 + k].add(ws[k]);
                }
                r += 1;
            }
            // sub = 2 (bootP): emit 3 words base_pc+8..base_pc+10, absorb into S[8..10], enter M_E(S_abs)
            {
                let row = &mut rows[r];
                row[0..16].copy_from_slice(&st);
                row[COL_PC] = F((base_pc + 8) as u64);
                row[COL_F1_A] = F((base_pc + 9) as u64);
                row[COL_F2_A] = F((base_pc + 10) as u64);
                row[COL_F3_A] = F((base_pc + 11) as u64);
                row[COL_TAG12] = TAG_ROM;
                let w0 = rom_words[base_pc + 7];
                let w1 = rom_words[base_pc + 8];
                let w2 = rom_words[base_pc + 9];
                row[COL_INSTR_PACK] = w0;
                row[COL_F1_V0] = w1;
                row[COL_F2_V0] = w2;
                let ws = [w0, w1, w2];
                for k in 0..3 {
                    rom_slot_loc[base_pc + 8 + k] = (r, k);
                    st[8 + k] = st[8 + k].add(ws[k]);
                }
                let mut s_me = st;
                apply_me(&mut s_me);
                r += 1;
                st = emit_perm5(&mut rows, r, s_me, F::ZERO, [F::ZERO; 12]);
                r += 5;
            }
        }
        debug_assert_eq!(r, exec_start);
        boot_final_s = st;
    }

    // 2. Execution Window (`exec_start .. n_rows - 1`)
    let mut s = boot_final_s;
    let mut hi = [F::ZERO; 12]; // R5[0..3], R6[3..6], R7[6..9], LC=9, PTR0=10, PTR1=11
    let mut pc: usize = 1;
    let mut adv_idx = 0usize;
    let mut dm_adv_idx = 0usize;
    let mut m3_idx = 0usize;
    let mut halted_at_row: Option<usize> = None;

    let get_reg = |s: &[F; T], hi: &[F; 12], k: usize| -> EF {
        if k < 5 {
            EF([s[3 * k], s[3 * k + 1], s[3 * k + 2]])
        } else {
            let o = 3 * (k - 5);
            EF([hi[o], hi[o + 1], hi[o + 2]])
        }
    };
    let set_reg = |s: &mut [F; T], hi: &mut [F; 12], k: usize, val: EF| {
        if k < 5 {
            s[3 * k] = val.0[0];
            s[3 * k + 1] = val.0[1];
            s[3 * k + 2] = val.0[2];
        } else {
            let o = 3 * (k - 5);
            hi[o] = val.0[0];
            hi[o + 1] = val.0[1];
            hi[o + 2] = val.0[2];
        }
    };

    let mut r = exec_start;
    while r < n_rows {
        let ins = if pc == 0 {
            if halted_at_row.is_none() {
                halted_at_row = Some(r);
            }
            Instr::new(Op::Halt)
        } else if pc <= prog.len() {
            prog[pc - 1]
        } else {
            Instr::nop()
        };

        let (cls, s0, s1) = ins.op.encoding();
        let is_mem = ins.mem_ld || ins.mem_st;
        if ins.mem_ld && ins.mem_st {
            return Err(format!("pc={} row={}: MEM_LD and MEM_ST both set", pc, r));
        }
        if is_mem && (cls == 2 || cls == 3 || ins.op == Op::Rot6) {
            return Err(format!("pc={} row={}: illegal RAM op on {:?}", pc, r, ins.op));
        }
        if is_mem && ((ins.reg >> 1) & 1) != 0 {
            return Err(format!("pc={} row={}: rb1 must be 0 when RAM op set", pc, r));
        }
        if cls == 1 && ins.op != Op::Nop && ((ins.reg >> 1) & 1) != 0 {
            return Err(format!("pc={} row={}: rb1 must be 0 on {:?}", pc, r, ins.op));
        }

        // Check perm won't run past end of trace
        if matches!(ins.op, Op::PermStart | Op::Merkle3Step) && r + 6 > n_rows {
            return Err(format!(
                "Execution overflow: {:?} at row {} needs 6 rows (n_rows={})",
                ins.op, r, n_rows
            ));
        }

        let row = &mut rows[r];
        row[0..16].copy_from_slice(&s);
        row[COL_PC] = F(pc as u64);
        row[20..32].copy_from_slice(&hi);

        row[COL_C_ALU] = if cls == 0 { F::ONE } else { F::ZERO };
        row[COL_C_BF] = if cls == 1 { F::ONE } else { F::ZERO };
        row[COL_C_DM] = if cls == 2 { F::ONE } else { F::ZERO };
        row[COL_S0] = F(s0 as u64);
        row[COL_S1] = F(s1 as u64);
        row[COL_RB0] = F((ins.reg & 1) as u64);
        row[COL_RB1] = F(((ins.reg >> 1) & 1) as u64);
        row[COL_MEM_LD] = if ins.mem_ld { F::ONE } else { F::ZERO };
        row[COL_MEM_ST] = if ins.mem_st { F::ONE } else { F::ZERO };
        row[COL_USE_PTR1] = if ins.use_ptr1 { F::ONE } else { F::ZERO };
        row[COL_INC_PTR] = if ins.inc_ptr { F::ONE } else { F::ZERO };
        row[COL_IMM] = ins.imm;
        row[COL_INSTR_PACK] = pack_instr(&ins);
        row[COL_TAG12] = TAG_RAM;

        if ins.op != Op::Halt {
            if pc == 0 || pc > n_rom {
                return Err(format!("PC {} out of ROM bounds 1..={}", pc, n_rom));
            }
            rom_mult[pc] += 1;
            row[COL_M0] = F(P - 1);
        }

        let cur_r: [EF; 8] = std::array::from_fn(|k| get_reg(&s, &hi, k));
        let cur_idx = s[15];
        let cur_lc = hi[9];
        let cur_p0 = hi[10];
        let cur_p1 = hi[11];

        let mut loaded_val: Option<EF> = None;
        if is_mem {
            let ptr_val = if ins.use_ptr1 { cur_p1 } else { cur_p0 };
            let addr_u64 = if ins.op == Op::BfStep {
                ptr_val.0
            } else {
                ptr_val.add(ins.imm).0
            };
            if addr_u64 >= RAM_SLOTS as u64 {
                return Err(format!(
                    "RAM addr {} out of bounds 0..{} at pc={} row={}",
                    addr_u64, RAM_SLOTS, pc, r
                ));
            }
            let addr = addr_u64 as usize;
            if addr > peak_ram_addr {
                peak_ram_addr = addr;
            }
            let prev_v = ram_val[addr];
            let prev_ts = ram_ts[addr];
            if (r as u64) < prev_ts {
                return Err(format!("RAM timestamp regression at addr={} row={}", addr, r));
            }
            let dt = (r as u64) - prev_ts;
            if dt >= 32768 {
                return Err(format!(
                    "RAM timestamp delta dt={} >= 32,768 at addr={} row={} (prev_ts={}) — refresh RAM slot mid-trace!",
                    dt, addr, r, prev_ts
                ));
            }
            let dt_lo = (dt & 0xfff) as usize;
            let dt_hi = (dt >> 12) as u64;
            row[COL_F1_A] = F(addr as u64);
            row[COL_F1_V0] = prev_v[0];
            row[COL_F1_V1] = prev_v[1];
            row[COL_F1_V2] = prev_v[2];
            row[COL_F1_TS] = F(prev_ts);
            row[COL_F2_A] = F(addr as u64);
            let new_v = if ins.mem_st { cur_r[0].0 } else { prev_v };
            row[COL_F2_V0] = new_v[0];
            row[COL_F2_V1] = new_v[1];
            row[COL_F2_V2] = new_v[2];
            row[COL_F2_TS] = F((r + 1) as u64);
            row[COL_F3_A] = F(dt_lo as u64);
            row[COL_DT_B0] = F(dt_hi & 1);
            row[COL_DT_B1] = F((dt_hi >> 1) & 1);
            row[COL_DT_B2] = F((dt_hi >> 2) & 1);
            row[COL_M1] = F(P - 1);
            row[COL_M2] = F::ONE;
            row[COL_M3] = F(P - 1);
            row[COL_TAG12] = TAG_RAM;
            u12_mult[dt_lo] += 1;
            ram_val[addr] = new_v;
            ram_ts[addr] = (r + 1) as u64;
            if ins.mem_ld {
                loaded_val = Some(EF(prev_v));
            }
            if ins.inc_ptr {
                if ins.use_ptr1 {
                    hi[11] = cur_p1.add(F::ONE);
                } else {
                    hi[10] = cur_p0.add(F::ONE);
                }
            }
        }

        if let Some(lv) = loaded_val {
            set_reg(&mut s, &mut hi, if (ins.reg & 1) != 0 { 2 } else { 1 }, lv);
        }

        match ins.op {
            Op::Nop => {
                if ((ins.reg >> 1) & 1) != 0 {
                    let exp0 = if ins.use_ptr1 { cur_p0 } else { F::ZERO };
                    if cur_r[0].0[0] != exp0 || cur_r[0].0[1] != F::ZERO || cur_r[0].0[2] != F::ZERO {
                        return Err(format!(
                            "ASSERT_{} failed at pc={} row={}: R0={:?} expected ({:?}, 0, 0)",
                            if ins.use_ptr1 { "EQ_PTR0" } else { "ZERO" },
                            pc,
                            r,
                            cur_r[0],
                            exp0
                        ));
                    }
                }
                if (ins.reg & 1) != 0 {
                    // EQ_STEP: R0_next = R0 * (1 - R1 - R2 + 2*R1*R2)
                    let eq_t = EF::ONE
                        .sub(cur_r[1])
                        .sub(cur_r[2])
                        .add(cur_r[1].mul(cur_r[2]).scale(F(2)));
                    set_reg(&mut s, &mut hi, 0, cur_r[0].mul(eq_t));
                }
                pc += 1;
                r += 1;
            }
            Op::Add => {
                set_reg(&mut s, &mut hi, 0, cur_r[1].add(cur_r[2]));
                pc += 1;
                r += 1;
            }
            Op::Sub => {
                set_reg(&mut s, &mut hi, 0, cur_r[1].sub(cur_r[2]));
                pc += 1;
                r += 1;
            }
            Op::Mul => {
                set_reg(&mut s, &mut hi, 0, cur_r[1].mul(cur_r[2]));
                pc += 1;
                r += 1;
            }
            Op::Mac => {
                set_reg(&mut s, &mut hi, 0, cur_r[0].add(cur_r[1].mul(cur_r[2])));
                pc += 1;
                r += 1;
            }
            Op::BfStep => {
                let sum = cur_r[1].add(cur_r[2]);
                let diff = cur_r[1].sub(cur_r[2]);
                let rw = cur_r[3].scale(ins.imm);
                set_reg(&mut s, &mut hi, 0, sum.add(rw.mul(diff)));
                pc += 1;
                r += 1;
            }
            Op::Rot6 => {
                set_reg(&mut s, &mut hi, 0, cur_r[7]);
                set_reg(&mut s, &mut hi, 3, cur_r[0]);
                set_reg(&mut s, &mut hi, 4, cur_r[3]);
                set_reg(&mut s, &mut hi, 5, cur_r[4]);
                set_reg(&mut s, &mut hi, 6, cur_r[5]);
                set_reg(&mut s, &mut hi, 7, cur_r[6]);
                pc += 1;
                r += 1;
            }
            Op::SetR0 => {
                if (ins.reg & 1) != 0 {
                    let v = advice
                        .adv_ef
                        .get(adv_idx)
                        .copied()
                        .ok_or_else(|| format!("ADV_EF queue exhausted at pc={} row={} idx={}", pc, r, adv_idx))?;
                    adv_idx += 1;
                    set_reg(&mut s, &mut hi, 0, v);
                } else {
                    set_reg(&mut s, &mut hi, 0, EF::from_base(ins.imm));
                }
                pc += 1;
                r += 1;
            }
            Op::PermStart => {
                let mut s_me = s;
                apply_me(&mut s_me);
                pc += 1;
                r += 1;
                s = emit_perm5(&mut rows, r, s_me, F(pc as u64), hi);
                r += 5;
            }
            Op::DmAbsorb => {
                let use_adv = (ins.reg & 1) != 0;
                let do_perm = ((ins.reg >> 1) & 1) != 0;
                let mut s_abs = s;
                if use_adv {
                    let adv = advice
                        .dm_adv
                        .get(dm_adv_idx)
                        .copied()
                        .ok_or_else(|| format!("DM_ABSORB_ADV queue exhausted at pc={} row={} idx={}", pc, r, dm_adv_idx))?;
                    dm_adv_idx += 1;
                    for i in 0..9 {
                        row[COL_F1_A + i] = adv[i];
                        s_abs[i] = s_abs[i].add(adv[i]);
                    }
                } else {
                    for i in 0..9 {
                        s_abs[i] = s_abs[i].add(hi[i]);
                    }
                }
                if do_perm {
                    let mut s_me = s_abs;
                    apply_me(&mut s_me);
                    pc += 1;
                    r += 1;
                    s = emit_perm5(&mut rows, r, s_me, F(pc as u64), hi);
                    r += 5;
                } else {
                    s = s_abs;
                    pc += 1;
                    r += 1;
                }
            }
            Op::Merkle3Step => {
                let lv = advice
                    .merkle_steps
                    .get(m3_idx)
                    .copied()
                    .ok_or_else(|| format!("MERKLE3_STEP queue exhausted at pc={} row={} idx={}", pc, r, m3_idx))?;
                m3_idx += 1;
                if lv.trit > 2 {
                    return Err(format!("Invalid merkle trit {}", lv.trit));
                }
                let t0v = if lv.trit == 1 { F::ONE } else { F::ZERO };
                let t1v = if lv.trit == 2 { F::ONE } else { F::ZERO };
                row[COL_DT_B0] = t0v;
                row[COL_DT_B1] = t1v;
                for j in 0..5 {
                    row[COL_F1_A + j] = lv.sib0[j];
                    row[COL_F2_A + j] = lv.sib1[j];
                }
                let cur: Digest5 = std::array::from_fn(|j| s[j].add(hi[j]));
                let ch = match lv.trit {
                    0 => [cur, lv.sib0, lv.sib1],
                    1 => [lv.sib0, cur, lv.sib1],
                    _ => [lv.sib0, lv.sib1, cur],
                };
                let mut x = [F::ZERO; T];
                x[0..5].copy_from_slice(&ch[0]);
                x[5..10].copy_from_slice(&ch[1]);
                x[10..15].copy_from_slice(&ch[2]);
                x[15] = DOMAIN_NODE_3;
                for j in 0..5 {
                    hi[j] = x[j];
                }
                // Fused y_base_inv radix-3 powering in R7[0..1] (hi[6..7]):
                let cur_w = hi[7];
                let cur_w2 = cur_w.square();
                let fac = match lv.trit {
                    0 => F::ONE,
                    1 => cur_w,
                    _ => cur_w2,
                };
                hi[6] = hi[6].mul(fac);
                hi[7] = cur_w2.mul(cur_w);
                hi[10] = cur_p0.add(F(lv.trit as u64).mul(cur_p1));
                hi[11] = cur_p1.mul(F(3));
                let mut s_me = x;
                apply_me(&mut s_me);
                pc += 1;
                r += 1;
                s = emit_perm5(&mut rows, r, s_me, F(pc as u64), hi);
                r += 5;
            }
            Op::SetScalar => {
                match ins.reg & 3 {
                    0 => s[15] = ins.imm,
                    1 => hi[9] = ins.imm,
                    2 => hi[10] = ins.imm,
                    _ => hi[11] = ins.imm,
                }
                pc += 1;
                r += 1;
            }
            Op::Range36 => {
                let v = cur_r[0].0[0].0;
                if (v >> 36) != 0 {
                    return Err(format!("RANGE_36 overflow: v=0x{:x} >= 2^36 at pc={} row={}", v, pc, r));
                }
                let l0 = (v & 0xfff) as usize;
                let l1 = ((v >> 12) & 0xfff) as usize;
                let l2 = ((v >> 24) & 0xfff) as usize;
                row[COL_F1_A] = F(l0 as u64);
                row[COL_F2_A] = F(l1 as u64);
                row[COL_F3_A] = F(l2 as u64);
                row[COL_M1] = F(P - 1);
                row[COL_M2] = F(P - 1);
                row[COL_M3] = F(P - 1);
                row[COL_TAG12] = TAG_U12;
                u12_mult[l0] += 1;
                u12_mult[l1] += 1;
                u12_mult[l2] += 1;
                pc += 1;
                r += 1;
            }
            Op::PubConsume => {
                row[COL_F1_A] = cur_idx;
                row[COL_F1_V0] = cur_r[0].0[0];
                row[COL_M1] = F(P - 1);
                row[COL_TAG12] = TAG_PUB;
                pub_consumed.push((cur_idx.0, cur_r[0].0[0]));
                s[15] = cur_idx.add(F::ONE);
                pc += 1;
                r += 1;
            }
            Op::LoopDec => {
                if cur_lc == F::ZERO {
                    row[COL_F1_V0] = F::ZERO;
                    row[COL_F1_V1] = F::ONE;
                    pc += 1;
                } else {
                    row[COL_F1_V0] = cur_lc.inv();
                    row[COL_F1_V1] = F::ZERO;
                    hi[9] = cur_lc.sub(F::ONE);
                    pc = ins.imm.0 as usize;
                }
                r += 1;
            }
            Op::Halt => {
                pc = 0;
                r += 1;
            }
        }
    }

    let exec_rows_used = match halted_at_row {
        Some(hr) => hr - exec_start + 1,
        None => {
            return Err(format!(
                "Program did not reach HALT within {} rows (profile '{}', pc={})",
                n_rows, profile.name, pc
            ));
        }
    };

    // Populate ROM fetch multiplicities in Boot window
    for i in 1..=n_rom {
        let (r_idx, f_idx) = rom_slot_loc[i];
        rows[r_idx][COL_M0 + f_idx] = F(rom_mult[i]);
    }

    // 3. Contiguous Table Window (`0..2047`): RAM_INIT/FINAL + full `4,096` `T_U12` supply
    //    Row 0 also carries frozen HALT state so cyclic wrap from row N-1 -> row 0 satisfies all HALT transitions!
    rows[0][0..16].copy_from_slice(&s);
    rows[0][20..32].copy_from_slice(&hi);
    for addr in 0..RAM_SLOTS {
        let ri = &mut rows[addr];
        ri[COL_PC] = F(addr as u64);
        ri[COL_F1_A] = F(addr as u64);
        ri[COL_F2_A] = F(addr as u64);
        ri[COL_F2_V0] = ram_val[addr][0];
        ri[COL_F2_V1] = ram_val[addr][1];
        ri[COL_F2_V2] = ram_val[addr][2];
        ri[COL_F2_TS] = F(ram_ts[addr]);
        ri[COL_F3_A] = F((RAM_SLOTS + addr) as u64);
        ri[COL_TAG12] = TAG_RAM;
        ri[COL_M0] = F(u12_mult[addr]);
        ri[COL_M1] = F::ONE;
        ri[COL_M2] = F(P - 1);
        ri[COL_M3] = F(u12_mult[RAM_SLOTS + addr]);
    }

    Ok(RecCpuTrace {
        profile,
        rows,
        rom_hash,
        rom_words,
        rom_len: prog.len(),
        exec_rows_used,
        peak_ram_addr,
        pub_consumed,
    })
}

// ========================================================================= Reference Toy Trace (Exact Mirror of JS)

/// Build the exact toy program & trace matching `reccpu_air_spec.mjs::buildToyTrace` bit-for-bit!
pub fn build_toy_trace(profile: RecCpuProfile) -> RecCpuTrace {
    use crate::dm_gl16::compress3;

    let merkle_leaf: Digest5 = [F(101), F(202), F(303), F(404), F(505)];
    let merkle_levels = [
        MerkleStepAdvice {
            trit: 2,
            sib0: [F(11), F(12), F(13), F(14), F(15)],
            sib1: [F(21), F(22), F(23), F(24), F(25)],
        },
        MerkleStepAdvice {
            trit: 0,
            sib0: [F(31), F(32), F(33), F(34), F(35)],
            sib1: [F(41), F(42), F(43), F(44), F(45)],
        },
        MerkleStepAdvice {
            trit: 1,
            sib0: [F(51), F(52), F(53), F(54), F(55)],
            sib1: [F(61), F(62), F(63), F(64), F(65)],
        },
    ];
    let mut expected_root = merkle_leaf;
    let mut expected_leaf_idx = 0u64;
    let mut p3 = 1u64;
    for lv in &merkle_levels {
        let ch = match lv.trit {
            0 => [expected_root, lv.sib0, lv.sib1],
            1 => [lv.sib0, expected_root, lv.sib1],
            _ => [lv.sib0, lv.sib1, expected_root],
        };
        expected_root = compress3(ch);
        expected_leaf_idx += (lv.trit as u64) * p3;
        p3 *= 3;
    }

    let advice = WitnessAdvice {
        adv_ef: vec![
            EF([F(1), F(17), F(99)]), // R7 init for fused y_base_inv powering (y=1, w=17, tag=99)
            EF([F(101), F(202), F(303)]),
            EF([F(404), F(505), F(0)]),
            EF([F(777), F(888), F(999)]),
        ],
        dm_adv: vec![[F(1), F(2), F(3), F(4), F(5), F(6), F(7), F(8), F(9)]],
        merkle_steps: merkle_levels.to_vec(),
    };

    let prog = vec![
        // PC 1..3
        Instr::set_idx(0),
        Instr::set_ptr0(10),
        Instr::set_ptr1(1025),
        // PC 4..6
        Instr::set_r0(F(123_456_789)),
        Instr::new(Op::Range36),
        Instr::new(Op::PubConsume),
        // PC 7..11
        Instr::set_r0(F(42)).st_r0(false, true, 42),
        Instr::set_r0(F(7)).st_r0(false, true, 7),
        Instr::new(Op::Rot6),
        Instr::set_r0(F(13)),
        Instr::new(Op::Rot6),
        // PC 12..19
        Instr::set_ptr0(10),
        Instr::nop().ld_r1(false, true, 0),
        Instr::nop().ld_r2(false, true, 0),
        Instr::new(Op::Add).st_r0(false, true, 0),
        Instr::new(Op::Sub).st_r0(false, true, 0),
        Instr::new(Op::Mul).st_r0(true, true, 0),
        Instr::new(Op::Mac).ld_r1(false, false, 0),
        Instr::bf_step(F(777)).st_r0_keep_imm(true, true),
        // PC 20..24
        Instr::new(Op::Rot6),
        Instr::new(Op::Rot6),
        Instr::new(Op::Rot6),
        Instr::dm_absorb_adv_perm(),
        Instr::new(Op::Nop),
        // PC 25
        Instr::new(Op::PubConsume),
        // PC 26..28
        Instr::set_lc(2),
        Instr::bf_step(F(333)).st_r0_keep_imm(false, true),
        Instr::loop_dec(27),
        // PC 29..36: Zero R5, R6 and init R7 = (1, 17, 99) via ADV_EF + ROT_6
        Instr::adv_ef(),
        Instr::new(Op::Rot6),
        Instr::set_r0(F::ZERO),
        Instr::new(Op::Rot6),
        Instr::set_r0(F::ZERO),
        Instr::new(Op::Rot6),
        Instr::set_r0(F::ZERO),
        Instr::new(Op::Rot6),
        Instr::new(Op::Rot6),
        // PC 38..49: Load leaf digest via ADV_EF + EQ_STEP + ASSERT_ZERO
        Instr::set_ptr0(50),
        Instr::adv_ef(),
        Instr::adv_ef().st_r0(false, true, 0),
        Instr::adv_ef().st_r0(false, true, 0),
        Instr::nop().ld_r1(false, false, P - 1),
        Instr::eq_step().ld_r2(false, false, P - 2),
        Instr::set_r0(F::ZERO),
        Instr::assert_zero(),
        Instr::set_ptr0(0),
        Instr::nop().ld_r1(false, false, 0),
        Instr::new(Op::Add),
        Instr::nop().ld_r1(false, false, 51),
        // PC 50..54: 3-level MERKLE3_STEP loop
        Instr::set_ptr0(0),
        Instr::set_ptr1(1),
        Instr::set_lc(2),
        Instr::new(Op::Merkle3Step),
        Instr::loop_dec(53),
        // PC 55..60: Feedforward + PUB_CONSUME + ASSERT_EQ_PTR0 + HALT
        Instr::new(Op::DmAbsorb),
        Instr::new(Op::PubConsume),
        Instr::set_r0(F(expected_leaf_idx)),
        Instr::assert_eq_ptr0(),
        Instr::set_lc(1),
        Instr::loop_dec(0),
    ];

    let trace = execute_reccpu(profile, &prog, &advice).expect("toy trace execution failed");
    assert_eq!(trace.pub_consumed[2].1, expected_root[0]);
    trace
}
