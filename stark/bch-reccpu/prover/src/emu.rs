#![allow(dead_code)]
//! Cycle-accurate `RV32IM` Emulator + `ECALL` Host ABI + Execution Trace Recorder.
//!
//! Supported ISA: Full standard `RV32I` + `M` (`MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU`)
//! + `ECALL` host ABI:
//!   - `a7 = 0` (`HALT`):      clean halt (`exit_code = a0`)
//!   - `a7 = 1` (`READ_PUB`):  read 32-bit public input word `idx = a0` into `a0`
//!                             (`idx = 0..7`: `pub_inputs[idx]`;
//!                              `idx = 8..15` (`SYSCALL_READ_CTX`): `ctx` limbs split as
//!                              `8 + 2*i -> (ctx[i] & 0xFFFF_FFFF) as u32`,
//!                              `8 + 2*i + 1 -> (ctx[i] >> 32) as u32`)
//!   - `a7 = 2` (`READ_WIT`):  read 32-bit private witness word `idx = a0` into `a0`
//!   - `a7 = 3` (`WRITE_OUT`): commit 32-bit public output word `idx = a0, val = a1`

use std::collections::BTreeMap;

use crate::dm_gl16::compress16_u32;
use crate::elf::ElfImage;

pub const SYSCALL_HALT: u32 = 0;
pub const SYSCALL_READ_PUB: u32 = 1;
pub const SYSCALL_READ_WIT: u32 = 2;
pub const SYSCALL_WRITE_OUT: u32 = 3;
pub const SYSCALL_POSEIDON2_COMPRESS: u32 = 4;
/// Base `READ_PUB` index (`a0 = 8..15`) exposing the 4 × 56-bit `ctx` limbs as 8 `u32` words.
pub const SYSCALL_READ_CTX_BASE: u32 = 8;
pub const CTX_U32_WORDS: usize = 8;

/// Multi-chunk IVC (`L0B_CHUNK_P2`) fixed memory map & per-chunk slicing limits:
/// - Code + RO `.rodata`: `< CHUNK_RW_BASE` (`0x0001_0000 .. 0x0001_FFFF`), entry PC `CHUNK_PC_INIT = 0x0001_0000`.
/// - RW RAM (`.bss` + stack): `CHUNK_RW_BASE .. CHUNK_RW_BASE + 4 * CHUNK_RW_WORDS` (`0x0002_0000 .. 0x0002_0F7C`, `_stack_top = 0x0002_0F80`).
pub const CHUNK_PC_INIT: u32 = 0x0001_0000;
pub const CHUNK_RW_BASE: u32 = 0x0002_0000;
pub const CHUNK_RW_WORDS: usize = 992;
pub const CHUNK_MAX_CYCLES: usize = 4095;
pub const CHUNK_MAX_P2: usize = 128;

/// Split 4 × 56-bit `ctx` limbs (`< 2^56`) into 8 `u32` words for `READ_PUB` slots `8..15`:
/// `out[2*i] = (ctx[i] & 0xFFFF_FFFF) as u32`, `out[2*i + 1] = ((ctx[i] >> 32) & 0xFFFF_FFFF) as u32`.
#[inline]
pub fn ctx_limbs_to_u32_words(ctx: &[u64; 4]) -> [u32; CTX_U32_WORDS] {
    let mut out = [0u32; CTX_U32_WORDS];
    for i in 0..4 {
        debug_assert!(ctx[i] < (1u64 << 56), "ctx[{}] = 0x{:x} >= 2^56", i, ctx[i]);
        out[2 * i] = (ctx[i] & 0xFFFF_FFFF) as u32;
        out[2 * i + 1] = ((ctx[i] >> 32) & 0xFFFF_FFFF) as u32;
    }
    out
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Op {
    // Upper immediates & jumps
    Lui = 0,
    Auipc = 1,
    Jal = 2,
    Jalr = 3,
    // Branches
    Beq = 4,
    Bne = 5,
    Blt = 6,
    Bge = 7,
    Bltu = 8,
    Bgeu = 9,
    // Loads
    Lb = 10,
    Lh = 11,
    Lw = 12,
    Lbu = 13,
    Lhu = 14,
    // Stores
    Sb = 15,
    Sh = 16,
    Sw = 17,
    // ALU (both reg-imm and reg-reg share the same ALU operation!)
    Add = 18,
    Sub = 19,
    Sll = 20,
    Slt = 21,
    Sltu = 22,
    Xor = 23,
    Srl = 24,
    Sra = 25,
    Or = 26,
    And = 27,
    // M-extension
    Mul = 28,
    Mulh = 29,
    Mulhsu = 30,
    Mulhu = 31,
    Div = 32,
    Divu = 33,
    Rem = 34,
    Remu = 35,
    // System / Fence / Trap (unreachable UNIMP / EBREAK in .text)
    Ecall = 36,
    Fence = 37,
    Trap = 38,
}

#[derive(Copy, Clone, Debug)]
pub struct DecodedInstr {
    pub op: Op,
    pub rd: u8,
    pub rs1: u8,
    pub rs2: u8,
    pub imm: u32,
    pub use_imm: bool,
}

#[inline]
fn sign_ext(v: u32, bits: u32) -> u32 {
    let shift = 32 - bits;
    (((v << shift) as i32) >> shift) as u32
}

pub fn decode_rv32im(instr: u32) -> Result<DecodedInstr, String> {
    let opcode = instr & 0x7f;
    let rd = ((instr >> 7) & 0x1f) as u8;
    let funct3 = (instr >> 12) & 0x7;
    let rs1 = ((instr >> 15) & 0x1f) as u8;
    let rs2 = ((instr >> 20) & 0x1f) as u8;
    let funct7 = (instr >> 25) & 0x7f;

    let imm_i = sign_ext(instr >> 20, 12);
    let imm_s = sign_ext(((instr >> 7) & 0x1f) | ((instr >> 25) << 5), 12);
    let imm_b = sign_ext(
        (((instr >> 8) & 0xf) << 1)
            | (((instr >> 25) & 0x3f) << 5)
            | (((instr >> 7) & 0x1) << 11)
            | (((instr >> 31) & 0x1) << 12),
        13,
    );
    let imm_u = instr & 0xffff_f000;
    let imm_j = sign_ext(
        (((instr >> 21) & 0x3ff) << 1)
            | (((instr >> 20) & 0x1) << 11)
            | (((instr >> 12) & 0xff) << 12)
            | (((instr >> 31) & 0x1) << 20),
        21,
    );

    match opcode {
        0x37 => Ok(DecodedInstr { op: Op::Lui, rd, rs1: 0, rs2: 0, imm: imm_u, use_imm: true }),
        0x17 => Ok(DecodedInstr { op: Op::Auipc, rd, rs1: 0, rs2: 0, imm: imm_u, use_imm: true }),
        0x6f => Ok(DecodedInstr { op: Op::Jal, rd, rs1: 0, rs2: 0, imm: imm_j, use_imm: true }),
        0x67 => {
            if funct3 != 0 {
                return Err(format!("Invalid JALR funct3={} in 0x{:08x}", funct3, instr));
            }
            Ok(DecodedInstr { op: Op::Jalr, rd, rs1, rs2: 0, imm: imm_i, use_imm: true })
        }
        0x63 => {
            let op = match funct3 {
                0 => Op::Beq,
                1 => Op::Bne,
                4 => Op::Blt,
                5 => Op::Bge,
                6 => Op::Bltu,
                7 => Op::Bgeu,
                _ => return Err(format!("Invalid branch funct3={} in 0x{:08x}", funct3, instr)),
            };
            Ok(DecodedInstr { op, rd: 0, rs1, rs2, imm: imm_b, use_imm: false })
        }
        0x03 => {
            let op = match funct3 {
                0 => Op::Lb,
                1 => Op::Lh,
                2 => Op::Lw,
                4 => Op::Lbu,
                5 => Op::Lhu,
                _ => return Err(format!("Invalid load funct3={} in 0x{:08x}", funct3, instr)),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2: 0, imm: imm_i, use_imm: true })
        }
        0x23 => {
            let op = match funct3 {
                0 => Op::Sb,
                1 => Op::Sh,
                2 => Op::Sw,
                _ => return Err(format!("Invalid store funct3={} in 0x{:08x}", funct3, instr)),
            };
            Ok(DecodedInstr { op, rd: 0, rs1, rs2, imm: imm_s, use_imm: true })
        }
        0x13 => {
            let (op, imm) = match funct3 {
                0 => (Op::Add, imm_i),
                2 => (Op::Slt, imm_i),
                3 => (Op::Sltu, imm_i),
                4 => (Op::Xor, imm_i),
                6 => (Op::Or, imm_i),
                7 => (Op::And, imm_i),
                1 if funct7 == 0x00 => (Op::Sll, (instr >> 20) & 0x1f),
                5 if funct7 == 0x00 => (Op::Srl, (instr >> 20) & 0x1f),
                5 if funct7 == 0x20 => (Op::Sra, (instr >> 20) & 0x1f),
                _ => return Err(format!("Invalid OP-IMM instr 0x{:08x}", instr)),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2: 0, imm, use_imm: true })
        }
        0x33 => {
            let op = match (funct7, funct3) {
                (0x00, 0) => Op::Add,
                (0x20, 0) => Op::Sub,
                (0x00, 1) => Op::Sll,
                (0x00, 2) => Op::Slt,
                (0x00, 3) => Op::Sltu,
                (0x00, 4) => Op::Xor,
                (0x00, 5) => Op::Srl,
                (0x20, 5) => Op::Sra,
                (0x00, 6) => Op::Or,
                (0x00, 7) => Op::And,
                // M-extension
                (0x01, 0) => Op::Mul,
                (0x01, 1) => Op::Mulh,
                (0x01, 2) => Op::Mulhsu,
                (0x01, 3) => Op::Mulhu,
                (0x01, 4) => Op::Div,
                (0x01, 5) => Op::Divu,
                (0x01, 6) => Op::Rem,
                (0x01, 7) => Op::Remu,
                _ => return Err(format!("Invalid OP instr 0x{:08x}", instr)),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2, imm: 0, use_imm: false })
        }
        0x0f => Ok(DecodedInstr { op: Op::Fence, rd: 0, rs1: 0, rs2: 0, imm: 0, use_imm: false }),
        0x73 => {
            if instr == 0x0000_0073 {
                Ok(DecodedInstr { op: Op::Ecall, rd: 0, rs1: 0, rs2: 0, imm: 0, use_imm: false })
            } else if instr == 0x0010_0073 || instr == 0xc000_1073 {
                // EBREAK (0x00100073) and UNIMP (0xc0001073): unreachable compiler trap blocks in .text.
                // Decoded cleanly into ROM as Op::Trap, rejected on execution in the emulator.
                // The AIR forbids it only when `profile.forbid_trap()`; other profiles refuse such ELFs in
                // `PublicStatement::from_elf_and_io`.
                Ok(DecodedInstr { op: Op::Trap, rd: 0, rs1: 0, rs2: 0, imm: 0, use_imm: false })
            } else {
                Err(format!("Unsupported SYSTEM instr 0x{:08x}", instr))
            }
        }
        _ => Err(format!("Unknown RV32IM opcode 0x{:02x} in instr 0x{:08x}", opcode, instr)),
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum MemKind {
    None,
    Load,
    Store,
}

#[derive(Copy, Clone, Debug)]
pub struct MemAccess {
    pub kind: MemKind,
    pub byte_addr: u32,
    pub word_addr: u32,
    pub byte_off: u8,
    pub width: u8, // 1, 2, or 4
    pub old_word: u32,
    pub new_word: u32,
}

impl Default for MemAccess {
    fn default() -> Self {
        Self {
            kind: MemKind::None,
            byte_addr: 0,
            word_addr: 0,
            byte_off: 0,
            width: 0,
            old_word: 0,
            new_word: 0,
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub struct StepRecord {
    pub clk: u32,
    pub pc: u32,
    pub next_pc: u32,
    pub instr: u32,
    pub decoded: DecodedInstr,
    pub rs1_val: u32,
    pub rs2_val: u32,
    pub rd_written: u8, // actual rd written (0 if no write or rd == 0)
    pub rd_val: u32,
    pub mem: MemAccess,
    pub is_ecall: bool,
    pub syscall_id: u32, // a7 on ecall
    pub ecall_a0: u32,
    pub ecall_a1: u32,
    pub ecall_ret: u32,
    pub halted_here: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct P2CallEvent {
    pub clk: u32,
    pub in_ptr: u32,
    pub out_ptr: u32,
    pub r_vals: [u32; 16],
    pub r_prev_ts: [u32; 16],
    pub w_old_vals: [u32; 8],
    pub w_prev_ts: [u32; 8],
    pub out_vals: [u32; 8],
}

#[derive(Clone, Debug)]
pub struct ExecutionTrace {
    pub pc_init: u32,
    pub prog_hash: [u8; 32],
    pub pub_inputs: Vec<u32>,
    pub priv_witness: Vec<u32>,
    pub pub_outputs: BTreeMap<u32, u32>,
    pub exit_code: u32,
    pub halted: bool,
    pub steps: Vec<StepRecord>,
    pub p2_calls: Vec<P2CallEvent>,
    pub final_regs: [u32; 32],
    pub final_mem: BTreeMap<u32, u32>,
}

/// Execute an `ElfImage` to `HALT` (or `max_cycles`), recording every cycle (with zero `ctx`).
pub fn emulate_elf(
    elf: &ElfImage,
    pub_inputs: &[u32],
    priv_witness: &[u32],
    max_cycles: usize,
) -> Result<ExecutionTrace, String> {
    emulate_elf_with_ctx(elf, pub_inputs, priv_witness, &[0u64; 4], max_cycles)
}

/// Execute an `ElfImage` to `HALT` (or `max_cycles`), exposing 4 × 56-bit `ctx` limbs via
/// `SYSCALL_READ_PUB` indices `8..15` (`SYSCALL_READ_CTX`).
pub fn emulate_elf_with_ctx(
    elf: &ElfImage,
    pub_inputs: &[u32],
    priv_witness: &[u32],
    ctx: &[u64; 4],
    max_cycles: usize,
) -> Result<ExecutionTrace, String> {
    let ctx_words = ctx_limbs_to_u32_words(ctx);
    let mut regs = [0u32; 32];
    let mut mem = elf.init_words.clone();
    let mut mem_ts: BTreeMap<u32, u32> = elf.init_words.keys().map(|&a| (a, 0u32)).collect();
    let mut pc = elf.pc_init;
    let mut pub_outputs: BTreeMap<u32, u32> = BTreeMap::new();
    let mut steps = Vec::new();
    let mut p2_calls = Vec::new();
    let mut halted = false;
    let mut exit_code = 0u32;

    for cyc in 0..max_cycles {
        let clk = (cyc as u32) + 1;
        let instr = *elf.code_words.get(&pc).ok_or_else(|| {
            format!("Cycle {}: PC 0x{:08x} outside executable code ROM", cyc, pc)
        })?;
        let dec = decode_rv32im(instr)?;
        let rs1_val = regs[dec.rs1 as usize];
        let rs2_val = regs[dec.rs2 as usize];
        let mut next_pc = pc.wrapping_add(4);
        let mut rd_written = 0u8;
        let mut rd_val = 0u32;
        let mut mem_acc = MemAccess::default();
        let mut is_ecall = false;
        let mut syscall_id = 0u32;
        let mut ecall_a0 = 0u32;
        let mut ecall_a1 = 0u32;
        let mut ecall_ret = 0u32;
        let mut halted_here = false;

        let op_b = if dec.use_imm { dec.imm } else { rs2_val };

        match dec.op {
            Op::Lui => {
                rd_written = dec.rd;
                rd_val = dec.imm;
            }
            Op::Auipc => {
                rd_written = dec.rd;
                rd_val = pc.wrapping_add(dec.imm);
            }
            Op::Jal => {
                rd_written = dec.rd;
                rd_val = pc.wrapping_add(4);
                next_pc = pc.wrapping_add(dec.imm);
            }
            Op::Jalr => {
                rd_written = dec.rd;
                rd_val = pc.wrapping_add(4);
                next_pc = rs1_val.wrapping_add(dec.imm) & !1u32;
            }
            Op::Beq => {
                if rs1_val == rs2_val { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Bne => {
                if rs1_val != rs2_val { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Blt => {
                if (rs1_val as i32) < (rs2_val as i32) { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Bge => {
                if (rs1_val as i32) >= (rs2_val as i32) { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Bltu => {
                if rs1_val < rs2_val { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Bgeu => {
                if rs1_val >= rs2_val { next_pc = pc.wrapping_add(dec.imm); }
            }
            Op::Lb | Op::Lh | Op::Lw | Op::Lbu | Op::Lhu => {
                let byte_addr = rs1_val.wrapping_add(dec.imm);
                let word_addr = byte_addr & !3u32;
                let byte_off = (byte_addr & 3u32) as u8;
                let width: u8 = match dec.op {
                    Op::Lb | Op::Lbu => 1,
                    Op::Lh | Op::Lhu => 2,
                    Op::Lw => 4,
                    _ => unreachable!(),
                };
                if (width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0) {
                    return Err(format!("Unaligned load at 0x{:08x} (width {})", byte_addr, width));
                }
                let word = *mem.get(&word_addr).unwrap_or(&0);
                mem_ts.insert(word_addr, 4 * clk + 3);
                let shifted = word >> (byte_off * 8);
                let loaded = match dec.op {
                    Op::Lb => ((shifted as u8) as i8) as i32 as u32,
                    Op::Lbu => (shifted & 0xff) as u32,
                    Op::Lh => ((shifted as u16) as i16) as i32 as u32,
                    Op::Lhu => (shifted & 0xffff) as u32,
                    Op::Lw => word,
                    _ => unreachable!(),
                };
                mem_acc = MemAccess {
                    kind: MemKind::Load,
                    byte_addr,
                    word_addr,
                    byte_off,
                    width,
                    old_word: word,
                    new_word: word,
                };
                rd_written = dec.rd;
                rd_val = loaded;
            }
            Op::Sb | Op::Sh | Op::Sw => {
                let byte_addr = rs1_val.wrapping_add(dec.imm);
                let word_addr = byte_addr & !3u32;
                let byte_off = (byte_addr & 3u32) as u8;
                let width: u8 = match dec.op {
                    Op::Sb => 1,
                    Op::Sh => 2,
                    Op::Sw => 4,
                    _ => unreachable!(),
                };
                if (width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0) {
                    return Err(format!("Unaligned store at 0x{:08x} (width {})", byte_addr, width));
                }
                let old_word = *mem.get(&word_addr).unwrap_or(&0);
                let shift = (byte_off * 8) as u32;
                let mask = match width {
                    1 => 0xffu32 << shift,
                    2 => 0xffffu32 << shift,
                    4 => 0xffff_ffffu32,
                    _ => unreachable!(),
                };
                let new_word = (old_word & !mask) | ((rs2_val << shift) & mask);
                mem.insert(word_addr, new_word);
                mem_ts.insert(word_addr, 4 * clk + 3);
                mem_acc = MemAccess {
                    kind: MemKind::Store,
                    byte_addr,
                    word_addr,
                    byte_off,
                    width,
                    old_word,
                    new_word,
                };
            }
            Op::Add => {
                rd_written = dec.rd;
                rd_val = rs1_val.wrapping_add(op_b);
            }
            Op::Sub => {
                rd_written = dec.rd;
                rd_val = rs1_val.wrapping_sub(op_b);
            }
            Op::Sll => {
                rd_written = dec.rd;
                rd_val = rs1_val.wrapping_shl(op_b & 31);
            }
            Op::Slt => {
                rd_written = dec.rd;
                rd_val = if (rs1_val as i32) < (op_b as i32) { 1 } else { 0 };
            }
            Op::Sltu => {
                rd_written = dec.rd;
                rd_val = if rs1_val < op_b { 1 } else { 0 };
            }
            Op::Xor => {
                rd_written = dec.rd;
                rd_val = rs1_val ^ op_b;
            }
            Op::Srl => {
                rd_written = dec.rd;
                rd_val = rs1_val.wrapping_shr(op_b & 31);
            }
            Op::Sra => {
                rd_written = dec.rd;
                rd_val = ((rs1_val as i32).wrapping_shr(op_b & 31)) as u32;
            }
            Op::Or => {
                rd_written = dec.rd;
                rd_val = rs1_val | op_b;
            }
            Op::And => {
                rd_written = dec.rd;
                rd_val = rs1_val & op_b;
            }
            Op::Mul => {
                rd_written = dec.rd;
                rd_val = rs1_val.wrapping_mul(rs2_val);
            }
            Op::Mulh => {
                rd_written = dec.rd;
                let prod = (rs1_val as i32 as i64).wrapping_mul(rs2_val as i32 as i64);
                rd_val = ((prod as u64) >> 32) as u32;
            }
            Op::Mulhsu => {
                rd_written = dec.rd;
                let prod = (rs1_val as i32 as i64).wrapping_mul(rs2_val as u64 as i64);
                rd_val = ((prod as u64) >> 32) as u32;
            }
            Op::Mulhu => {
                rd_written = dec.rd;
                let prod = (rs1_val as u64).wrapping_mul(rs2_val as u64);
                rd_val = (prod >> 32) as u32;
            }
            Op::Div => {
                rd_written = dec.rd;
                let a = rs1_val as i32;
                let b = rs2_val as i32;
                rd_val = if b == 0 {
                    0xffff_ffff
                } else if a == i32::MIN && b == -1 {
                    i32::MIN as u32
                } else {
                    a.wrapping_div(b) as u32
                };
            }
            Op::Divu => {
                rd_written = dec.rd;
                rd_val = if rs2_val == 0 { 0xffff_ffff } else { rs1_val / rs2_val };
            }
            Op::Rem => {
                rd_written = dec.rd;
                let a = rs1_val as i32;
                let b = rs2_val as i32;
                rd_val = if b == 0 {
                    rs1_val
                } else if a == i32::MIN && b == -1 {
                    0
                } else {
                    a.wrapping_rem(b) as u32
                };
            }
            Op::Remu => {
                rd_written = dec.rd;
                rd_val = if rs2_val == 0 { rs1_val } else { rs1_val % rs2_val };
            }
            Op::Fence => {}
            Op::Trap => {
                return Err(format!(
                    "Cycle {}: executed TRAP instruction (0x{:08x}) at PC 0x{:08x}",
                    cyc, instr, pc
                ));
            }
            Op::Ecall => {
                is_ecall = true;
                syscall_id = regs[17]; // a7
                ecall_a0 = regs[10];   // a0
                ecall_a1 = regs[11];   // a1
                match syscall_id {
                    SYSCALL_HALT => {
                        exit_code = ecall_a0;
                        halted = true;
                        halted_here = true;
                        next_pc = pc; // freeze PC on HALT
                    }
                    SYSCALL_READ_PUB => {
                        let idx = ecall_a0 as usize;
                        ecall_ret = if idx < SYSCALL_READ_CTX_BASE as usize {
                            *pub_inputs.get(idx).unwrap_or(&0)
                        } else if idx < (SYSCALL_READ_CTX_BASE as usize) + CTX_U32_WORDS {
                            ctx_words[idx - SYSCALL_READ_CTX_BASE as usize]
                        } else {
                            return Err(format!(
                                "Cycle {}: READ_PUB index {} out of range (0..15)",
                                cyc, idx
                            ));
                        };
                        rd_written = 10; // a0
                        rd_val = ecall_ret;
                    }
                    SYSCALL_READ_WIT => {
                        let idx = ecall_a0 as usize;
                        ecall_ret = *priv_witness.get(idx).unwrap_or(&0);
                        rd_written = 10; // a0
                        rd_val = ecall_ret;
                    }
                    SYSCALL_WRITE_OUT => {
                        pub_outputs.insert(ecall_a0, ecall_a1);
                    }
                    SYSCALL_POSEIDON2_COMPRESS => {
                        let in_ptr = ecall_a0;
                        let out_ptr = ecall_a1;
                        if (in_ptr & 3) != 0 || (out_ptr & 3) != 0 {
                            return Err(format!(
                                "Cycle {}: SYSCALL_POSEIDON2_COMPRESS unaligned ptrs in=0x{:08x} out=0x{:08x}",
                                cyc, in_ptr, out_ptr
                            ));
                        }
                        if in_ptr >= 0xFF00_0000 || out_ptr >= 0xFF00_0000 {
                            return Err(format!(
                                "Cycle {}: SYSCALL_POSEIDON2_COMPRESS ptr >= 0xFF00_0000 in=0x{:08x} out=0x{:08x}",
                                cyc, in_ptr, out_ptr
                            ));
                        }
                        let ts_r = 4 * clk + 1;
                        let ts_w = 4 * clk + 2;
                        let mut r_vals = [0u32; 16];
                        let mut r_prev_ts = [0u32; 16];
                        // CRITICAL OVERLAP ORDERING: Read ALL 16 words FIRST at ts_r = 4*clk + 1
                        for i in 0..16 {
                            let addr = in_ptr + 4 * (i as u32);
                            let val = *mem.entry(addr).or_insert(0);
                            let prev_ts = *mem_ts.entry(addr).or_insert(0);
                            r_vals[i] = val;
                            r_prev_ts[i] = prev_ts;
                            mem_ts.insert(addr, ts_r);
                        }
                        let out_vals = compress16_u32(&r_vals);
                        let mut w_old_vals = [0u32; 8];
                        let mut w_prev_ts = [0u32; 8];
                        // THEN write ALL 8 words at ts_w = 4*clk + 2 (overlap sees prev_ts == ts_r!)
                        for j in 0..8 {
                            let addr = out_ptr + 4 * (j as u32);
                            let old_val = *mem.entry(addr).or_insert(0);
                            let prev_ts = *mem_ts.entry(addr).or_insert(0);
                            w_old_vals[j] = old_val;
                            w_prev_ts[j] = prev_ts;
                            mem.insert(addr, out_vals[j]);
                            mem_ts.insert(addr, ts_w);
                        }
                        p2_calls.push(P2CallEvent {
                            clk,
                            in_ptr,
                            out_ptr,
                            r_vals,
                            r_prev_ts,
                            w_old_vals,
                            w_prev_ts,
                            out_vals,
                        });
                        // Leave a0 unchanged (rd_written = 0), advance pc -> pc + 4
                    }
                    other => {
                        return Err(format!("Cycle {}: unknown ECALL syscall a7={}", cyc, other));
                    }
                }
            }
        }

        if rd_written != 0 {
            regs[rd_written as usize] = rd_val;
        } else {
            rd_val = 0;
        }
        regs[0] = 0;

        steps.push(StepRecord {
            clk,
            pc,
            next_pc,
            instr,
            decoded: dec,
            rs1_val,
            rs2_val,
            rd_written,
            rd_val,
            mem: mem_acc,
            is_ecall,
            syscall_id,
            ecall_a0,
            ecall_a1,
            ecall_ret,
            halted_here,
        });

        pc = next_pc;
        if halted {
            break;
        }
    }

    if !halted {
        return Err(format!("Guest did not HALT within {} cycles (pc=0x{:08x})", max_cycles, pc));
    }

    Ok(ExecutionTrace {
        pc_init: elf.pc_init,
        prog_hash: elf.prog_hash,
        pub_inputs: pub_inputs.to_vec(),
        priv_witness: priv_witness.to_vec(),
        pub_outputs,
        exit_code,
        halted,
        steps,
        p2_calls,
        final_regs: regs,
        final_mem: mem,
    })
}

/// Helper: pack a byte slice (<= 55 bytes) into `sha256_preimage.elf` private witness words `[len, w0, w1, ...]`.
pub fn pack_sha256_witness(msg: &[u8]) -> Vec<u32> {
    assert!(msg.len() <= 55);
    let n_words = (msg.len() + 3) / 4;
    let mut wit = Vec::with_capacity(1 + n_words);
    wit.push(msg.len() as u32);
    for w in 0..n_words {
        let mut word = 0u32;
        for b in 0..4 {
            let idx = 4 * w + b;
            let byte = if idx < msg.len() { msg[idx] } else { 0 };
            word |= (byte as u32) << (24 - 8 * b);
        }
        wit.push(word);
    }
    wit
}

// ========================================================================= Multi-Chunk IVC Slicer

#[derive(Clone, Debug)]
pub struct ChunkExecTrace {
    pub chunk_idx: usize,
    pub pc_in: u32,
    pub pc_out: u32,
    pub halted_in: bool,
    pub halted_out: bool,
    pub exit_code_in: u32,
    pub exit_code_out: u32,
    pub regs_in: [u32; 32],
    pub regs_out: [u32; 32],
    pub rw_mem_in: Vec<u32>,  // len = CHUNK_RW_WORDS (992) at 0x0002_0000 + 4*i
    pub rw_mem_out: Vec<u32>, // len = CHUNK_RW_WORDS (992)
    pub steps: Vec<StepRecord>,
    pub p2_calls: Vec<P2CallEvent>,
    pub pub_outputs: BTreeMap<u32, u32>, // non-empty ONLY on the unique halting chunk
}

#[derive(Clone, Debug)]
pub struct ChunkedExecution {
    pub chunks: Vec<ChunkExecTrace>,
    pub total_cycles: usize,
    pub total_p2_calls: usize,
    pub exit_code: u32,
    pub pub_outputs: BTreeMap<u32, u32>,
}

/// Execute an `ElfImage` under the fixed multi-chunk IVC memory model and slice into `K` (power of 2 `>= 2`)
/// `L0B_CHUNK_P2` chunks (`<= 4,095` cycles & `<= 128` P2 calls per chunk).
pub fn emulate_elf_chunked(
    elf: &ElfImage,
    pub_inputs: &[u32],
    priv_witness: &[u32],
    ctx: &[u64; 4],
    max_total_cycles: usize,
    min_chunks: usize,
) -> Result<ChunkedExecution, String> {
    if elf.pc_init != CHUNK_PC_INIT {
        return Err(format!(
            "Chunk ELF pc_init 0x{:08x} != required CHUNK_PC_INIT 0x{:08x}",
            elf.pc_init, CHUNK_PC_INIT
        ));
    }
    let rw_end = CHUNK_RW_BASE + (4 * CHUNK_RW_WORDS as u32);
    let mut ro_mem: BTreeMap<u32, u32> = BTreeMap::new();
    for (&addr, &val) in &elf.init_words {
        if addr < CHUNK_RW_BASE {
            ro_mem.insert(addr, val);
        } else if addr < rw_end {
            if val != 0 {
                return Err(format!(
                    "Chunk ELF has non-zero initialized RW word at 0x{:08x} = 0x{:08x} (.data forbidden; use .rodata + .bss)",
                    addr, val
                ));
            }
        } else {
            return Err(format!(
                "Chunk ELF init word at 0x{:08x} exceeds RW RAM top 0x{:08x}",
                addr, rw_end
            ));
        }
    }

    let ctx_words = ctx_limbs_to_u32_words(ctx);
    let mut regs = [0u32; 32];
    let mut rw_mem = vec![0u32; CHUNK_RW_WORDS];
    let mut pc = CHUNK_PC_INIT;
    let mut halted = false;
    let mut exit_code = 0u32;
    let mut all_pub_outputs: BTreeMap<u32, u32> = BTreeMap::new();

    let mut chunks: Vec<ChunkExecTrace> = Vec::new();
    let mut total_cycles = 0usize;
    let mut total_p2_calls = 0usize;

    let read_word = |waddr: u32, rw: &[u32]| -> Result<u32, String> {
        if waddr >= CHUNK_RW_BASE && waddr < rw_end && (waddr & 3) == 0 {
            Ok(rw[((waddr - CHUNK_RW_BASE) >> 2) as usize])
        } else if let Some(&v) = ro_mem.get(&waddr) {
            Ok(v)
        } else {
            Err(format!(
                "Chunk load/read at 0x{:08x} outside RO .rodata and RW RAM [0x{:08x}, 0x{:08x})",
                waddr, CHUNK_RW_BASE, rw_end
            ))
        }
    };

    while !halted {
        if total_cycles >= max_total_cycles {
            return Err(format!(
                "Chunked guest did not HALT within {} total cycles (pc=0x{:08x})",
                max_total_cycles, pc
            ));
        }

        let chunk_pc_in = pc;
        let chunk_regs_in = regs;
        let chunk_rw_in = rw_mem.clone();
        let mut chunk_steps: Vec<StepRecord> = Vec::new();
        let mut chunk_p2: Vec<P2CallEvent> = Vec::new();
        let mut chunk_outputs: BTreeMap<u32, u32> = BTreeMap::new();

        // Chunk-local RAM timestamps reset to 0 at start of every chunk
        let mut mem_ts: BTreeMap<u32, u32> = BTreeMap::new();

        while !halted
            && chunk_steps.len() < CHUNK_MAX_CYCLES
            && chunk_p2.len() < CHUNK_MAX_P2
            && total_cycles < max_total_cycles
        {
            let clk = (chunk_steps.len() as u32) + 1;
            let instr = *elf.code_words.get(&pc).ok_or_else(|| {
                format!("Total cycle {}: PC 0x{:08x} outside executable code ROM", total_cycles, pc)
            })?;
            let dec = decode_rv32im(instr)?;
            let rs1_val = regs[dec.rs1 as usize];
            let rs2_val = regs[dec.rs2 as usize];
            let mut next_pc = pc.wrapping_add(4);
            let mut rd_written = 0u8;
            let mut rd_val = 0u32;
            let mut mem_acc = MemAccess::default();
            let mut is_ecall = false;
            let mut syscall_id = 0u32;
            let mut ecall_a0 = 0u32;
            let mut ecall_a1 = 0u32;
            let mut ecall_ret = 0u32;
            let mut halted_here = false;

            let op_b = if dec.use_imm { dec.imm } else { rs2_val };

            match dec.op {
                Op::Lui => { rd_written = dec.rd; rd_val = dec.imm; }
                Op::Auipc => { rd_written = dec.rd; rd_val = pc.wrapping_add(dec.imm); }
                Op::Jal => { rd_written = dec.rd; rd_val = pc.wrapping_add(4); next_pc = pc.wrapping_add(dec.imm); }
                Op::Jalr => { rd_written = dec.rd; rd_val = pc.wrapping_add(4); next_pc = rs1_val.wrapping_add(dec.imm) & !1u32; }
                Op::Beq => { if rs1_val == rs2_val { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Bne => { if rs1_val != rs2_val { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Blt => { if (rs1_val as i32) < (rs2_val as i32) { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Bge => { if (rs1_val as i32) >= (rs2_val as i32) { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Bltu => { if rs1_val < rs2_val { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Bgeu => { if rs1_val >= rs2_val { next_pc = pc.wrapping_add(dec.imm); } }
                Op::Lb | Op::Lh | Op::Lw | Op::Lbu | Op::Lhu => {
                    let byte_addr = rs1_val.wrapping_add(dec.imm);
                    let word_addr = byte_addr & !3u32;
                    let byte_off = (byte_addr & 3u32) as u8;
                    let width: u8 = match dec.op {
                        Op::Lb | Op::Lbu => 1,
                        Op::Lh | Op::Lhu => 2,
                        Op::Lw => 4,
                        _ => unreachable!(),
                    };
                    if (width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0) {
                        return Err(format!("Unaligned load at 0x{:08x} (width {})", byte_addr, width));
                    }
                    let word = read_word(word_addr, &rw_mem)?;
                    mem_ts.insert(word_addr, 4 * clk + 3);
                    let shifted = word >> (byte_off * 8);
                    let loaded = match dec.op {
                        Op::Lb => ((shifted as u8) as i8) as i32 as u32,
                        Op::Lbu => (shifted & 0xff) as u32,
                        Op::Lh => ((shifted as u16) as i16) as i32 as u32,
                        Op::Lhu => (shifted & 0xffff) as u32,
                        Op::Lw => word,
                        _ => unreachable!(),
                    };
                    mem_acc = MemAccess {
                        kind: MemKind::Load,
                        byte_addr,
                        word_addr,
                        byte_off,
                        width,
                        old_word: word,
                        new_word: word,
                    };
                    rd_written = dec.rd;
                    rd_val = loaded;
                }
                Op::Sb | Op::Sh | Op::Sw => {
                    let byte_addr = rs1_val.wrapping_add(dec.imm);
                    let word_addr = byte_addr & !3u32;
                    let byte_off = (byte_addr & 3u32) as u8;
                    let width: u8 = match dec.op {
                        Op::Sb => 1,
                        Op::Sh => 2,
                        Op::Sw => 4,
                        _ => unreachable!(),
                    };
                    if (width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0) {
                        return Err(format!("Unaligned store at 0x{:08x} (width {})", byte_addr, width));
                    }
                    if word_addr < CHUNK_RW_BASE || word_addr >= rw_end {
                        return Err(format!(
                            "Store to 0x{:08x} outside RW RAM [0x{:08x}, 0x{:08x}) (RO .rodata write forbidden!)",
                            word_addr, CHUNK_RW_BASE, rw_end
                        ));
                    }
                    let idx = ((word_addr - CHUNK_RW_BASE) >> 2) as usize;
                    let old_word = rw_mem[idx];
                    let shift = (byte_off * 8) as u32;
                    let mask = match width {
                        1 => 0xffu32 << shift,
                        2 => 0xffffu32 << shift,
                        4 => 0xffff_ffffu32,
                        _ => unreachable!(),
                    };
                    let new_word = (old_word & !mask) | ((rs2_val << shift) & mask);
                    rw_mem[idx] = new_word;
                    mem_ts.insert(word_addr, 4 * clk + 3);
                    mem_acc = MemAccess {
                        kind: MemKind::Store,
                        byte_addr,
                        word_addr,
                        byte_off,
                        width,
                        old_word,
                        new_word,
                    };
                }
                Op::Add => { rd_written = dec.rd; rd_val = rs1_val.wrapping_add(op_b); }
                Op::Sub => { rd_written = dec.rd; rd_val = rs1_val.wrapping_sub(op_b); }
                Op::Sll => { rd_written = dec.rd; rd_val = rs1_val.wrapping_shl(op_b & 31); }
                Op::Slt => { rd_written = dec.rd; rd_val = if (rs1_val as i32) < (op_b as i32) { 1 } else { 0 }; }
                Op::Sltu => { rd_written = dec.rd; rd_val = if rs1_val < op_b { 1 } else { 0 }; }
                Op::Xor => { rd_written = dec.rd; rd_val = rs1_val ^ op_b; }
                Op::Srl => { rd_written = dec.rd; rd_val = rs1_val.wrapping_shr(op_b & 31); }
                Op::Sra => { rd_written = dec.rd; rd_val = ((rs1_val as i32).wrapping_shr(op_b & 31)) as u32; }
                Op::Or => { rd_written = dec.rd; rd_val = rs1_val | op_b; }
                Op::And => { rd_written = dec.rd; rd_val = rs1_val & op_b; }
                Op::Mul => { rd_written = dec.rd; rd_val = rs1_val.wrapping_mul(rs2_val); }
                Op::Mulh => {
                    rd_written = dec.rd;
                    let prod = (rs1_val as i32 as i64).wrapping_mul(rs2_val as i32 as i64);
                    rd_val = ((prod as u64) >> 32) as u32;
                }
                Op::Mulhsu => {
                    rd_written = dec.rd;
                    let prod = (rs1_val as i32 as i64).wrapping_mul(rs2_val as u64 as i64);
                    rd_val = ((prod as u64) >> 32) as u32;
                }
                Op::Mulhu => {
                    rd_written = dec.rd;
                    let prod = (rs1_val as u64).wrapping_mul(rs2_val as u64);
                    rd_val = (prod >> 32) as u32;
                }
                Op::Div => {
                    rd_written = dec.rd;
                    let a = rs1_val as i32;
                    let b = rs2_val as i32;
                    rd_val = if b == 0 { 0xffff_ffff }
                        else if a == i32::MIN && b == -1 { i32::MIN as u32 }
                        else { a.wrapping_div(b) as u32 };
                }
                Op::Divu => {
                    rd_written = dec.rd;
                    rd_val = if rs2_val == 0 { 0xffff_ffff } else { rs1_val / rs2_val };
                }
                Op::Rem => {
                    rd_written = dec.rd;
                    let a = rs1_val as i32;
                    let b = rs2_val as i32;
                    rd_val = if b == 0 { rs1_val }
                        else if a == i32::MIN && b == -1 { 0 }
                        else { a.wrapping_rem(b) as u32 };
                }
                Op::Remu => {
                    rd_written = dec.rd;
                    rd_val = if rs2_val == 0 { rs1_val } else { rs1_val % rs2_val };
                }
                Op::Fence => {}
                Op::Trap => {
                    return Err(format!("Cycle {}: executed TRAP at PC 0x{:08x}", total_cycles, pc));
                }
                Op::Ecall => {
                    is_ecall = true;
                    syscall_id = regs[17];
                    ecall_a0 = regs[10];
                    ecall_a1 = regs[11];
                    match syscall_id {
                        SYSCALL_HALT => {
                            exit_code = ecall_a0;
                            halted = true;
                            halted_here = true;
                            next_pc = pc;
                        }
                        SYSCALL_READ_PUB => {
                            let idx = ecall_a0 as usize;
                            ecall_ret = if idx < SYSCALL_READ_CTX_BASE as usize {
                                *pub_inputs.get(idx).unwrap_or(&0)
                            } else if idx < (SYSCALL_READ_CTX_BASE as usize) + CTX_U32_WORDS {
                                ctx_words[idx - SYSCALL_READ_CTX_BASE as usize]
                            } else {
                                return Err(format!("Cycle {}: READ_PUB idx {} out of range", total_cycles, idx));
                            };
                            rd_written = 10;
                            rd_val = ecall_ret;
                        }
                        SYSCALL_READ_WIT => {
                            let idx = ecall_a0 as usize;
                            ecall_ret = *priv_witness.get(idx).unwrap_or(&0);
                            rd_written = 10;
                            rd_val = ecall_ret;
                        }
                        SYSCALL_WRITE_OUT => {
                            chunk_outputs.insert(ecall_a0, ecall_a1);
                            all_pub_outputs.insert(ecall_a0, ecall_a1);
                        }
                        SYSCALL_POSEIDON2_COMPRESS => {
                            let in_ptr = ecall_a0;
                            let out_ptr = ecall_a1;
                            if (in_ptr & 3) != 0 || (out_ptr & 3) != 0 {
                                return Err(format!("Cycle {}: P2 unaligned ptrs", total_cycles));
                            }
                            if out_ptr < CHUNK_RW_BASE || out_ptr + 32 > rw_end {
                                return Err(format!(
                                    "Cycle {}: P2 out_ptr 0x{:08x} outside RW RAM [0x{:08x}, 0x{:08x})",
                                    total_cycles, out_ptr, CHUNK_RW_BASE, rw_end
                                ));
                            }
                            let ts_r = 4 * clk + 1;
                            let ts_w = 4 * clk + 2;
                            let mut r_vals = [0u32; 16];
                            let mut r_prev_ts = [0u32; 16];
                            for i in 0..16 {
                                let addr = in_ptr + 4 * (i as u32);
                                r_vals[i] = read_word(addr, &rw_mem)?;
                                r_prev_ts[i] = *mem_ts.get(&addr).unwrap_or(&0);
                                mem_ts.insert(addr, ts_r);
                            }
                            let out_vals = compress16_u32(&r_vals);
                            let mut w_old_vals = [0u32; 8];
                            let mut w_prev_ts = [0u32; 8];
                            for j in 0..8 {
                                let addr = out_ptr + 4 * (j as u32);
                                let idx = ((addr - CHUNK_RW_BASE) >> 2) as usize;
                                w_old_vals[j] = rw_mem[idx];
                                w_prev_ts[j] = *mem_ts.get(&addr).unwrap_or(&0);
                                rw_mem[idx] = out_vals[j];
                                mem_ts.insert(addr, ts_w);
                            }
                            chunk_p2.push(P2CallEvent {
                                clk,
                                in_ptr,
                                out_ptr,
                                r_vals,
                                r_prev_ts,
                                w_old_vals,
                                w_prev_ts,
                                out_vals,
                            });
                            total_p2_calls += 1;
                        }
                        other => {
                            return Err(format!("Cycle {}: unknown ECALL a7={}", total_cycles, other));
                        }
                    }
                }
            }

            if rd_written != 0 {
                regs[rd_written as usize] = rd_val;
            } else {
                rd_val = 0;
            }
            regs[0] = 0;

            chunk_steps.push(StepRecord {
                clk,
                pc,
                next_pc,
                instr,
                decoded: dec,
                rs1_val,
                rs2_val,
                rd_written,
                rd_val,
                mem: mem_acc,
                is_ecall,
                syscall_id,
                ecall_a0,
                ecall_a1,
                ecall_ret,
                halted_here,
            });

            pc = next_pc;
            total_cycles += 1;
            if halted {
                break;
            }
        }

        if !halted && !chunk_outputs.is_empty() {
            return Err(format!(
                "Chunk {} emitted WRITE_OUT without halting in the same chunk (guests must emit WRITE_OUT right before HALT)",
                chunks.len()
            ));
        }

        chunks.push(ChunkExecTrace {
            chunk_idx: chunks.len(),
            pc_in: chunk_pc_in,
            pc_out: pc,
            halted_in: false,
            halted_out: halted,
            exit_code_in: 0,
            exit_code_out: if halted { exit_code } else { 0 },
            regs_in: chunk_regs_in,
            regs_out: regs,
            rw_mem_in: chunk_rw_in,
            rw_mem_out: rw_mem.clone(),
            steps: chunk_steps,
            p2_calls: chunk_p2,
            pub_outputs: chunk_outputs,
        });
    }

    // Pad chunks to next power of 2 >= max(2, min_chunks)
    let target_k = chunks.len().max(min_chunks).max(2).next_power_of_two();
    while chunks.len() < target_k {
        chunks.push(ChunkExecTrace {
            chunk_idx: chunks.len(),
            pc_in: pc,
            pc_out: pc,
            halted_in: true,
            halted_out: true,
            exit_code_in: exit_code,
            exit_code_out: exit_code,
            regs_in: regs,
            regs_out: regs,
            rw_mem_in: rw_mem.clone(),
            rw_mem_out: rw_mem.clone(),
            steps: Vec::new(),
            p2_calls: Vec::new(),
            pub_outputs: BTreeMap::new(),
        });
    }

    Ok(ChunkedExecution {
        chunks,
        total_cycles,
        total_p2_calls,
        exit_code,
        pub_outputs: all_pub_outputs,
    })
}
