#![cfg(not(target_arch = "riscv32"))]

//! Host-side ELF32 parser + cycle-accurate RV32IM emulator matching
//! `bch-reccpu/prover/src/{elf.rs, emu.rs}` semantics 1-to-1.
//!
//! Verifies all 3 compiled Rust `#![no_std]` ELFs in `build/`:
//! - `rust_sha256.elf`
//! - `rust_rollup_compact.elf`
//! - `rust_rollup_sha256.elf`

use std::collections::BTreeMap;
use std::path::PathBuf;

use bch_reccpu_guests_rs::rollup::{
    compute_root_compact, compute_root_sha256, Account, MAX_ACCOUNTS,
};
use bch_reccpu_guests_rs::sha256::sha256_bytes;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS32: u8 = 1;
const ELFDATA2LSB: u8 = 1;
const ET_EXEC: u16 = 2;
const EM_RISCV: u16 = 243;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

const SYSCALL_HALT: u32 = 0;
const SYSCALL_READ_PUB: u32 = 1;
const SYSCALL_READ_WIT: u32 = 2;
const SYSCALL_WRITE_OUT: u32 = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Op {
    Lui, Auipc, Jal, Jalr,
    Beq, Bne, Blt, Bge, Bltu, Bgeu,
    Lb, Lh, Lw, Lbu, Lhu,
    Sb, Sh, Sw,
    Add, Sub, Sll, Slt, Sltu, Xor, Srl, Sra, Or, And,
    Mul, Mulh, Mulhsu, Mulhu, Div, Divu, Rem, Remu,
    Ecall, Fence,
}

#[derive(Copy, Clone, Debug)]
struct DecodedInstr {
    op: Op,
    rd: u8,
    rs1: u8,
    rs2: u8,
    imm: u32,
    use_imm: bool,
}

fn sign_ext(v: u32, bits: u32) -> u32 {
    let shift = 32 - bits;
    (((v << shift) as i32) >> shift) as u32
}

fn decode_rv32im(instr: u32) -> Result<DecodedInstr, String> {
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
                return Err(format!("Invalid JALR funct3={funct3} in 0x{instr:08x}"));
            }
            Ok(DecodedInstr { op: Op::Jalr, rd, rs1, rs2: 0, imm: imm_i, use_imm: true })
        }
        0x63 => {
            let op = match funct3 {
                0 => Op::Beq, 1 => Op::Bne, 4 => Op::Blt,
                5 => Op::Bge, 6 => Op::Bltu, 7 => Op::Bgeu,
                _ => return Err(format!("Invalid branch funct3={funct3} in 0x{instr:08x}")),
            };
            Ok(DecodedInstr { op, rd: 0, rs1, rs2, imm: imm_b, use_imm: false })
        }
        0x03 => {
            let op = match funct3 {
                0 => Op::Lb, 1 => Op::Lh, 2 => Op::Lw, 4 => Op::Lbu, 5 => Op::Lhu,
                _ => return Err(format!("Invalid load funct3={funct3} in 0x{instr:08x}")),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2: 0, imm: imm_i, use_imm: true })
        }
        0x23 => {
            let op = match funct3 {
                0 => Op::Sb, 1 => Op::Sh, 2 => Op::Sw,
                _ => return Err(format!("Invalid store funct3={funct3} in 0x{instr:08x}")),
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
                _ => return Err(format!("Invalid OP-IMM instr 0x{instr:08x}")),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2: 0, imm, use_imm: true })
        }
        0x33 => {
            let op = match (funct7, funct3) {
                (0x00, 0) => Op::Add,  (0x20, 0) => Op::Sub,
                (0x00, 1) => Op::Sll,  (0x00, 2) => Op::Slt,
                (0x00, 3) => Op::Sltu, (0x00, 4) => Op::Xor,
                (0x00, 5) => Op::Srl,  (0x20, 5) => Op::Sra,
                (0x00, 6) => Op::Or,   (0x00, 7) => Op::And,
                (0x01, 0) => Op::Mul,  (0x01, 1) => Op::Mulh,
                (0x01, 2) => Op::Mulhsu, (0x01, 3) => Op::Mulhu,
                (0x01, 4) => Op::Div,  (0x01, 5) => Op::Divu,
                (0x01, 6) => Op::Rem,  (0x01, 7) => Op::Remu,
                _ => return Err(format!("Invalid OP instr 0x{instr:08x}")),
            };
            Ok(DecodedInstr { op, rd, rs1, rs2, imm: 0, use_imm: false })
        }
        0x0f => Ok(DecodedInstr { op: Op::Fence, rd: 0, rs1: 0, rs2: 0, imm: 0, use_imm: false }),
        0x73 => {
            if instr == 0x0000_0073 {
                Ok(DecodedInstr { op: Op::Ecall, rd: 0, rs1: 0, rs2: 0, imm: 0, use_imm: false })
            } else {
                Err(format!("Unsupported SYSTEM instr 0x{instr:08x}"))
            }
        }
        _ => Err(format!("Unknown RV32IM opcode 0x{opcode:02x} in instr 0x{instr:08x}")),
    }
}

struct ElfImage {
    file_size: usize,
    pc_init: u32,
    init_words: BTreeMap<u32, u32>,
    code_words: BTreeMap<u32, u32>,
    rodata_words: usize,
    rwdata_words: usize,
}

fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn parse_and_validate_elf(path: &PathBuf) -> ElfImage {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    assert!(bytes.len() >= 52);
    assert_eq!(&bytes[0..4], &ELF_MAGIC);
    assert_eq!(bytes[4], ELFCLASS32);
    assert_eq!(bytes[5], ELFDATA2LSB);
    assert_eq!(rd_u16(&bytes, 16), ET_EXEC, "expected ET_EXEC (2)");
    assert_eq!(rd_u16(&bytes, 18), EM_RISCV, "expected EM_RISCV (243)");
    let pc_init = rd_u32(&bytes, 24);
    assert_eq!(pc_init, 0x0001_0000, "expected pc_init == 0x0001_0000");

    let e_phoff = rd_u32(&bytes, 28) as usize;
    let e_phentsize = rd_u16(&bytes, 42) as usize;
    let e_phnum = rd_u16(&bytes, 44) as usize;

    let mut mem_bytes: BTreeMap<u32, u8> = BTreeMap::new();
    let mut code_words: BTreeMap<u32, u32> = BTreeMap::new();
    let mut rodata_words = 0usize;
    let mut rwdata_words = 0usize;

    for i in 0..e_phnum {
        let ph = e_phoff + i * e_phentsize;
        let p_type = rd_u32(&bytes, ph);
        if p_type != PT_LOAD {
            continue;
        }
        let p_offset = rd_u32(&bytes, ph + 4) as usize;
        let p_vaddr = rd_u32(&bytes, ph + 8);
        let p_filesz = rd_u32(&bytes, ph + 16);
        let p_memsz = rd_u32(&bytes, ph + 20);
        let p_flags = rd_u32(&bytes, ph + 24);
        assert!(p_filesz <= p_memsz);

        // Must not be both W and X
        assert_eq!(p_flags & (PF_W | PF_X), p_flags & PF_W | p_flags & PF_X);
        assert!(!((p_flags & PF_W) != 0 && (p_flags & PF_X) != 0), "W^X violation");

        for j in 0..p_memsz {
            let addr = p_vaddr + j;
            let val = if j < p_filesz { bytes[p_offset + j as usize] } else { 0u8 };
            mem_bytes.insert(addr, val);
        }

        if (p_flags & PF_X) != 0 {
            assert_eq!(p_vaddr & 3, 0);
            assert_eq!(p_memsz & 3, 0);
            let mut off = 0u32;
            while off + 4 <= p_memsz {
                let addr = p_vaddr + off;
                let w = u32::from_le_bytes([
                    mem_bytes[&addr],
                    mem_bytes[&(addr + 1)],
                    mem_bytes[&(addr + 2)],
                    mem_bytes[&(addr + 3)],
                ]);
                // Every single word in PF_X must decode as a valid RV32IM instruction!
                decode_rv32im(w).unwrap_or_else(|e| {
                    panic!("{} illegal instr at 0x{:08x}: {e}", path.display(), addr)
                });
                code_words.insert(addr, w);
                off += 4;
            }
        } else if (p_flags & PF_W) != 0 {
            rwdata_words += ((p_memsz + 3) / 4) as usize;
        } else if (p_flags & PF_R) != 0 {
            rodata_words += ((p_memsz + 3) / 4) as usize;
        }
    }

    let mut init_words: BTreeMap<u32, u32> = BTreeMap::new();
    for (&addr, &b) in &mem_bytes {
        let waddr = addr & !3u32;
        let shift = (addr & 3u32) * 8;
        *init_words.entry(waddr).or_insert(0) |= (b as u32) << shift;
    }

    ElfImage {
        file_size: bytes.len(),
        pc_init,
        init_words,
        code_words,
        rodata_words,
        rwdata_words,
    }
}

struct ExecResult {
    cycles: usize,
    exit_code: u32,
    pub_outputs: BTreeMap<u32, u32>,
    max_ram_addr: u32,
    min_sp: u32,
    used_rv32m: bool,
}

fn emulate(elf: &ElfImage, pub_inputs: &[u32], priv_witness: &[u32], max_cycles: usize) -> ExecResult {
    let mut regs = [0u32; 32];
    let mut mem = elf.init_words.clone();
    let mut pc = elf.pc_init;
    let mut pub_outputs = BTreeMap::new();
    let mut halted = false;
    let mut exit_code = 0u32;
    let mut cycles = 0usize;
    let mut max_ram_addr = *mem.keys().next_back().unwrap_or(&0);
    let mut min_sp = u32::MAX;
    let mut used_rv32m = false;

    for cyc in 0..max_cycles {
        let instr = *elf.code_words.get(&pc).unwrap_or_else(|| {
            panic!("Cycle {cyc}: PC 0x{pc:08x} outside PF_X code ROM")
        });
        let dec = decode_rv32im(instr).unwrap();
        let rs1_val = regs[dec.rs1 as usize];
        let rs2_val = regs[dec.rs2 as usize];
        let op_b = if dec.use_imm { dec.imm } else { rs2_val };
        let mut next_pc = pc.wrapping_add(4);
        let mut rd_written = 0u8;
        let mut rd_val = 0u32;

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
                assert!(!((width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0)));
                max_ram_addr = max_ram_addr.max(word_addr);
                let word = *mem.get(&word_addr).unwrap_or(&0);
                let shifted = word >> (byte_off * 8);
                rd_val = match dec.op {
                    Op::Lb => ((shifted as u8) as i8) as i32 as u32,
                    Op::Lbu => shifted & 0xff,
                    Op::Lh => ((shifted as u16) as i16) as i32 as u32,
                    Op::Lhu => shifted & 0xffff,
                    Op::Lw => word,
                    _ => unreachable!(),
                };
                rd_written = dec.rd;
            }
            Op::Sb | Op::Sh | Op::Sw => {
                let byte_addr = rs1_val.wrapping_add(dec.imm);
                let word_addr = byte_addr & !3u32;
                let byte_off = (byte_addr & 3u32) as u8;
                let width: u8 = match dec.op { Op::Sb => 1, Op::Sh => 2, Op::Sw => 4, _ => unreachable!() };
                assert!(!((width == 2 && (byte_off & 1) != 0) || (width == 4 && byte_off != 0)));
                max_ram_addr = max_ram_addr.max(word_addr);
                let old_word = *mem.get(&word_addr).unwrap_or(&0);
                let shift = (byte_off * 8) as u32;
                let mask = match width { 1 => 0xffu32 << shift, 2 => 0xffffu32 << shift, 4 => 0xffff_ffffu32, _ => unreachable!() };
                mem.insert(word_addr, (old_word & !mask) | ((rs2_val << shift) & mask));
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
            Op::Mul => { used_rv32m = true; rd_written = dec.rd; rd_val = rs1_val.wrapping_mul(rs2_val); }
            Op::Mulh => { used_rv32m = true; rd_written = dec.rd; rd_val = (((rs1_val as i32 as i64).wrapping_mul(rs2_val as i32 as i64) as u64) >> 32) as u32; }
            Op::Mulhsu => { used_rv32m = true; rd_written = dec.rd; rd_val = (((rs1_val as i32 as i64).wrapping_mul(rs2_val as u64 as i64) as u64) >> 32) as u32; }
            Op::Mulhu => { used_rv32m = true; rd_written = dec.rd; rd_val = (((rs1_val as u64).wrapping_mul(rs2_val as u64)) >> 32) as u32; }
            Op::Div => {
                used_rv32m = true;
                rd_written = dec.rd;
                let (a, b) = (rs1_val as i32, rs2_val as i32);
                rd_val = if b == 0 { 0xffff_ffff } else if a == i32::MIN && b == -1 { i32::MIN as u32 } else { a.wrapping_div(b) as u32 };
            }
            Op::Divu => { used_rv32m = true; rd_written = dec.rd; rd_val = if rs2_val == 0 { 0xffff_ffff } else { rs1_val / rs2_val }; }
            Op::Rem => {
                used_rv32m = true;
                rd_written = dec.rd;
                let (a, b) = (rs1_val as i32, rs2_val as i32);
                rd_val = if b == 0 { rs1_val } else if a == i32::MIN && b == -1 { 0 } else { a.wrapping_rem(b) as u32 };
            }
            Op::Remu => { used_rv32m = true; rd_written = dec.rd; rd_val = if rs2_val == 0 { rs1_val } else { rs1_val % rs2_val }; }
            Op::Fence => {}
            Op::Ecall => {
                let sid = regs[17];
                let a0 = regs[10];
                let a1 = regs[11];
                match sid {
                    SYSCALL_HALT => { exit_code = a0; halted = true; next_pc = pc; }
                    SYSCALL_READ_PUB => {
                        rd_written = 10;
                        rd_val = *pub_inputs.get(a0 as usize).unwrap_or(&0);
                    }
                    SYSCALL_READ_WIT => {
                        rd_written = 10;
                        rd_val = *priv_witness.get(a0 as usize).unwrap_or(&0);
                    }
                    SYSCALL_WRITE_OUT => { pub_outputs.insert(a0, a1); }
                    other => panic!("Cycle {cyc}: unknown ECALL a7={other}"),
                }
            }
        }

        if rd_written != 0 {
            regs[rd_written as usize] = rd_val;
        }
        regs[0] = 0;
        if regs[2] != 0 {
            min_sp = min_sp.min(regs[2]);
        }

        cycles = cyc + 1;
        pc = next_pc;
        if halted {
            break;
        }
    }

    assert!(halted, "Guest did not HALT within {max_cycles} cycles (pc=0x{pc:08x})");
    assert!(max_ram_addr < 0x0005_0000, "RAM addr 0x{max_ram_addr:08x} >= 0x0005_0000");

    ExecResult { cycles, exit_code, pub_outputs, max_ram_addr, min_sp, used_rv32m }
}

fn pack_sha256_witness(msg: &[u8]) -> Vec<u32> {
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

fn build_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("build")
}

#[test]
fn verify_all_three_rust_elfs() {
    // 1. rust_sha256.elf
    let sha_elf = parse_and_validate_elf(&build_dir().join("rust_sha256.elf"));
    let expected_abc: [u32; 8] = [
        0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
        0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad,
    ];
    let r_abc = emulate(&sha_elf, &expected_abc, &pack_sha256_witness(b"abc"), 20_000);
    assert_eq!(r_abc.exit_code, 0);
    for i in 0..8 {
        assert_eq!(r_abc.pub_outputs[&(i as u32)], expected_abc[i]);
    }
    assert!(r_abc.cycles <= 7_167, "rust_sha256('abc') cycles {} > 7,167", r_abc.cycles);

    let msg2 = b"verifier.cash-rv32im-sha256-test";
    let expected_vc: [u32; 8] = [
        0x55d7a3b9, 0xd7ddad9f, 0xd2897978, 0x92f46c50,
        0x1e13e3ac, 0x7f4ff7b9, 0xe7c5f04a, 0x72899cd3,
    ];
    assert_eq!(sha256_bytes(msg2), expected_vc);
    let r_vc = emulate(&sha_elf, &expected_vc, &pack_sha256_witness(msg2), 20_000);
    assert_eq!(r_vc.exit_code, 0);
    for i in 0..8 {
        assert_eq!(r_vc.pub_outputs[&(i as u32)], expected_vc[i]);
    }
    assert!(r_vc.cycles <= 7_167, "rust_sha256(vc) cycles {} > 7,167", r_vc.cycles);

    let mut bad_expected = expected_abc;
    bad_expected[3] ^= 0x8000_0000;
    let r_bad = emulate(&sha_elf, &bad_expected, &pack_sha256_witness(b"abc"), 20_000);
    assert_eq!(r_bad.exit_code, 1);

    println!(
        "[rust_sha256.elf] size={} B | ROM={} instrs | rodata={} w | rw={} w | init={} w | cycles('abc')={} | cycles('vc')={} | max_ram=0x{:05x} | min_sp=0x{:05x}",
        sha_elf.file_size, sha_elf.code_words.len(), sha_elf.rodata_words, sha_elf.rwdata_words,
        sha_elf.init_words.len(), r_abc.cycles, r_vc.cycles, r_vc.max_ram_addr, r_vc.min_sp
    );

    // Common rollup batch fixture (4 accounts, 4 transfers)
    let mut init = [Account::default(); MAX_ACCOUNTS];
    init[0] = Account { bal: 100_000, nonce: 0 };
    init[1] = Account { bal: 50_000, nonce: 0 };
    init[2] = Account { bal: 25_000, nonce: 0 };
    init[3] = Account { bal: 10_000, nonce: 0 };

    let mut final_accts = init;
    final_accts[0] = Account { bal: 77_655, nonce: 2 };
    final_accts[1] = Account { bal: 39_950, nonce: 1 };
    final_accts[2] = Account { bal: 39_950, nonce: 1 };
    final_accts[3] = Account { bal: 27_258, nonce: 0 };
    let final_pool = 187u32;

    let rollup_wit: Vec<u32> = vec![
        4, 0,
        100_000, 0,
        50_000, 0,
        25_000, 0,
        10_000, 0,
        4,
        0, 1, 10_000, 0, 50,
        1, 2, 20_000, 0, 25,
        2, 3, 5_000, 0, 100,
        0, 3, 12_345, 1, 30,
    ];

    // 2. rust_rollup_compact.elf
    let rc_elf = parse_and_validate_elf(&build_dir().join("rust_rollup_compact.elf"));
    let old_c = compute_root_compact(&init, 4, 0);
    let new_c = compute_root_compact(&final_accts, 4, final_pool);
    let r_rc = emulate(&rc_elf, &old_c, &rollup_wit, 20_000);
    assert_eq!(r_rc.exit_code, 0);
    assert!(r_rc.used_rv32m, "expected RV32M instructions in rollup_compact");
    for i in 0..8 {
        assert_eq!(r_rc.pub_outputs[&(i as u32)], new_c[i]);
    }
    assert!(r_rc.cycles <= 7_167, "rust_rollup_compact cycles {} > 7,167", r_rc.cycles);

    // Reject tampered old_root
    let mut bad_old_c = old_c;
    bad_old_c[0] ^= 1;
    assert_eq!(emulate(&rc_elf, &bad_old_c, &rollup_wit, 20_000).exit_code, 3);

    println!(
        "[rust_rollup_compact.elf] size={} B | ROM={} instrs | rodata={} w | rw={} w | init={} w | cycles(4-tx)={} | max_ram=0x{:05x} | min_sp=0x{:05x}",
        rc_elf.file_size, rc_elf.code_words.len(), rc_elf.rodata_words, rc_elf.rwdata_words,
        rc_elf.init_words.len(), r_rc.cycles, r_rc.max_ram_addr, r_rc.min_sp
    );

    // 3. rust_rollup_sha256.elf (4-acct 4-tx full update, 4-acct 2-tx incremental, 2-acct 2-tx)
    let rs_elf = parse_and_validate_elf(&build_dir().join("rust_rollup_sha256.elf"));
    let old_s = compute_root_sha256(&init, 4, 0);
    let new_s = compute_root_sha256(&final_accts, 4, final_pool);
    let r_rs = emulate(&rs_elf, &old_s, &rollup_wit, 500_000);
    assert_eq!(r_rs.exit_code, 0);
    assert!(r_rs.used_rv32m, "expected RV32M instructions in rollup_sha256");
    for i in 0..8 {
        assert_eq!(r_rs.pub_outputs[&(i as u32)], new_s[i]);
    }

    // 4-account, 2-transfer incremental Merkle update (accounts 0 & 1 modified)
    let wit_4a_2tx: Vec<u32> = vec![
        4, 0,
        100_000, 0,
        50_000, 0,
        25_000, 0,
        10_000, 0,
        2,
        0, 1, 10_000, 0, 50,
        1, 0, 5_000, 0, 100,
    ];
    let mut final_4a_2tx = init;
    final_4a_2tx[0] = Account { bal: 94_950, nonce: 1 };
    final_4a_2tx[1] = Account { bal: 54_950, nonce: 1 };
    let new_4a_2tx = compute_root_sha256(&final_4a_2tx, 4, 100);
    let r_rs_2tx = emulate(&rs_elf, &old_s, &wit_4a_2tx, 500_000);
    assert_eq!(r_rs_2tx.exit_code, 0);
    for i in 0..8 {
        assert_eq!(r_rs_2tx.pub_outputs[&(i as u32)], new_4a_2tx[i]);
    }

    // 2-account, 2-transfer binary Merkle tree batch
    let wit_2a_2tx: Vec<u32> = vec![
        2, 0,
        100_000, 0,
        50_000, 0,
        2,
        0, 1, 10_000, 0, 50,
        1, 0, 5_000, 0, 100,
    ];
    let old_2a = compute_root_sha256(&init, 2, 0);
    let new_2a = compute_root_sha256(&final_4a_2tx, 2, 100);
    let r_rs_2a = emulate(&rs_elf, &old_2a, &wit_2a_2tx, 500_000);
    assert_eq!(r_rs_2a.exit_code, 0);
    for i in 0..8 {
        assert_eq!(r_rs_2a.pub_outputs[&(i as u32)], new_2a[i]);
    }

    // Reject tampered old_root
    let mut bad_old_s = old_s;
    bad_old_s[7] ^= 1;
    assert_eq!(emulate(&rs_elf, &bad_old_s, &rollup_wit, 500_000).exit_code, 3);

    println!(
        "[rust_rollup_sha256.elf] size={} B | ROM={} instrs | rodata={} w | rw={} w | init={} w | cycles(2a/2tx)={} | cycles(4a/2tx)={} | cycles(4a/4tx)={} | max_ram=0x{:05x} | min_sp=0x{:05x}",
        rs_elf.file_size, rs_elf.code_words.len(), rs_elf.rodata_words, rs_elf.rwdata_words,
        rs_elf.init_words.len(), r_rs_2a.cycles, r_rs_2tx.cycles, r_rs.cycles, r_rs.max_ram_addr, r_rs.min_sp
    );
}
