#![allow(dead_code)]
//! Zero-dependency ELF32 (`EM_RISCV`, `PT_LOAD`) loader and canonical `PROG_HASH` commitment.

use std::collections::BTreeMap;

use crate::sha256::sha256;

pub const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
pub const ELFCLASS32: u8 = 1;
pub const ELFDATA2LSB: u8 = 1;
pub const ET_EXEC: u16 = 2;
pub const EM_RISCV: u16 = 243;
pub const PT_LOAD: u32 = 1;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

#[derive(Clone, Debug)]
pub struct ElfSegment {
    pub vaddr: u32,
    pub filesz: u32,
    pub memsz: u32,
    pub flags: u32,
    pub data: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct ElfImage {
    pub pc_init: u32,
    pub segments: Vec<ElfSegment>,
    /// All initial 4-byte aligned words (word byte-address `addr & !3` -> little-endian u32)
    /// across all `PT_LOAD` segments (including zero-padded `.bss`).
    pub init_words: BTreeMap<u32, u32>,
    /// Executable instruction words (`PF_X` segments, word-aligned address -> 32-bit instruction).
    pub code_words: BTreeMap<u32, u32>,
    /// Canonical `SHA256("rv32im-elf32-v1" || pc_init || n_words || sorted (addr, word))`.
    pub prog_hash: [u8; 32],
}

#[inline]
fn rd_u16(b: &[u8], off: usize) -> Result<u16, String> {
    if off + 2 > b.len() {
        return Err(format!("ELF truncated at offset {}", off));
    }
    Ok(u16::from_le_bytes([b[off], b[off + 1]]))
}

#[inline]
fn rd_u32(b: &[u8], off: usize) -> Result<u32, String> {
    if off + 4 > b.len() {
        return Err(format!("ELF truncated at offset {}", off));
    }
    Ok(u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]]))
}

impl ElfImage {
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 52 {
            return Err("ELF file smaller than 52-byte ELF32 header".into());
        }
        if bytes[0..4] != ELF_MAGIC {
            return Err("Invalid ELF magic".into());
        }
        if bytes[4] != ELFCLASS32 {
            return Err(format!("Expected ELFCLASS32 (1), got {}", bytes[4]));
        }
        if bytes[5] != ELFDATA2LSB {
            return Err(format!("Expected ELFDATA2LSB (1), got {}", bytes[5]));
        }
        let e_type = rd_u16(bytes, 16)?;
        if e_type != ET_EXEC {
            return Err(format!("Expected ET_EXEC (2), got {}", e_type));
        }
        let e_machine = rd_u16(bytes, 18)?;
        if e_machine != EM_RISCV {
            return Err(format!("Expected EM_RISCV (243), got {}", e_machine));
        }
        let pc_init = rd_u32(bytes, 24)?;
        if pc_init & 3 != 0 {
            return Err(format!("Unaligned ELF entry point 0x{:08x}", pc_init));
        }
        let e_phoff = rd_u32(bytes, 28)? as usize;
        let e_phentsize = rd_u16(bytes, 42)? as usize;
        let e_phnum = rd_u16(bytes, 44)? as usize;
        if e_phentsize < 32 {
            return Err(format!("Invalid e_phentsize {}", e_phentsize));
        }

        let mut segments = Vec::new();
        let mut mem_bytes: BTreeMap<u32, u8> = BTreeMap::new();
        let mut code_words: BTreeMap<u32, u32> = BTreeMap::new();

        for i in 0..e_phnum {
            let ph = e_phoff + i * e_phentsize;
            let p_type = rd_u32(bytes, ph)?;
            if p_type != PT_LOAD {
                continue;
            }
            let p_offset = rd_u32(bytes, ph + 4)? as usize;
            let p_vaddr = rd_u32(bytes, ph + 8)?;
            let p_filesz = rd_u32(bytes, ph + 16)?;
            let p_memsz = rd_u32(bytes, ph + 20)?;
            let p_flags = rd_u32(bytes, ph + 24)?;

            if p_filesz > p_memsz {
                return Err(format!("PT_LOAD filesz {} > memsz {}", p_filesz, p_memsz));
            }
            if p_offset + (p_filesz as usize) > bytes.len() {
                return Err("PT_LOAD segment exceeds ELF file size".into());
            }

            let data = bytes[p_offset..p_offset + (p_filesz as usize)].to_vec();
            for j in 0..p_memsz {
                let addr = p_vaddr
                    .checked_add(j)
                    .ok_or_else(|| "PT_LOAD address overflow".to_string())?;
                let val = if j < p_filesz { data[j as usize] } else { 0u8 };
                if mem_bytes.insert(addr, val).is_some() {
                    return Err(format!("Overlapping PT_LOAD segments at 0x{:08x}", addr));
                }
            }

            if (p_flags & PF_X) != 0 {
                if (p_vaddr & 3) != 0 {
                    return Err(format!("Unaligned executable segment vaddr 0x{:08x}", p_vaddr));
                }
                let mut off = 0u32;
                while off + 4 <= p_memsz {
                    let addr = p_vaddr + off;
                    let b0 = *mem_bytes.get(&addr).unwrap_or(&0);
                    let b1 = *mem_bytes.get(&(addr + 1)).unwrap_or(&0);
                    let b2 = *mem_bytes.get(&(addr + 2)).unwrap_or(&0);
                    let b3 = *mem_bytes.get(&(addr + 3)).unwrap_or(&0);
                    code_words.insert(addr, u32::from_le_bytes([b0, b1, b2, b3]));
                    off += 4;
                }
            }

            segments.push(ElfSegment {
                vaddr: p_vaddr,
                filesz: p_filesz,
                memsz: p_memsz,
                flags: p_flags,
                data,
            });
        }

        if segments.is_empty() {
            return Err("ELF contains no PT_LOAD segments".into());
        }

        // Pack all loaded bytes into canonical 4-byte aligned words
        let mut init_words: BTreeMap<u32, u32> = BTreeMap::new();
        for (&addr, &b) in &mem_bytes {
            let waddr = addr & !3u32;
            let shift = (addr & 3u32) * 8;
            let entry = init_words.entry(waddr).or_insert(0);
            *entry |= (b as u32) << shift;
        }

        // Canonical PROG_HASH over domain tag + pc_init + sorted initial words
        let mut preimage = Vec::with_capacity(16 + 8 + init_words.len() * 8);
        preimage.extend_from_slice(b"rv32im-elf32-v1\0");
        preimage.extend_from_slice(&pc_init.to_le_bytes());
        preimage.extend_from_slice(&(init_words.len() as u32).to_le_bytes());
        for (&waddr, &word) in &init_words {
            preimage.extend_from_slice(&waddr.to_le_bytes());
            preimage.extend_from_slice(&word.to_le_bytes());
        }
        let prog_hash = sha256(&preimage);

        Ok(Self {
            pc_init,
            segments,
            init_words,
            code_words,
            prog_hash,
        })
    }

    pub fn from_file(path: &std::path::Path) -> Result<Self, String> {
        let bytes = std::fs::read(path)
            .map_err(|e| format!("Failed to read ELF {}: {}", path.display(), e))?;
        Self::parse(&bytes)
    }

    /// Maximum 4-byte aligned word address present in `init_words` (`0` if empty).
    #[inline]
    pub fn elf_max_addr(&self) -> u32 {
        self.init_words.keys().next_back().copied().unwrap_or(0)
    }
}
