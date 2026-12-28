//! `bch-reccpu-prover` — Hardened Inner `RV32IM` (`L0a M16` + `L0b M20`) Prover with
//! `R_P = 26` AVX-512F `DM-GL16` and Full Critic 1 B1–B3 Zero-Knowledge (Dual-Half `TAG_BLIND` + Libra GKR4).

pub mod dm_gl16;
pub mod elf;
pub mod emu;
pub mod fft;
pub mod field;
pub mod gkr4_logup;
pub mod inner_rv32im;
pub mod l1_plonk;
pub mod l1_plonk_l0a;
pub mod l1_plonk_l0b;
// Preserved for Stage 3B Phase 2 multi-chunk binary-tree IVC (`WCPU-128` + `l1_plonk_wcpu128`):
pub mod l1_plonk_wcpu128;
pub mod merkle;
pub mod outer_gkr4;
pub mod outer_whir;
pub mod outer_whir_plonk;
pub mod reccpu_air;
pub mod reccpu_asm;
pub mod reccpu_isa;
pub mod rv32im_air;
pub mod sha256;
// Preserved for Stage 3B Phase 2 multi-chunk binary-tree IVC:
pub mod wcpu128_air;
pub mod wcpu128_isa;
pub mod wcpu128_prover;
// Unified Pure-`L1_PLONK` Multi-Chunk Binary-Tree IVC (`L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K`):
pub mod ivc_demos;
pub mod ivc_plonk;
pub mod ivc_plonk_ver;
pub mod ivc_stmt;
pub mod ivc_tree;
pub mod outer_whir_plonk_64k;
