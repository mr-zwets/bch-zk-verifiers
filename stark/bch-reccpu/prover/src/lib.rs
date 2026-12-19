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
pub mod merkle;
pub mod outer_gkr4;
pub mod outer_whir;
pub mod outer_whir_plonk;
pub mod reccpu_air;
pub mod reccpu_asm;
pub mod reccpu_isa;
pub mod rv32im_air;
pub mod sha256;
