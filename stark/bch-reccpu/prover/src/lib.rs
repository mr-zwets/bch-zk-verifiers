//! `bch-reccpu-prover` — Post-Quantum Recursive `RV32IM` (`L0a` / `L0b` / `L0B_CHUNK_P2`) ->
//! `L1_PLONK` (`32K` 1-tx & `IVC_PLONK_128K -> L1_PLONK_64K` multi-chunk binary-tree IVC) Prover.

// Core primitives & RV32IM inner prover (Stage 3a, 3B, 3B-P2, Stage 5 Full-ZK, IVC chunks):
pub mod dm_gl16;
pub mod elf;
pub mod emu;
pub mod fft;
pub mod field;
pub mod gkr4_logup;
pub mod inner_rv32im;
pub mod merkle;
pub mod rv32im_air;
pub mod sha256;

// On-chain L1_PLONK_32K recursive verifier + outer SHA256-WHIR + 4-ary GKR-LogUp (94,266 B 1-tx):
pub mod l1_plonk;
pub mod l1_plonk_l0a;
pub mod l1_plonk_l0b;
pub mod outer_gkr4;
pub mod outer_whir_plonk;

// Unified pure-L1_PLONK multi-chunk binary-tree IVC (L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K):
pub mod ivc_demos;
pub mod ivc_plonk;
pub mod ivc_plonk_ver;
pub mod ivc_stmt;
pub mod ivc_tree;

#[cfg(test)]
mod lacuna_fuzz;
