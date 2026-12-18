//! `recursive-rv32im-prover` — Stage 3 (`REC3-RV32IM-v1`) Zero-Dependency Rust Inner `RV32IM` ELF32 Prover.
//!
//! # Canonical Wire Layouts
//!
//! ## 1. `PubStmtBytes` (`180 B` exact, fixed-format public input on `IN 0`, 0 ELF bytes on L1)
//!
//! | Offset (B) | Field | Encoding | Bytes | Validation |
//! |---:|---|---|---:|---|
//! | `0` | `prog_hash_gl16` | `5 × u64le` | `40` | each `< P` |
//! | `40` | `pc_init` | `u32le` | `4` | ELF entry PC |
//! | `44` | `exit_code` | `u32le` | `4` | HALT exit code |
//! | `48` | `n_pub_in` | `u8` | `1` | `<= 8` |
//! | `49` | `n_pub_out` | `u8` | `1` | `<= 8` |
//! | `50` | `reserved` | `[u8; 2]` | `2` | MUST be `[0, 0]` |
//! | `52` | `pub_in[8]` | `8 × u32le` | `32` | entries `>= n_pub_in` MUST be `0` |
//! | `84` | `pub_out[8]` | `8 × (idx: u32le, val: u32le)` | `64` | entries `>= n_pub_out` MUST be `(0, 0)` |
//! | `148` | `ctx[4]` | `4 × u64le` | `32` | each `< 2^56` |
//! | **Total** | | | **`180 B`** | fixed `37`-F transcript encoding |
//!
//! ## 2. `InnerChalRv32` (`5,069 B` exact = `619 F × 8 B + 39 × 3 B`, matching `SPEC.md` §2)
//!
//! | Offset (B) | Field | Count | Bytes |
//! |---:|---|---:|---:|
//! | `0` | `rt0_in` (`5 F`) + `rt1_in` (`5 F`) | `10 F` | `80` |
//! | `80` | `a_final_in` (`32 EF`) | `96 F` | `768` |
//! | `848` | `alphas_0[6 EF]`, `alphas_1[5 EF]`, `alphas_fin[5 EF]` | `48 F` | `384` |
//! | `1232` | `ood_z1, ood_y1, gamma_0, sum_s0` (`4 EF`) | `12 F` | `96` |
//! | `1328` | `gkr_r[49 EF]` (`r_0[1] \|\| r_1[3] \|\| r_2[5] \|\| r_3[7] \|\| r_4[9] \|\| r_5[11] \|\| r_6[13]`) | `147 F` | `1,176` |
//! | `2504` | `gamma_lu, beta_lu, alpha_air, lambda_lu, kappa, rho_zc, beta_sh, rho_sh, gamma_col, eta` (`10 EF`) | `30 F` | `240` |
//! | `2744` | `r_zc[9 EF]` + `r_sh[9 EF]` | `54 F` | `432` |
//! | `3176` | `col_eval[64 EF]` | `192 F` | `1,536` |
//! | `4712` | `next_eval[4 EF]` | `12 F` | `96` |
//! | `4808` | `pub_elf[6 EF]` (`rom_act, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init`) | `18 F` | `144` |
//! | `4952` | `q0_idx[23]` + `q1_idx[16]` (packed `u24le`, each `< 2^20`) | `39 × 3 B` | `117` |
//! | **Total** | | **`619 F + 117 B`** | **`5,069 B`** |

pub mod dm_gl16;
pub mod elf;
pub mod emu;
pub mod fft;
pub mod field;
pub mod gkr4_logup;
pub mod inner_rv32im;
pub mod merkle;
pub mod outer_air;
pub mod outer_whir;
pub mod rv32im_air;
pub mod sha256;
