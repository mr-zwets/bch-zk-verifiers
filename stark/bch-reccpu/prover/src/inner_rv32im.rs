#![allow(dead_code)]
//! `BCH-RecCPU` Inner Full-ZK `RV32IM` Prover & Verifier (`L0a M16` + `L0b M20`):
//! - Hardened `3-ary DM-GL16` Poseidon2 (`R_P = 26`, `R_F = 8`, 8-lane AVX-512F PoW + tree hashing).
//! - Full Critic 1 B1–B3 Zero-Knowledge:
//!     * Dual-half `TAG_BLIND` (`leaf_idx = (g << log_rows) | row`, Group 3 `+1/d` vs Group 15 `-1/d`
//!       + independent `is_blind_scale` denominator blinding) → `(pl0, ql0, pr0, qr0)` uniform over `EF`.
//!     * Libra-masked `4-ary 1-Phase GKR-LogUp` sumchecks (`layers = 6` for `M16`, `layers = 8` for `M20`).
//!     * Unified B1 `X_0 = 1` `512`-slot Libra mask table covering ZC + SH + all GKR4 layers in `rt0_in`.
//!     * 2-F (`128`-bit) per-leaf Merkle salts.
//! - Parametric multi-round WHIR supporting BOTH verified `whir_bits.py` (`multifold_conservative = True`) geometries:
//!     * **`L0a` (`M16`, `512 × 64`, `<= 448` cycles):** `LB=10, K=[5,5], ds=[1], Q=[23,17], fp=[21,25], qp=[22,17], mf=6` → **`131.88 b`**
//!     * **`L0b` (`M20`, `8,192 × 64`, `<= 7,168` cycles):** `LB=8, K=[5,4,4], ds=[1,1], Q=[28,19,15], fp=[27,26,28], qp=[24,23,23], mf=7` → **`132.15 b`**
//! - Clean self-describing serialization (`InnerRv32Proof::to_bytes()` / `from_bytes()`) and complete
//!   `InnerVerificationTrace` export for Wave 1D's `BCH-RecCPU` verifier ROM!

use crate::dm_gl16::{
    compress3_traced, compute_prog_hash_gl16_traced, hash_leaf, hash_leaf_8x, hash_leaf_r9,
    hash_leaf_r9_8x, hash_leaf_r9_traced, hash_leaf_traced, pow3, Digest5, Gl16Transcript,
    Merkle3Tree, PermRecord,
};
use crate::emu::{CTX_U32_WORDS, SYSCALL_READ_CTX_BASE};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_logup::{
    build_eq_table, eval_eq, gkr4_layer_n_vars, gkr4_libra_layer_efs,
    gkr4_libra_layer_efs_full, gkr4_proof_bytes_full, prove_gkr4_logup_full,
    verify_gkr4_logup_full, Gkr4ClaimOut, Gkr4Defect, Gkr4Proof, GKR4_DEG, GKR4_DEG_MASKED_R0,
};
use crate::rv32im_air::{
    apply_b2_blinding, build_elf_tree_3ary, build_gkr_leaves, build_shift_t_table,
    compute_prog_hash_gl16_rt_elf_traced, eval_pub_elf_at_point,
    eval_row_coords_ext, eval_rv32im_air_ext, eval_rv32im_leaf_combined_ext,
    eval_shift_t, open_elf_tree_leaf, pub_row_eval_boot_io_ext,
    pub_row_eval_from_elf_and_io, pub_row_eval_from_elf_evals_and_io, shift_row, InnerProfile,
    PubRowEval, PublicRowTables, PublicStatement, DEG_ZC, DEG_ZC_BOOT, DOMAIN_ELF_META,
    ELF_COL_MAP, LOG_COLS, LOG_ELF_COLS, LOG_GROUPS, N_COLS, N_ELF_COLS, N_NEXT, N_NEXT_BOOT,
    NEXT_COLS, NEXT_COLS_BOOT,
};
use crate::sha256::sha256;

pub const SALT_ELEMS: usize = 2; // 2 base F (16 B = 128 bits)
pub const LIBRA_LOG_SLOTS: usize = 9; // 512 unified EF Libra mask slots on B1 X_0 = 1 half
pub const LIBRA_MAX_SLOTS: usize = 1 << LIBRA_LOG_SLOTS;

// ===================================================================== Canonical `PubStmtBytes` (`180 B`)

pub const MAX_PUB_IN: usize = 8;
pub const MAX_PUB_OUT: usize = 8;
pub const PUB_STMT_BYTES: usize = 180;
pub const PUB_STMT_TRANSCRIPT_ELEMS: usize = 37;

pub const PUB_OFF_PROG_HASH: usize = 0;   // 40 B (5 F u64le < P)
pub const PUB_OFF_PC_INIT: usize = 40;    // 4 B (u32le)
pub const PUB_OFF_EXIT_CODE: usize = 44;  // 4 B (u32le)
pub const PUB_OFF_N_PUB_IN: usize = 48;   // 1 B (u8 <= 8)
pub const PUB_OFF_N_PUB_OUT: usize = 49;  // 1 B (u8 <= 8)
pub const PUB_OFF_RESERVED: usize = 50;   // 2 B ([0, 0])
pub const PUB_OFF_PUB_IN: usize = 52;     // 32 B (8 × u32le)
pub const PUB_OFF_PUB_OUT: usize = 84;    // 64 B (8 × (idx: u32le, val: u32le))
pub const PUB_OFF_CTX: usize = 148;       // 32 B (4 × u64le, each < 2^56)

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PubStmtBytes {
    pub prog_hash_gl16: Digest5,
    pub pc_init: u32,
    pub exit_code: u32,
    pub n_pub_in: u8,
    pub n_pub_out: u8,
    pub pub_in: [u32; MAX_PUB_IN],
    pub pub_out: [(u32, u32); MAX_PUB_OUT],
    pub ctx: [F; 4],
}

impl PubStmtBytes {
    pub fn from_statement(stmt: &PublicStatement) -> Self {
        assert!(stmt.pub_inputs.len() <= MAX_PUB_IN);
        assert!(stmt.pub_outputs.len() <= MAX_PUB_OUT);
        let mut pub_in = [0u32; MAX_PUB_IN];
        for (i, &v) in stmt.pub_inputs.iter().enumerate() {
            pub_in[i] = v;
        }
        let mut pub_out = [(0u32, 0u32); MAX_PUB_OUT];
        for (k, &pair) in stmt.pub_outputs.iter().enumerate() {
            pub_out[k] = pair;
        }
        Self {
            prog_hash_gl16: stmt.prog_hash_gl16,
            pc_init: stmt.pc_init,
            exit_code: stmt.exit_code,
            n_pub_in: stmt.pub_inputs.len() as u8,
            n_pub_out: stmt.pub_outputs.len() as u8,
            pub_in,
            pub_out,
            ctx: stmt.ctx,
        }
    }

    pub fn active_pub_in(&self) -> &[u32] {
        &self.pub_in[0..self.n_pub_in as usize]
    }

    pub fn active_pub_out(&self) -> &[(u32, u32)] {
        &self.pub_out[0..self.n_pub_out as usize]
    }

    pub fn to_bytes(&self) -> [u8; PUB_STMT_BYTES] {
        assert!((self.n_pub_in as usize) <= MAX_PUB_IN);
        assert!((self.n_pub_out as usize) <= MAX_PUB_OUT);
        for i in (self.n_pub_in as usize)..MAX_PUB_IN {
            assert_eq!(self.pub_in[i], 0);
        }
        for k in (self.n_pub_out as usize)..MAX_PUB_OUT {
            assert_eq!(self.pub_out[k], (0, 0));
        }
        for &c in &self.ctx {
            assert!(c.0 < (1u64 << 56));
        }

        let mut out = [0u8; PUB_STMT_BYTES];
        for i in 0..5 {
            out[PUB_OFF_PROG_HASH + 8 * i..PUB_OFF_PROG_HASH + 8 * i + 8]
                .copy_from_slice(&self.prog_hash_gl16[i].to_le_bytes());
        }
        out[PUB_OFF_PC_INIT..PUB_OFF_PC_INIT + 4].copy_from_slice(&self.pc_init.to_le_bytes());
        out[PUB_OFF_EXIT_CODE..PUB_OFF_EXIT_CODE + 4].copy_from_slice(&self.exit_code.to_le_bytes());
        out[PUB_OFF_N_PUB_IN] = self.n_pub_in;
        out[PUB_OFF_N_PUB_OUT] = self.n_pub_out;
        for i in 0..MAX_PUB_IN {
            let off = PUB_OFF_PUB_IN + 4 * i;
            out[off..off + 4].copy_from_slice(&self.pub_in[i].to_le_bytes());
        }
        for k in 0..MAX_PUB_OUT {
            let off = PUB_OFF_PUB_OUT + 8 * k;
            out[off..off + 4].copy_from_slice(&self.pub_out[k].0.to_le_bytes());
            out[off + 4..off + 8].copy_from_slice(&self.pub_out[k].1.to_le_bytes());
        }
        for i in 0..4 {
            let off = PUB_OFF_CTX + 8 * i;
            out[off..off + 8].copy_from_slice(&self.ctx[i].to_le_bytes());
        }
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, String> {
        if raw.len() != PUB_STMT_BYTES {
            return Err(format!("PubStmtBytes len {} != {}", raw.len(), PUB_STMT_BYTES));
        }
        let mut prog_hash_gl16 = [F::ZERO; 5];
        for i in 0..5 {
            let off = PUB_OFF_PROG_HASH + 8 * i;
            prog_hash_gl16[i] = F::from_le_bytes_checked(&raw[off..off + 8])
                .ok_or_else(|| format!("non-canonical prog_hash_gl16[{}] >= P", i))?;
        }
        let pc_init = u32::from_le_bytes(raw[PUB_OFF_PC_INIT..PUB_OFF_PC_INIT + 4].try_into().unwrap());
        let exit_code = u32::from_le_bytes(raw[PUB_OFF_EXIT_CODE..PUB_OFF_EXIT_CODE + 4].try_into().unwrap());
        let n_pub_in = raw[PUB_OFF_N_PUB_IN];
        let n_pub_out = raw[PUB_OFF_N_PUB_OUT];
        if (n_pub_in as usize) > MAX_PUB_IN || (n_pub_out as usize) > MAX_PUB_OUT {
            return Err("PubStmtBytes n_pub_in/out out of range".into());
        }
        if raw[PUB_OFF_RESERVED] != 0 || raw[PUB_OFF_RESERVED + 1] != 0 {
            return Err("PubStmtBytes reserved bytes non-zero".into());
        }
        let mut pub_in = [0u32; MAX_PUB_IN];
        for i in 0..MAX_PUB_IN {
            let off = PUB_OFF_PUB_IN + 4 * i;
            pub_in[i] = u32::from_le_bytes(raw[off..off + 4].try_into().unwrap());
            if i >= n_pub_in as usize && pub_in[i] != 0 {
                return Err(format!("PubStmtBytes non-zero unused pub_in[{}]", i));
            }
        }
        let mut pub_out = [(0u32, 0u32); MAX_PUB_OUT];
        for k in 0..MAX_PUB_OUT {
            let off = PUB_OFF_PUB_OUT + 8 * k;
            let idx = u32::from_le_bytes(raw[off..off + 4].try_into().unwrap());
            let val = u32::from_le_bytes(raw[off + 4..off + 8].try_into().unwrap());
            pub_out[k] = (idx, val);
            if k >= n_pub_out as usize && (idx != 0 || val != 0) {
                return Err(format!("PubStmtBytes non-zero unused pub_out[{}]", k));
            }
        }
        let mut ctx = [F::ZERO; 4];
        for i in 0..4 {
            let off = PUB_OFF_CTX + 8 * i;
            let v = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
            if v >= (1u64 << 56) {
                return Err(format!("PubStmtBytes ctx[{}] >= 2^56", i));
            }
            ctx[i] = F(v);
        }
        Ok(Self { prog_hash_gl16, pc_init, exit_code, n_pub_in, n_pub_out, pub_in, pub_out, ctx })
    }

    pub fn to_transcript_elems(&self) -> [F; PUB_STMT_TRANSCRIPT_ELEMS] {
        let mut out = [F::ZERO; PUB_STMT_TRANSCRIPT_ELEMS];
        let mut p = 0usize;
        for &v in &self.prog_hash_gl16 {
            out[p] = v;
            p += 1;
        }
        out[p] = F(self.pc_init as u64);
        p += 1;
        out[p] = F(self.exit_code as u64);
        p += 1;
        out[p] = F(self.n_pub_in as u64);
        p += 1;
        out[p] = F(self.n_pub_out as u64);
        p += 1;
        for &v in &self.pub_in {
            out[p] = F(v as u64);
            p += 1;
        }
        for &(idx, val) in &self.pub_out {
            out[p] = F(idx as u64);
            out[p + 1] = F(val as u64);
            p += 2;
        }
        for &v in &self.ctx {
            out[p] = v;
            p += 1;
        }
        debug_assert_eq!(p, PUB_STMT_TRANSCRIPT_ELEMS);
        out
    }
}

// ===================================================================== Config, Spec & Defect Types

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerWhirConfig {
    pub profile: InnerProfile,
    pub fold_pow: Vec<u32>,
    pub query_pow: Vec<u32>,
    pub cap_d3: usize,
    pub use_rt_elf: bool,
}

impl InnerWhirConfig {
    /// Production conservative `[BCIKS20]` Johnson config:
    /// - `L0A_M16`: `130.96 b` (`cap_d3 = 0, use_rt_elf = false`, bit-identical with Stage 3 v2.1)
    /// - `L0B_M20`: `132.15 b` (`cap_d3 = 0, use_rt_elf = false`, legacy `ELF_STREAM`)
    /// - `L0B_M20_LB6`: `136.53 b` (`lb0 = 6, cap_d3 = 3, use_rt_elf = true`, Stage 3B Tier-0!)
    pub fn prod(profile: InnerProfile) -> Self {
        Self {
            profile,
            fold_pow: profile.prod_fold_pow[0..profile.n_rounds].to_vec(),
            query_pow: profile.prod_query_pow[0..profile.n_rounds].to_vec(),
            cap_d3: profile.cap_d3,
            use_rt_elf: profile.use_rt_elf,
        }
    }

    /// Stage 3B Tier-0 Production `L0b_M20` `lb = 6` + `cap_d3 = 3` (`27` cap digests/tree) +
    /// Aligned 2-Tree `rt_elf` + `SYSCALL_READ_CTX` (`136.53 b` conservative `[BCIKS20]` Johnson!).
    pub fn prod_l0b_lb6() -> Self {
        Self::prod(InnerProfile::L0B_M20_LB6)
    }

    /// Stage 3B 2-Hop Tier-0 Production `L0b_M20` `lb = 7` + `cap_d3 = 3` + Aligned 2-Tree `rt_elf` (`134.03 b`).
    pub fn prod_l0b_lb7() -> Self {
        Self::prod(InnerProfile::L0B_M20_LB7)
    }

    /// Fast development / test config for `L0B_M20_LB6` (`--pow dev8`, `cap_d3 = 3`, `use_rt_elf = true`).
    pub fn dev_pow8_l0b_lb6() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M20_LB6)
    }

    /// Fast development / test config for `L0B_M20_LB7` (`--pow dev8`, `cap_d3 = 0`, `use_rt_elf = true`).
    pub fn dev_pow8_l0b_lb7() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M20_LB7)
    }

    /// Stage 3B Tier-0 production config (`L0B_M20_LB9`: `133.49 b`, `Q = [25, 19, 16]`, `cap_d3 = 0`, `use_rt_elf = true`).
    pub fn prod_l0b_lb9() -> Self {
        Self::prod(InnerProfile::L0B_M20_LB9)
    }

    /// Fast development / test config for `L0B_M20_LB9` (`--pow dev8`, `cap_d3 = 0`, `use_rt_elf = true`).
    pub fn dev_pow8_l0b_lb9() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M20_LB9)
    }

    /// Stage 3B Direct 1-Hop PREFERRED production config (`L0B_M20_LB9_2R`: `130.92 b` -> `128.203 b` E2E!).
    pub fn prod_l0b_lb9_2r() -> Self {
        Self::prod(InnerProfile::L0B_M20_LB9_2R)
    }

    /// Fast development / test config for `L0B_M20_LB9_2R` (`--pow dev8`).
    pub fn dev_pow8_l0b_lb9_2r() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M20_LB9_2R)
    }

    /// Stage 3B Direct 1-Hop FALLBACK production config (`L0B_M20_LB10_2R`: `129.96 b` -> `128.009 b` E2E!).
    pub fn prod_l0b_lb10_2r() -> Self {
        Self::prod(InnerProfile::L0B_M20_LB10_2R)
    }

    /// Fast development / test config for `L0B_M20_LB10_2R` (`--pow dev8`).
    pub fn dev_pow8_l0b_lb10_2r() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M20_LB10_2R)
    }

    /// Stage 3B PRODUCTION Direct 1-Hop 1-Tree Boot-Hash (`L0B_1TREE_LB9_2R`: `130.98 b` -> `128.212 b` E2E, Verifiable Compute Non-ZK).
    pub fn prod_l0b_1tree_lb9() -> Self {
        Self::prod(InnerProfile::L0B_1TREE_LB9_2R)
    }

    /// Fast development / test config for `L0B_1TREE_LB9_2R` (`--pow dev8`).
    pub fn dev_pow8_l0b_1tree_lb9() -> Self {
        Self::dev_pow8(InnerProfile::L0B_1TREE_LB9_2R)
    }

    /// Stage 3B Direct 1-Hop 1-Tree Boot-Hash FALLBACK (`L0B_1TREE_LB10_2R`: `m0 = 19`, Verifiable Compute Non-ZK).
    pub fn prod_l0b_1tree_lb10() -> Self {
        Self::prod(InnerProfile::L0B_1TREE_LB10_2R)
    }

    /// Fast development / test config for `L0B_1TREE_LB10_2R` (`--pow dev8`).
    pub fn dev_pow8_l0b_1tree_lb10() -> Self {
        Self::dev_pow8(InnerProfile::L0B_1TREE_LB10_2R)
    }

    /// Stage 3B-P2 PRODUCTION Direct 1-Hop 1-Tree Boot-Hash + Poseidon2 Precompile (`L0B_1TREE_P2`: `130.98 b` -> `128.212 b` E2E).
    pub fn prod_l0b_1tree_p2() -> Self {
        Self::prod(InnerProfile::L0B_1TREE_P2)
    }

    /// Fast development / test config for `L0B_1TREE_P2` (`--pow dev8`).
    pub fn dev_pow8_l0b_1tree_p2() -> Self {
        Self::dev_pow8(InnerProfile::L0B_1TREE_P2)
    }

    /// Stage 5 PRODUCTION Full B1–B3 ZK + Native Poseidon2 Precompile (`L0B_M19_ZK_P2`: `130.98 b`, `zk_ok = true`, `128.212 b` E2E).
    pub fn prod_l0b_m19_zk_p2() -> Self {
        Self::prod(InnerProfile::L0B_M19_ZK_P2)
    }

    /// Fast development / test config for `L0B_M19_ZK_P2` (`--pow dev8`).
    pub fn dev_pow8_l0b_m19_zk_p2() -> Self {
        Self::dev_pow8(InnerProfile::L0B_M19_ZK_P2)
    }

    /// Multi-Chunk IVC Tier-0 Leaf PRODUCTION config (`L0B_CHUNK_P2`, `m0=19, lb0=7, K=[5,5], ds=[2], Q=[36,24], pow=28` -> `142.6600 b`).
    pub fn prod_l0b_chunk_p2() -> Self {
        Self::prod(InnerProfile::L0B_CHUNK_P2)
    }

    /// Fast development / test config for `L0B_CHUNK_P2` (`--pow dev8`).
    pub fn dev_pow8_l0b_chunk_p2() -> Self {
        Self::dev_pow8(InnerProfile::L0B_CHUNK_P2)
    }

    /// Fast development / test config (`--pow dev8`).
    pub fn dev_pow8(profile: InnerProfile) -> Self {
        Self::uniform_pow(profile, 8)
    }

    pub fn uniform_pow(profile: InnerProfile, bits: u32) -> Self {
        Self {
            profile,
            fold_pow: vec![bits; profile.n_rounds],
            query_pow: vec![bits; profile.n_rounds],
            cap_d3: profile.cap_d3,
            use_rt_elf: profile.use_rt_elf,
        }
    }

    pub fn header_elems(&self) -> Vec<F> {
        let p = self.profile;
        let extended = self.use_rt_elf || self.cap_d3 > 0 || p.use_boot_hash;
        let mut out = Vec::with_capacity(12 + 4 * p.n_rounds);
        if extended {
            out.push(F(0x4243_4852_5633_3203)); // "BCHRV32\x03" (Stage 3B: cap_d3 + rt_elf / boot_hash + READ_CTX)
        } else {
            out.push(F(0x4243_4852_5633_3202)); // "BCHRV32\x02" (Stage 3 v2.1: bit-identical for L0a/L0b!)
        }
        out.push(F(p.log_rows as u64));
        out.push(F(p.m0_in() as u64));
        out.push(F(p.lb0 as u64));
        out.push(F(p.n_rounds as u64));
        out.push(F(p.gkr4_layers() as u64));
        for i in 0..p.n_rounds {
            out.push(F(p.k[i] as u64));
        }
        for i in 0..(p.n_rounds - 1) {
            out.push(F(p.ds[i] as u64));
        }
        for i in 0..p.n_rounds {
            out.push(F(p.q[i] as u64));
        }
        for &fp in &self.fold_pow {
            out.push(F(fp as u64));
        }
        for &qp in &self.query_pow {
            out.push(F(qp as u64));
        }
        if extended {
            out.push(F(self.cap_d3 as u64));
            out.push(F(self.use_rt_elf as u64));
            if p.n_ood > 1 {
                out.push(F(p.n_ood as u64));
            }
            if p.use_boot_hash {
                out.push(F(if p.use_chunk {
                    4
                } else if p.use_p2 {
                    if p.is_zk() { 3 } else { 2 }
                } else {
                    1
                }));
            }
        }
        out
    }
}

/// Complete, self-describing specification of Stage 3B's Tier-0 `L0b_M20` `lb = 6` + `cap_d3 = 3` +
/// Aligned 2-Tree `rt_elf` + `SYSCALL_READ_CTX` inner proof system for Wave 2's `WCPU-128` verifier ROM.
#[derive(Clone, Debug, PartialEq)]
pub struct L0bLb6Spec {
    pub profile: InnerProfile,
    pub log_rows: usize,
    pub n_rows: usize,
    pub n_exec: usize,
    pub m_w: usize,
    pub m_elf: usize,
    pub lb0: usize,
    pub k_w: [usize; 3],
    pub k_elf: usize,
    pub ds: [usize; 2],
    pub q: [usize; 3],
    pub m_final: usize,
    pub final_len: usize,
    pub tree_h: [usize; 3],
    pub merkle3_depth: [usize; 3],
    pub cap_d3: usize,
    pub cap_len: usize,
    pub merkle_steps: [usize; 3],
    pub elf_tree_h: usize,
    pub elf_merkle3_depth: usize,
    pub elf_merkle_steps: usize,
    pub elf_leaf_elems: usize,
    pub prod_fold_pow: [u32; 3],
    pub prod_query_pow: [u32; 3],
    pub gkr4_layers: usize,
    pub elf_col_map: [usize; N_ELF_COLS],
    pub ctx_pub_in_base: u32,
    pub ctx_u32_words: usize,
    pub domain_elf_meta: F,
    pub whir_bits_johnson_conservative: f64,
}

impl L0bLb6Spec {
    pub fn canonical() -> Self {
        let p = InnerProfile::L0B_M20_LB6;
        let g = p.round_geoms();
        let cap_d3 = p.cap_d3;
        Self {
            profile: p,
            log_rows: p.log_rows,
            n_rows: p.n_rows(),
            n_exec: p.n_exec(),
            m_w: p.m0_in(),
            m_elf: p.m_elf(),
            lb0: p.lb0,
            k_w: p.k,
            k_elf: p.k_elf(),
            ds: p.ds,
            q: p.q,
            m_final: p.m_final(),
            final_len: p.final_len(),
            tree_h: [g[0].tree_h, g[1].tree_h, g[2].tree_h],
            merkle3_depth: [g[0].merkle3_depth, g[1].merkle3_depth, g[2].merkle3_depth],
            cap_d3,
            cap_len: pow3(cap_d3),
            merkle_steps: [
                g[0].merkle3_depth - cap_d3,
                g[1].merkle3_depth - cap_d3,
                g[2].merkle3_depth - cap_d3,
            ],
            elf_tree_h: g[0].tree_h,
            elf_merkle3_depth: g[0].merkle3_depth,
            elf_merkle_steps: g[0].merkle3_depth - cap_d3,
            elf_leaf_elems: 1usize << p.k_elf(),
            prod_fold_pow: p.prod_fold_pow,
            prod_query_pow: p.prod_query_pow,
            gkr4_layers: p.gkr4_layers(),
            elf_col_map: ELF_COL_MAP,
            ctx_pub_in_base: SYSCALL_READ_CTX_BASE,
            ctx_u32_words: CTX_U32_WORDS,
            domain_elf_meta: DOMAIN_ELF_META,
            whir_bits_johnson_conservative: 136.53,
        }
    }
}

// ===================================================================== 3-ary Merkle Cap Helpers (Critic 1 M3)

/// Extract the `3^{cap_d3}` cap digests at level `tree.depth - cap_d3` (padded with `empty[lvl]`).
pub fn extract_merkle3_cap(tree: &Merkle3Tree, cap_d3: usize) -> Vec<Digest5> {
    if cap_d3 == 0 {
        return Vec::new();
    }
    assert!(cap_d3 < tree.depth, "cap_d3 {} >= tree.depth {}", cap_d3, tree.depth);
    let cap_lvl = tree.depth - cap_d3;
    let cap_len = pow3(cap_d3);
    let layer = &tree.layers[cap_lvl];
    let pad = tree.empty[cap_lvl];
    let mut cap = Vec::with_capacity(cap_len);
    for k in 0..cap_len {
        cap.push(if k < layer.len() { layer[k] } else { pad });
    }
    cap
}

/// Open only the bottom `tree.depth - cap_d3` sibling pairs leading up to `cap[top_idx]`.
pub fn open_merkle3_to_cap(
    tree: &Merkle3Tree,
    leaf_idx: usize,
    cap_d3: usize,
) -> Vec<[Digest5; 2]> {
    let full = tree.open(leaf_idx);
    if cap_d3 == 0 {
        full
    } else {
        full[0..(tree.depth - cap_d3)].to_vec()
    }
}

/// Deterministically hash `3^{cap_d3}` cap digests up `cap_d3` levels via 3-ary `DM-GL16` `compress3_traced`
/// to recover the exact tree root (`(3^{cap_d3} - 1) / 2` perms = `13` perms for `cap_d3 = 3`), binding every cap digest!
pub fn merkle3_root_from_cap_traced(
    cap: &[Digest5],
    cap_d3: usize,
) -> Result<(Digest5, Vec<PermRecord>), String> {
    if cap_d3 == 0 || cap_d3 > 10 {
        return Err(format!("invalid cap_d3 {}", cap_d3));
    }
    let expected_len = pow3(cap_d3);
    if cap.len() != expected_len {
        return Err(format!("cap len {} != 3^{} = {}", cap.len(), cap_d3, expected_len));
    }
    let mut cur = cap.to_vec();
    let mut perms = Vec::with_capacity((expected_len - 1) / 2);
    for _ in 0..cap_d3 {
        let next_len = cur.len() / 3;
        let mut next = Vec::with_capacity(next_len);
        for j in 0..next_len {
            let (parent, rec) = compress3_traced([cur[3 * j], cur[3 * j + 1], cur[3 * j + 2]]);
            perms.push(rec);
            next.push(parent);
        }
        cur = next;
    }
    debug_assert_eq!(cur.len(), 1);
    Ok((cur[0], perms))
}

/// Verify a 3-ary Merkle opening of `steps = total_depth - cap_d3` levels landing on `cap[top_idx]`.
/// Critic 1 M3: decomposes ALL `total_depth` trits (both bottom `steps` AND top `cap_d3` trits in `{0, 1, 2}`),
/// verifies exact base-3 reconstruction of `leaf_idx`, and checks `cur == cap[top_idx]`.
pub fn verify_merkle3_to_cap_traced(
    cap: &[Digest5],
    cap_d3: usize,
    total_depth: usize,
    leaf_idx: usize,
    leaf_digest: Digest5,
    sibs: &[[Digest5; 2]],
) -> (bool, Digest5, Vec<u8>, Vec<PermRecord>) {
    if cap_d3 == 0 || cap_d3 >= total_depth || total_depth > 20 {
        return (false, [F::ZERO; 5], Vec::new(), Vec::new());
    }
    let cap_len = pow3(cap_d3);
    let steps = total_depth - cap_d3;
    if cap.len() != cap_len || sibs.len() != steps {
        return (false, [F::ZERO; 5], Vec::new(), Vec::new());
    }
    let mut trits = Vec::with_capacity(total_depth);
    let mut recs = Vec::with_capacity(steps);
    let mut cur = leaf_digest;
    let mut idx = leaf_idx;
    for lvl in 0..steps {
        let trit = idx % 3;
        trits.push(trit as u8);
        let children = match trit {
            0 => [cur, sibs[lvl][0], sibs[lvl][1]],
            1 => [sibs[lvl][0], cur, sibs[lvl][1]],
            _ => [sibs[lvl][0], sibs[lvl][1], cur],
        };
        let (parent, rec) = compress3_traced(children);
        recs.push(rec);
        cur = parent;
        idx /= 3;
    }
    let top_idx = idx;
    // Decompose and constrain all cap_d3 top trits in {0, 1, 2}
    let mut top_rem = top_idx;
    for _ in 0..cap_d3 {
        let trit = top_rem % 3;
        trits.push(trit as u8);
        top_rem /= 3;
    }
    if top_rem != 0 || top_idx >= cap_len {
        return (false, cur, trits, recs);
    }
    // Verify exact base-3 reconstruction across all total_depth trits
    let mut recon = 0usize;
    let mut p3 = 1usize;
    for &t in &trits {
        if t > 2 {
            return (false, cur, trits, recs);
        }
        recon += (t as usize) * p3;
        p3 *= 3;
    }
    let ok = recon == leaf_idx && cur == cap[top_idx];
    (ok, cur, trits, recs)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ProofDefect {
    None,
    GkrSumcheck,
    GkrLayer0ZeroDenom,
    GkrChildBoundary,
    GkrLibraMaskEval,
    ZcRound,
    AirCol,
    ShRound,
    PowFold,
    PowQuery,
    OodVal,
    MerkleLeaf0,
    MerkleSibling0,
    MerkleSiblingLast,
    /// Fix 1 adversarial tests: GKR-LogUp-balanced cross-row swaps on `is_blind_gkr` rows `2,560 <-> 2,561`
    /// (GKR4 passes 100%; ONLY the 9 linear `is_blind_gkr` Pair A/B/C AIR constraints catch them!).
    BlindPairASwap,
    BlindPairBSwap,
    BlindPairCSwap,
}

// ===================================================================== ZK Seed & Randomizers

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"bch-reccpu-zk-v2");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
}

/// Read 32 bytes (256 bits) of fresh cryptographic entropy from `/dev/urandom`.
/// Fails cleanly if the OS CSPRNG is unavailable (never falls back to a hardcoded seed).
pub fn os_random_seed32() -> Result<[u8; 32], String> {
    use std::io::Read;
    let mut f = std::fs::File::open("/dev/urandom")
        .map_err(|e| format!("failed to open /dev/urandom for ZK seed: {e}"))?;
    let mut seed = [0u8; 32];
    f.read_exact(&mut seed)
        .map_err(|e| format!("failed to read 32 bytes from /dev/urandom: {e}"))?;
    Ok(seed)
}

/// Multiplicative coset shift `g_r` for WHIR round `r`:
/// - On Stage 5 Full-ZK (`L0B_M19_ZK_P2`): shifts Tree 0 to `g * <omega_{29}>` (`g = 7`, primitive generator)
///   and Tree 1 to `g^{2^6} * <omega_{21}>` (`g_1 = 7^{64}`) so `Y^{2^{17}} = 7^{2^{17}} != ±1` for EVERY
///   evaluation point (eliminating B2 `X_0` coset annihilation with 0 extra PLONK rows!).
/// - On all pre-existing profiles (`L0a`, `L0b`, `3B`, `3B-P2`): returns `F::ONE` (100% unchanged!).
#[inline]
pub fn whir_coset_shift(profile: InnerProfile, round: usize) -> F {
    if profile.is_zk() && profile.use_boot_hash {
        let g0 = F(7);
        match round {
            0 => g0,
            1 => g0.pow(1u64 << profile.k[0]),
            _ => F::ONE,
        }
    } else {
        F::ONE
    }
}

#[inline]
fn leaf_salt_f2(seed32: &[u8; 32], tree_tag: u8, leaf_idx: usize) -> [F; SALT_ELEMS] {
    let mut buf = [0u8; 45];
    buf[0..32].copy_from_slice(seed32);
    buf[32] = tree_tag;
    buf[33..41].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[41..45].copy_from_slice(b"SALT");
    let h = sha256(&buf);
    let v0 = u64::from_le_bytes(h[0..8].try_into().unwrap()) % P;
    let v1 = u64::from_le_bytes(h[8..16].try_into().unwrap()) % P;
    [F(v0), F(v1)]
}

fn fill_randomizer(seed32: &[u8; 32], tag: &[u8; 4], out: &mut [F]) {
    let mut ctr = 0u64;
    let mut i = 0usize;
    let mut buf = [0u8; 44];
    buf[0..32].copy_from_slice(seed32);
    buf[40..44].copy_from_slice(tag);
    while i < out.len() {
        buf[32..40].copy_from_slice(&ctr.to_le_bytes());
        let h = sha256(&buf);
        for lane in 0..4 {
            if i < out.len() {
                let v = u64::from_le_bytes(h[8 * lane..8 * lane + 8].try_into().unwrap());
                if v < P {
                    out[i] = F(v);
                    i += 1;
                }
            }
        }
        ctr += 1;
    }
}

// ===================================================================== Polynomial & Fold Helpers

pub fn pow_vec_ef(u: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(cur);
        cur = cur.square();
    }
    out
}

pub fn pow_vec_base(u: F, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(EF::from_base(cur));
        cur = cur.square();
    }
    out
}

pub fn eval_poly_ef(c: &[EF], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.mul(x).add(coeff);
    }
    acc
}

pub fn eval_poly_at_base(c: &[EF], x: F) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.scale(x).add(coeff);
    }
    acc
}

pub fn eval_mono_mle(a: &[EF], pt: &[EF]) -> EF {
    let m = pt.len();
    assert_eq!(a.len(), 1 << m);
    let mut buf = a.to_vec();
    for b in 0..m {
        let half = 1 << (m - 1 - b);
        let p = pt[b];
        for i in 0..half {
            buf[i] = buf[2 * i].add(p.mul(buf[2 * i + 1]));
        }
    }
    buf[0]
}

#[inline]
fn interp_deg2(y0: EF, y1: EF, y2: EF) -> [EF; 3] {
    let c0 = y0;
    let c2 = y0.sub(y1.add(y1)).add(y2).scale(F(INV_2));
    let c1 = y1.sub(c0).sub(c2);
    [c0, c1, c2]
}

fn interp_deg8(y: &[EF; 9]) -> [EF; 9] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 9];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 9];
    for k in 1..9 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..9 {
        for i in (k..9).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 9];
    let mut basis = [F::ZERO; 9];
    basis[0] = F::ONE;
    for k in 0..9 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 8 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 9];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

fn interp_deg9(y: &[EF; 10]) -> [EF; 10] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 10];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 10];
    for k in 1..10 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..10 {
        for i in (k..10).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 10];
    let mut basis = [F::ZERO; 10];
    basis[0] = F::ONE;
    for k in 0..10 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 9 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 10];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

/// Parametric base-field leaf fold (Tree 0, `leaf.len() == 2^k`) on coset `coset_g * <omega_{log_n}>`.
pub fn fold_leaf_base_traced_coset(
    leaf: &[F],
    leaf_idx: usize,
    log_n: usize,
    alphas: &[EF],
    coset_g: F,
) -> (EF, Vec<Vec<EF>>) {
    let k = alphas.len();
    let leaf_len = 1usize << k;
    assert_eq!(leaf.len(), leaf_len);
    let w_inv_dom = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = coset_g.inv().mul(w_inv_dom.pow(leaf_idx as u64));
    let mut layers = Vec::with_capacity(k);

    let wk_inv = F::two_adic_generator(k).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = vec![EF::ZERO; leaf_len / 2];
    for m in 0..(leaf_len / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = wk_inv.pow(bitrev(m, k - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    layers.push(cur.clone());
    y_base_inv = y_base_inv.square();

    for s in 1..k {
        let pairs = 1usize << (k - 1 - s);
        let w_inv = F::two_adic_generator(k - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

/// Parametric base-field leaf fold (Tree 0, `leaf.len() == 2^k`) in domain `log_n` (`coset_g = 1`).
pub fn fold_leaf_base_traced(
    leaf: &[F],
    leaf_idx: usize,
    log_n: usize,
    alphas: &[EF],
) -> (EF, Vec<Vec<EF>>) {
    fold_leaf_base_traced_coset(leaf, leaf_idx, log_n, alphas, F::ONE)
}

/// Parametric EF leaf fold (Tree `i >= 1`, `leaf.len() == 2^k`) on coset `coset_g * <omega_{log_n}>`.
pub fn fold_leaf_ef_traced_coset(
    leaf: &[EF],
    leaf_idx: usize,
    log_n: usize,
    alphas: &[EF],
    coset_g: F,
) -> (EF, Vec<Vec<EF>>) {
    let k = alphas.len();
    assert_eq!(leaf.len(), 1usize << k);
    let w_inv_dom = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = coset_g.inv().mul(w_inv_dom.pow(leaf_idx as u64));
    let mut layers = Vec::with_capacity(k);
    let mut cur = leaf.to_vec();

    for s in 0..k {
        let pairs = 1usize << (k - 1 - s);
        let w_inv = F::two_adic_generator(k - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

/// Parametric EF leaf fold (Tree `i >= 1`, `leaf.len() == 2^k`) in domain `log_n` (`coset_g = 1`).
pub fn fold_leaf_ef_traced(
    leaf: &[EF],
    leaf_idx: usize,
    log_n: usize,
    alphas: &[EF],
) -> (EF, Vec<Vec<EF>>) {
    fold_leaf_ef_traced_coset(leaf, leaf_idx, log_n, alphas, F::ONE)
}

/// Evaluate analytic combined initial WHIR weight `w0(z)` for ANY `InnerProfile` (legacy wrapper without `blk=9` child masks).
pub fn eval_w0_rv32im(
    profile: InnerProfile,
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gkr_r_scs: &[Vec<EF>],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    eval_w0_rv32im_full(profile, z, r_zc, r_sh, gkr_r_scs, None, None, gamma_col, beta_sh, eta)
}

/// Evaluate analytic combined initial WHIR weight `w0(z)` for ANY `InnerProfile` (`L0a M16`, `L0b M20`,
/// `L0B_1TREE_*`, or Stage 5 `L0B_M19_ZK_P2` with Libra §4.3 `blk=9` masked-children ZK-GKR!).
pub fn eval_w0_rv32im_full(
    profile: InnerProfile,
    z: &[EF],
    r_zc: &[EF],
    r_sh: &[EF],
    gkr_r_scs: &[Vec<EF>],
    gkr_s_pairs: Option<&[(EF, EF)]>,
    gkr_lambdas: Option<&[EF]>,
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let m0 = profile.m0_in();
    let log_rows = profile.log_rows;
    let n_rows = profile.n_rows();
    let gkr_layers = profile.gkr4_layers();
    assert_eq!(z.len(), m0);
    assert_eq!(r_zc.len(), log_rows);
    assert_eq!(r_sh.len(), log_rows);
    assert_eq!(gkr_r_scs.len(), gkr_layers);

    let one = EF::ONE;
    let (z_row, z_col) = if profile.use_boot_hash && !profile.is_zk() {
        // Direct m0 = 19 column-LSB Non-ZK layout: z[0..6] = col[0..6], z[6..19] = row[0..13]
        (&z[LOG_COLS..m0], &z[0..LOG_COLS])
    } else if profile.use_rt_elf || profile.use_factored_libra() {
        // Column-LSB ZK layout: z[0] = X_0, z[1..7] = col[0..6], z[7..m0] = row[0..log_rows]
        (&z[1 + LOG_COLS..m0], &z[1..1 + LOG_COLS])
    } else {
        // Legacy Stage 3 v2.1 layout:
        //   z[0] = X_0, z[1..1+log_rows] = row, z[1+log_rows..m0] = col
        (&z[1..1 + log_rows], &z[1 + log_rows..m0])
    };

    let mut col_w_gamma = one;
    let mut gp = gamma_col;
    for b in 0..6 {
        let zb = z_col[b];
        col_w_gamma = col_w_gamma.mul(one.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    let col_w_beta = if profile.use_boot_hash {
        // NEXT_COLS_BOOT = [0..16, 60, 61]:
        //   0..16: (1-z4)(1-z5) * prod_{b=0..4} ((1-zb) + beta^{2^b}*zb)
        //   60,61: z5*z4*z3*z2*(1-z1) * beta^16 * ((1-z0) + beta*z0)
        let mut lo16 = one.sub(z_col[4]).mul(one.sub(z_col[5]));
        let mut bp = beta_sh;
        for b in 0..4 {
            let zb = z_col[b];
            lo16 = lo16.mul(one.sub(zb).add(bp.mul(zb)));
            bp = bp.square();
        }
        // bp == beta_sh^{16}
        let hi60_61 = z_col[5]
            .mul(z_col[4])
            .mul(z_col[3])
            .mul(z_col[2])
            .mul(one.sub(z_col[1]))
            .mul(bp)
            .mul(one.sub(z_col[0]).add(beta_sh.mul(z_col[0])));
        lo16.add(hi60_61)
    } else {
        // NEXT_COLS = [0, 1, 60, 61]
        let p0 = one.sub(z_col[0]).add(beta_sh.mul(z_col[0]));
        let n1 = one.sub(z_col[1]);
        let lo_hi4 = one
            .sub(z_col[2])
            .mul(one.sub(z_col[3]))
            .mul(one.sub(z_col[4]))
            .mul(one.sub(z_col[5]));
        let hi_hi4 = z_col[2].mul(z_col[3]).mul(z_col[4]).mul(z_col[5]);
        n1.mul(p0).mul(lo_hi4.add(beta_sh.square().mul(hi_hi4)))
    };

    let eq_r_z = eval_eq(r_zc, z_row);
    let eq_rp_z = eval_eq(r_sh, z_row);
    let wit_inner = eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta)));
    if !profile.is_zk() {
        // Non-ZK (`use_boot_hash`, `m0 = 19`): no B1 `X_0` bit and no Libra mask table!
        return wit_inner;
    }
    let wit_part = one.sub(z[0]).mul(wit_inner);

    if profile.use_factored_libra() {
        // Stage 5 `4+4+4` Block-Aligned Factored Libra Mask Table on `X_0 = 1` (`m0 = 19`):
        //   addr = 1 | (lane << 1) | (0 << 3) | (d << 7) | (loc << 11) | (blk << 15)
        //   blk 0 = ZC (nv=12, deg=9), blk 1 = SH (nv=12, deg=2), blk 2..8 = GKR4 layers 1..=7 (nv=2k, deg=5)
        debug_assert_eq!(m0, 19);
        debug_assert_eq!(log_rows, 12);
        debug_assert_eq!(gkr_layers, 7);
        let lane_w = one
            .sub(z[1])
            .mul(one.sub(z[2]))
            .add(EF::U.mul(z[1]).mul(one.sub(z[2])))
            .add(EF::U2.mul(one.sub(z[1])).mul(z[2]));
        let mid_zero = one
            .sub(z[3])
            .mul(one.sub(z[4]))
            .mul(one.sub(z[5]))
            .mul(one.sub(z[6]));
        let mask_prefix = z[0].mul(mid_zero).mul(lane_w);

        let eq_deg = build_eq_table(&z[7..11]);
        let eq_loc = build_eq_table(&z[11..15]);
        let eq_blk = build_eq_table(&z[15..19]);

        let eq_c0 = eq_loc[0].mul(eq_deg[0]);
        // Prefix sums of eq_deg[1..=deg] for deg = 2, 5, 9 and tail eq_deg[6..=9]
        let s_deg_2 = eq_deg[1].add(eq_deg[2]);
        let s_deg_5 = s_deg_2.add(eq_deg[3]).add(eq_deg[4]).add(eq_deg[5]);
        let s_deg_69 = eq_deg[6].add(eq_deg[7]).add(eq_deg[8]).add(eq_deg[9]);
        let s_deg_9 = s_deg_5.add(s_deg_69);
        // Prefix sums of eq_loc[0..nv] for nv = 1..=14
        let mut s_loc = [EF::ZERO; 15];
        for i in 0..14 {
            s_loc[i + 1] = s_loc[i].add(eq_loc[i]);
        }

        let eval_p_deg = |r_val: EF, deg: usize| -> EF {
            let mut acc = eq_deg[deg];
            for d in (1..deg).rev() {
                acc = acc.mul(r_val).add(eq_deg[d]);
            }
            acc.mul(r_val)
        };

        let eval_block = |r_vec: &[EF], deg: usize, s_deg_val: EF| -> (EF, EF) {
            let nv = r_vec.len();
            let h_c = eq_c0
                .scale(F(1u64 << nv))
                .add(s_loc[nv].mul(s_deg_val).scale(F(1u64 << (nv - 1))));
            let mut v_c = eq_c0;
            for (loc, &rv) in r_vec.iter().enumerate() {
                v_c = v_c.add(eq_loc[loc].mul(eval_p_deg(rv, deg)));
            }
            (h_c, v_c)
        };

        let eval_block_r0_deg9 = |r_vec: &[EF]| -> (EF, EF) {
            let nv = r_vec.len();
            let s_loc_deg = s_loc[nv].mul(s_deg_5).add(eq_loc[0].mul(s_deg_69));
            let h_c = eq_c0
                .scale(F(1u64 << nv))
                .add(s_loc_deg.scale(F(1u64 << (nv - 1))));
            let mut v_c = eq_c0.add(eq_loc[0].mul(eval_p_deg(r_vec[0], GKR4_DEG_MASKED_R0)));
            for loc in 1..nv {
                v_c = v_c.add(eq_loc[loc].mul(eval_p_deg(r_vec[loc], GKR4_DEG)));
            }
            (h_c, v_c)
        };

        let mask_children = gkr_s_pairs.is_some() && gkr_lambdas.is_some();
        let mut blk_terms = [EF::ZERO; 9];
        let (h0, v0) = eval_block(r_zc, profile.deg_zc(), s_deg_9);
        blk_terms[0] = eq_blk[0].mul(h0.add(eta.mul(v0)));
        let (h1, v1) = eval_block(r_sh, 2, s_deg_2);
        blk_terms[1] = eq_blk[1].mul(h1.add(eta.mul(v1)));
        for k in 0..gkr_layers {
            let (hk, vk) = if mask_children && k + 1 < gkr_layers {
                eval_block_r0_deg9(&gkr_r_scs[k])
            } else {
                eval_block(&gkr_r_scs[k], GKR4_DEG, s_deg_5)
            };
            let mut term = eq_blk[2 + k].mul(hk.add(eta.mul(vk)));
            if let (Some(s_pairs), Some(lams)) = (gkr_s_pairs, gkr_lambdas) {
                if k >= 1 {
                    let prev = k - 1;
                    let r0_prev = gkr_r_scs[prev][0];
                    let delta_prev = r0_prev.mul(one.sub(r0_prev));
                    let (s0, s1) = s_pairs[prev];
                    let om0 = one.sub(s0);
                    let om1 = one.sub(s1);
                    let w00 = om0.mul(om1);
                    let w10 = s0.mul(om1);
                    let w01 = om0.mul(s1);
                    let w11 = s0.mul(s1);
                    let e_p = w00
                        .mul(eq_deg[0])
                        .add(w10.mul(eq_deg[2]))
                        .add(w01.mul(eq_deg[4]))
                        .add(w11.mul(eq_deg[6]));
                    let e_q = w00
                        .mul(eq_deg[1])
                        .add(w10.mul(eq_deg[3]))
                        .add(w01.mul(eq_deg[5]))
                        .add(w11.mul(eq_deg[7]));
                    let m_term = eq_blk[9]
                        .mul(eq_loc[prev])
                        .mul(delta_prev)
                        .mul(e_p.add(lams[k].mul(e_q)));
                    term = term.sub(m_term);
                }
            }
            blk_terms[2 + k] = term;
        }

        // Horner in eta^2 from blk=8 down to 0, then scale by eta^2
        let eta2 = eta.square();
        let mut mask_acc = blk_terms[8];
        for blk in (0..8).rev() {
            mask_acc = mask_acc.mul(eta2).add(blk_terms[blk]);
        }
        mask_acc = mask_acc.mul(eta2);
        return wit_part.add(mask_prefix.mul(mask_acc));
    }

    // Unified B1 Libra mask table on z[0] = 1:
    //   bits 1..3: EF lane (0, 1, 2)
    //   bits 3 .. m0 - 9: all 0
    //   bits m0 - 9 .. m0: 9-bit slot index (0..512)
    let mut mid_zero = one;
    for b in 3..(m0 - LIBRA_LOG_SLOTS) {
        mid_zero = mid_zero.mul(one.sub(z[b]));
    }
    let lane_w = one
        .sub(z[1])
        .mul(one.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(one.sub(z[2])))
        .add(EF::U2.mul(one.sub(z[1])).mul(z[2]));
    let mask_prefix = z[0].mul(mid_zero).mul(lane_w);
    let eq_slots = build_eq_table(&z[(m0 - LIBRA_LOG_SLOTS)..m0]);

    let mut mask_acc = EF::ZERO;
    let mut slot = 0usize;

    // Power tracker: eta^2 for h_zc, eta^3 for v_g_zc, eta^4 for h_sh, eta^5 for v_g_sh,
    // then eta^{6+2*(k-1)} for h_gkr[k-1], eta^{7+2*(k-1)} for v_gkr[k-1].
    let mut w_h = eta.square();
    let mut w_v = w_h.mul(eta);

    let n_rows_f = F(n_rows as u64);
    let half_rows_f = F((n_rows / 2) as u64);

    // 1. Libra ZC
    let deg_zc = profile.deg_zc();
    mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(n_rows_f).add(w_v)));
    slot += 1;
    for i in 0..log_rows {
        let mut rp = r_zc[i];
        for _d in 1..=deg_zc {
            mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(half_rows_f).add(w_v.mul(rp))));
            rp = rp.mul(r_zc[i]);
            slot += 1;
        }
    }

    // 2. Libra SH
    w_h = w_v.mul(eta);
    w_v = w_h.mul(eta);
    mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(n_rows_f).add(w_v)));
    slot += 1;
    for i in 0..log_rows {
        let r1 = r_sh[i];
        let r2 = r1.square();
        mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(half_rows_f).add(w_v.mul(r1))));
        mask_acc = mask_acc.add(eq_slots[slot + 1].mul(w_h.scale(half_rows_f).add(w_v.mul(r2))));
        slot += 2;
    }

    // 3. Libra GKR4 layers k = 1..=gkr_layers
    for k in 1..=gkr_layers {
        let n_vars = 2 * k - 1;
        let n_scale = F(1u64 << n_vars);
        let h_scale = F(1u64 << (n_vars - 1));
        w_h = w_v.mul(eta);
        w_v = w_h.mul(eta);

        mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(n_scale).add(w_v)));
        slot += 1;
        let r_sc = &gkr_r_scs[k - 1];
        assert_eq!(r_sc.len(), n_vars);
        for &ri in r_sc {
            let mut rp = ri;
            for _d in 1..=GKR4_DEG {
                mask_acc = mask_acc.add(eq_slots[slot].mul(w_h.scale(h_scale).add(w_v.mul(rp))));
                rp = rp.mul(ri);
                slot += 1;
            }
        }
    }
    debug_assert_eq!(slot, profile.n_libra_total());

    let mask_part = mask_prefix.mul(mask_acc);
    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF], r: &[EF], deg_zc: usize) -> EF {
    let mut acc = a[0];
    let mut k = 1usize;
    for &ri in r {
        let mut pw = ri;
        for _d in 1..=deg_zc {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(ri);
            k += 1;
        }
    }
    acc
}

fn eval_libra_sh(b: &[EF], rp: &[EF]) -> EF {
    let mut acc = b[0];
    let mut k = 1usize;
    for &ri in rp {
        acc = acc.add(b[k].mul(ri)).add(b[k + 1].mul(ri.square()));
        k += 2;
    }
    acc
}

// ===================================================================== Proof & Trace Types

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree0Opening {
    pub leaf: Vec<F>,
    pub salt: [F; SALT_ELEMS],
    pub sibs: Vec<[Digest5; 2]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeEfOpening {
    pub leaf: Vec<EF>,
    pub salt: [F; SALT_ELEMS],
    pub sibs: Vec<[Digest5; 2]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeElfOpening {
    pub leaf: Vec<F>,
    pub sibs: Vec<[Digest5; 2]>,
}

/// Complete parametric Inner `RV32IM` ZK Proof (supports `L0a M16`, legacy `L0b M20`, and Stage 3B `L0b M20 lb6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerRv32Proof {
    pub profile_id: u8, // 0 = L0a-M16, 1 = L0b-M20, 2 = L0b-M20-lb6
    pub cap_d3: u8,     // 0 for L0a/L0b, 3 (27 cap digests/tree) for L0b-M20-lb6
    pub use_rt_elf: bool,
    pub fold_pow_bits: Vec<u32>,
    pub query_pow_bits: Vec<u32>,
    pub rt0_in: Digest5,
    /// Preprocessed ELF Merkle root (`Some` iff `use_rt_elf`).
    pub rt_elf: Option<Digest5>,
    /// Maximum ELF init word address bound in `PROG_HASH_GL16` (`0` iff `!use_rt_elf`).
    pub elf_max_addr: u32,
    /// Number of ELF init words bound in `PROG_HASH_GL16` (`0` iff `!use_rt_elf`).
    pub n_elf_init: u32,
    /// Merkle caps (`3^{cap_d3}` digests) when `cap_d3 > 0`, empty when `cap_d3 == 0`.
    pub cap0: Vec<Digest5>,
    pub cap_elf: Vec<Digest5>,
    pub mid_caps: Vec<Vec<Digest5>>,
    pub gkr4: Gkr4Proof,
    pub h_zc: EF,
    pub zc_sc: Vec<[EF; DEG_ZC]>,
    /// Degree-9 ZC high coefficient `c_9` per round (`Some` iff `profile.use_boot_hash`).
    pub zc_sc_deg9_hi: Option<Vec<EF>>,
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    /// Boot-hash shifted columns `nxt[2..16]` (`Some` iff `profile.use_boot_hash`).
    pub next_eval_boot_hi: Option<[EF; 14]>,
    pub v_g_zc: EF,
    /// Preprocessed `f_elf` 8-column MLE evaluations at `r_zc` (`Some` iff `use_rt_elf`).
    pub elf_eval: Option<[EF; N_ELF_COLS]>,
    pub h_sh: EF,
    pub sh_sc: Vec<[EF; 2]>,
    pub sigma_shift: EF,
    pub v_g_sh: EF,
    /// `f_elf(c_elf=0, r_sh) + beta_sh * f_elf(c_elf=1, r_sh)` (`Some` iff `use_rt_elf`).
    pub sigma_shift_elf: Option<EF>,
    /// Per WHIR round `i = 0..n_rounds`: `K[i]` degree-2 sumcheck polynomials `[c0, c2]`.
    pub round_sc: Vec<Vec<[EF; 2]>>,
    /// Per WHIR round `i = 0..n_rounds`: 1 fold PoW nonce (checked before `alpha_{i,0}`).
    pub round_fold_pow: Vec<u64>,
    /// Intermediate Merkle roots `rt_1 .. rt_{n_rounds - 1}` (len `n_rounds - 1`).
    pub mid_roots: Vec<Digest5>,
    /// Intermediate OOD evaluations `ood_y_1 .. ood_y_{n_rounds - 1}` (len `n_rounds - 1`).
    pub mid_ood_y: Vec<EF>,
    /// Per WHIR round `i = 0..n_rounds`: query PoW nonce.
    pub round_query_pow: Vec<u64>,
    /// Final polynomial `a_final` (len `2^{m_final}`: 64 EFs for L0a, 128 EFs for L0b).
    pub a_final: Vec<EF>,
    /// Final sumcheck (`m_final` rounds of `[c0, c2]`).
    pub fin_sc: Vec<[EF; 2]>,
    /// Tree 0 witness openings (`Q[0]` base-field leaves).
    pub tree0_openings: Vec<Tree0Opening>,
    /// Tree 0 preprocessed ELF openings (`Q[0]` unsalted 2-F leaves when `use_rt_elf`, empty otherwise).
    pub tree_elf_openings: Vec<TreeElfOpening>,
    /// Tree `1..n_rounds-1` openings (`n_rounds - 1` vectors of `Q[i]` EF leaves).
    pub tree_ef_openings: Vec<Vec<TreeEfOpening>>,
}

const PROOF_MAGIC: [u8; 4] = *b"BCHR";

pub fn profile_to_id(p: InnerProfile) -> u8 {
    if p == InnerProfile::L0A_M16 {
        0
    } else if p == InnerProfile::L0B_M20 {
        1
    } else if p == InnerProfile::L0B_M20_LB6 {
        2
    } else if p == InnerProfile::L0B_M20_LB7 {
        3
    } else if p == InnerProfile::L0B_M20_LB9 {
        4
    } else if p == InnerProfile::L0B_M20_LB9_2R {
        5
    } else if p == InnerProfile::L0B_M20_LB10_2R {
        6
    } else if p == InnerProfile::L0B_1TREE_LB9_2R {
        7
    } else if p == InnerProfile::L0B_1TREE_LB10_2R {
        8
    } else if p == InnerProfile::L0B_1TREE_P2 {
        9
    } else if p == InnerProfile::L0B_M19_ZK_P2 {
        10
    } else if p == InnerProfile::L0B_CHUNK_P2 {
        11
    } else {
        panic!("unsupported InnerProfile '{}'", p.name);
    }
}

pub fn profile_from_id(id: u8) -> Result<InnerProfile, String> {
    match id {
        0 => Ok(InnerProfile::L0A_M16),
        1 => Ok(InnerProfile::L0B_M20),
        2 => Ok(InnerProfile::L0B_M20_LB6),
        3 => Ok(InnerProfile::L0B_M20_LB7),
        4 => Ok(InnerProfile::L0B_M20_LB9),
        5 => Ok(InnerProfile::L0B_M20_LB9_2R),
        6 => Ok(InnerProfile::L0B_M20_LB10_2R),
        7 => Ok(InnerProfile::L0B_1TREE_LB9_2R),
        8 => Ok(InnerProfile::L0B_1TREE_LB10_2R),
        9 => Ok(InnerProfile::L0B_1TREE_P2),
        10 => Ok(InnerProfile::L0B_M19_ZK_P2),
        11 => Ok(InnerProfile::L0B_CHUNK_P2),
        other => Err(format!("unknown InnerProfile id {}", other)),
    }
}

impl InnerRv32Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let profile = profile_from_id(self.profile_id).expect("invalid profile_id");
        let geoms = profile.round_geoms();
        let n_rounds = profile.n_rounds;
        let cap_d3 = self.cap_d3 as usize;
        let extended = self.profile_id >= 2 || cap_d3 > 0 || self.use_rt_elf;
        let mut out = Vec::with_capacity(140_000);

        let push_f = |o: &mut Vec<u8>, v: F| o.extend_from_slice(&v.to_le_bytes());
        let push_d = |o: &mut Vec<u8>, d: &Digest5| {
            for &x in d {
                push_f(o, x);
            }
        };
        let push_ef = |o: &mut Vec<u8>, v: EF| o.extend_from_slice(&v.to_le_bytes());

        // Self-describing header (bit-identical for profile_id <= 1 with cap_d3 == 0 & !use_rt_elf!)
        out.extend_from_slice(&PROOF_MAGIC);
        out.push(self.profile_id);
        out.push(n_rounds as u8);
        if extended {
            out.push(self.cap_d3);
            out.push(self.use_rt_elf as u8);
        }
        for &fp in &self.fold_pow_bits {
            out.push(fp as u8);
        }
        for &qp in &self.query_pow_bits {
            out.push(qp as u8);
        }

        push_d(&mut out, &self.rt0_in);
        if cap_d3 > 0 {
            assert_eq!(self.cap0.len(), pow3(cap_d3));
            for d in &self.cap0 {
                push_d(&mut out, d);
            }
        }
        if self.use_rt_elf {
            push_d(&mut out, self.rt_elf.as_ref().expect("rt_elf missing"));
            out.extend_from_slice(&self.elf_max_addr.to_le_bytes());
            out.extend_from_slice(&self.n_elf_init.to_le_bytes());
            if cap_d3 > 0 {
                assert_eq!(self.cap_elf.len(), pow3(cap_d3));
                for d in &self.cap_elf {
                    push_d(&mut out, d);
                }
            }
        } else if profile.use_boot_hash {
            out.extend_from_slice(&self.elf_max_addr.to_le_bytes());
            out.extend_from_slice(&self.n_elf_init.to_le_bytes());
        }
        let is_zk = profile.is_zk();
        let mask_children = profile.use_factored_libra();
        out.extend_from_slice(&self.gkr4.to_bytes_full(
            profile.gkr4_layers(),
            is_zk,
            profile.gkr4_root_is_4(),
            mask_children,
        ));
        if is_zk {
            push_ef(&mut out, self.h_zc);
        }
        for row in &self.zc_sc {
            for &v in row {
                push_ef(&mut out, v);
            }
        }
        if profile.use_boot_hash {
            let hi = self.zc_sc_deg9_hi.as_ref().expect("zc_sc_deg9_hi missing");
            assert_eq!(hi.len(), profile.log_rows);
            for &v in hi {
                push_ef(&mut out, v);
            }
        }
        for &v in &self.col_eval {
            push_ef(&mut out, v);
        }
        for &v in &self.next_eval {
            push_ef(&mut out, v);
        }
        if profile.use_boot_hash {
            let bhi = self.next_eval_boot_hi.as_ref().expect("next_eval_boot_hi missing");
            for &v in bhi {
                push_ef(&mut out, v);
            }
        }
        if is_zk {
            push_ef(&mut out, self.v_g_zc);
        }
        if self.use_rt_elf {
            let ee = self.elf_eval.as_ref().expect("elf_eval missing");
            for &v in ee {
                push_ef(&mut out, v);
            }
        }
        if is_zk {
            push_ef(&mut out, self.h_sh);
        }
        for row in &self.sh_sc {
            push_ef(&mut out, row[0]);
            push_ef(&mut out, row[1]);
        }
        push_ef(&mut out, self.sigma_shift);
        if is_zk {
            push_ef(&mut out, self.v_g_sh);
        }
        if self.use_rt_elf {
            push_ef(&mut out, self.sigma_shift_elf.expect("sigma_shift_elf missing"));
        }

        for i in 0..n_rounds {
            for sc in &self.round_sc[i] {
                push_ef(&mut out, sc[0]);
                push_ef(&mut out, sc[1]);
            }
            if self.fold_pow_bits[i] > 0 {
                out.extend_from_slice(&self.round_fold_pow[i].to_le_bytes());
            }
            if i + 1 < n_rounds {
                push_d(&mut out, &self.mid_roots[i]);
                if cap_d3 > 0 {
                    assert_eq!(self.mid_caps[i].len(), pow3(cap_d3));
                    for d in &self.mid_caps[i] {
                        push_d(&mut out, d);
                    }
                }
                for o in 0..profile.n_ood {
                    push_ef(&mut out, self.mid_ood_y[i * profile.n_ood + o]);
                }
            }
            if self.query_pow_bits[i] > 0 {
                out.extend_from_slice(&self.round_query_pow[i].to_le_bytes());
            }
        }
        for &v in &self.a_final {
            push_ef(&mut out, v);
        }
        for sc in &self.fin_sc {
            push_ef(&mut out, sc[0]);
            push_ef(&mut out, sc[1]);
        }

        // Tree 0 witness openings
        let steps0 = geoms[0].merkle3_depth - cap_d3;
        assert_eq!(self.tree0_openings.len(), geoms[0].q);
        for op in &self.tree0_openings {
            assert_eq!(op.leaf.len(), geoms[0].leaf_elems);
            assert_eq!(op.sibs.len(), steps0);
            for &v in &op.leaf {
                push_f(&mut out, v);
            }
            for &v in &op.salt {
                push_f(&mut out, v);
            }
            for s2 in &op.sibs {
                push_d(&mut out, &s2[0]);
                push_d(&mut out, &s2[1]);
            }
        }

        // Tree 0 preprocessed ELF openings (when use_rt_elf)
        if self.use_rt_elf {
            let elf_leaf_elems = 1usize << profile.k_elf();
            assert_eq!(self.tree_elf_openings.len(), geoms[0].q);
            for op in &self.tree_elf_openings {
                assert_eq!(op.leaf.len(), elf_leaf_elems);
                assert_eq!(op.sibs.len(), steps0);
                for &v in &op.leaf {
                    push_f(&mut out, v);
                }
                for s2 in &op.sibs {
                    push_d(&mut out, &s2[0]);
                    push_d(&mut out, &s2[1]);
                }
            }
        }

        // Tree 1..n_rounds-1 EF openings
        assert_eq!(self.tree_ef_openings.len(), n_rounds - 1);
        for r in 1..n_rounds {
            let ops = &self.tree_ef_openings[r - 1];
            let steps_r = geoms[r].merkle3_depth - cap_d3;
            assert_eq!(ops.len(), geoms[r].q);
            for op in ops {
                assert_eq!(op.leaf.len(), geoms[r].leaf_elems);
                assert_eq!(op.sibs.len(), steps_r);
                for &v in &op.leaf {
                    push_ef(&mut out, v);
                }
                for &v in &op.salt {
                    push_f(&mut out, v);
                }
                for s2 in &op.sibs {
                    push_d(&mut out, &s2[0]);
                    push_d(&mut out, &s2[1]);
                }
            }
        }
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            if *pos + n > raw.len() {
                return Err("InnerRv32Proof truncated".into());
            }
            let s = &raw[*pos..*pos + n];
            *pos += n;
            Ok(s)
        };
        let read_u8 = |pos: &mut usize| -> Result<u8, String> { Ok(take(pos, 1)?[0]) };
        let read_u32 = |pos: &mut usize| -> Result<u32, String> {
            Ok(u32::from_le_bytes(take(pos, 4)?.try_into().unwrap()))
        };
        let read_u64 = |pos: &mut usize| -> Result<u64, String> {
            Ok(u64::from_le_bytes(take(pos, 8)?.try_into().unwrap()))
        };
        let read_f = |pos: &mut usize| -> Result<F, String> {
            F::from_le_bytes_checked(take(pos, 8)?).ok_or_else(|| "non-canonical F >= P".into())
        };
        let read_d = |pos: &mut usize| -> Result<Digest5, String> {
            Ok([read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?, read_f(pos)?])
        };
        let read_ef = |pos: &mut usize| -> Result<EF, String> {
            EF::from_le_bytes_checked(take(pos, 24)?).ok_or_else(|| "non-canonical EF >= P".into())
        };

        if take(&mut pos, 4)? != PROOF_MAGIC {
            return Err("Invalid InnerRv32Proof magic".into());
        }
        let profile_id = read_u8(&mut pos)?;
        let profile = profile_from_id(profile_id)?;
        let n_rounds = read_u8(&mut pos)? as usize;
        if n_rounds != profile.n_rounds {
            return Err(format!("n_rounds {} != profile {}", n_rounds, profile.n_rounds));
        }
        let (cap_d3_u8, use_rt_elf) = if profile_id >= 2 {
            let c = read_u8(&mut pos)?;
            let u = read_u8(&mut pos)?;
            if u > 1 {
                return Err(format!("invalid use_rt_elf flag {}", u));
            }
            (c, u == 1)
        } else {
            (0u8, false)
        };
        let cap_d3 = cap_d3_u8 as usize;
        let cap_len = if cap_d3 > 0 { pow3(cap_d3) } else { 0 };

        let mut fold_pow_bits = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            fold_pow_bits.push(read_u8(&mut pos)? as u32);
        }
        let mut query_pow_bits = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            query_pow_bits.push(read_u8(&mut pos)? as u32);
        }

        let geoms = profile.round_geoms();
        for g in &geoms {
            if cap_d3 >= g.merkle3_depth {
                return Err(format!("cap_d3 {} >= merkle3_depth {}", cap_d3, g.merkle3_depth));
            }
        }
        let log_rows = profile.log_rows;
        let gkr_layers = profile.gkr4_layers();

        let rt0_in = read_d(&mut pos)?;
        let mut cap0 = Vec::with_capacity(cap_len);
        for _ in 0..cap_len {
            cap0.push(read_d(&mut pos)?);
        }
        let (rt_elf, elf_max_addr, n_elf_init, cap_elf) = if use_rt_elf {
            let re = read_d(&mut pos)?;
            let ema = read_u32(&mut pos)?;
            let nei = read_u32(&mut pos)?;
            let mut ce = Vec::with_capacity(cap_len);
            for _ in 0..cap_len {
                ce.push(read_d(&mut pos)?);
            }
            (Some(re), ema, nei, ce)
        } else if profile.use_boot_hash {
            let ema = read_u32(&mut pos)?;
            let nei = read_u32(&mut pos)?;
            (None, ema, nei, Vec::new())
        } else {
            (None, 0u32, 0u32, Vec::new())
        };

        let is_zk = profile.is_zk();
        let root_is_4 = profile.gkr4_root_is_4();
        let mask_children = profile.use_factored_libra();
        let gkr_len = gkr4_proof_bytes_full(gkr_layers, is_zk, root_is_4, mask_children);
        let gkr4 = Gkr4Proof::from_bytes_full(
            take(&mut pos, gkr_len)?,
            gkr_layers,
            is_zk,
            root_is_4,
            mask_children,
        )?;
        let h_zc = if is_zk { read_ef(&mut pos)? } else { EF::ZERO };
        let mut zc_sc = Vec::with_capacity(log_rows);
        for _ in 0..log_rows {
            let mut row = [EF::ZERO; DEG_ZC];
            for v in &mut row {
                *v = read_ef(&mut pos)?;
            }
            zc_sc.push(row);
        }
        let zc_sc_deg9_hi = if profile.use_boot_hash {
            let mut hi = Vec::with_capacity(log_rows);
            for _ in 0..log_rows {
                hi.push(read_ef(&mut pos)?);
            }
            Some(hi)
        } else {
            None
        };
        let mut col_eval = [EF::ZERO; N_COLS];
        for v in &mut col_eval {
            *v = read_ef(&mut pos)?;
        }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for v in &mut next_eval {
            *v = read_ef(&mut pos)?;
        }
        let next_eval_boot_hi = if profile.use_boot_hash {
            let mut bhi = [EF::ZERO; 14];
            for v in &mut bhi {
                *v = read_ef(&mut pos)?;
            }
            Some(bhi)
        } else {
            None
        };
        let v_g_zc = if is_zk { read_ef(&mut pos)? } else { EF::ZERO };
        let elf_eval = if use_rt_elf {
            let mut ee = [EF::ZERO; N_ELF_COLS];
            for v in &mut ee {
                *v = read_ef(&mut pos)?;
            }
            Some(ee)
        } else {
            None
        };
        let h_sh = if is_zk { read_ef(&mut pos)? } else { EF::ZERO };
        let mut sh_sc = Vec::with_capacity(log_rows);
        for _ in 0..log_rows {
            sh_sc.push([read_ef(&mut pos)?, read_ef(&mut pos)?]);
        }
        let sigma_shift = read_ef(&mut pos)?;
        let v_g_sh = if is_zk { read_ef(&mut pos)? } else { EF::ZERO };
        let sigma_shift_elf = if use_rt_elf {
            Some(read_ef(&mut pos)?)
        } else {
            None
        };

        let mut round_sc = Vec::with_capacity(n_rounds);
        let mut round_fold_pow = Vec::with_capacity(n_rounds);
        let mut mid_roots = Vec::with_capacity(n_rounds - 1);
        let mut mid_caps = Vec::with_capacity(if cap_d3 > 0 { n_rounds - 1 } else { 0 });
        let mut mid_ood_y = Vec::with_capacity(n_rounds - 1);
        let mut round_query_pow = Vec::with_capacity(n_rounds);

        for i in 0..n_rounds {
            let mut sc = Vec::with_capacity(geoms[i].k);
            for _ in 0..geoms[i].k {
                sc.push([read_ef(&mut pos)?, read_ef(&mut pos)?]);
            }
            round_sc.push(sc);
            let fp_nonce = if fold_pow_bits[i] > 0 { read_u64(&mut pos)? } else { 0 };
            round_fold_pow.push(fp_nonce);
            if i + 1 < n_rounds {
                mid_roots.push(read_d(&mut pos)?);
                if cap_d3 > 0 {
                    let mut mc = Vec::with_capacity(cap_len);
                    for _ in 0..cap_len {
                        mc.push(read_d(&mut pos)?);
                    }
                    mid_caps.push(mc);
                }
                for _ in 0..profile.n_ood {
                    mid_ood_y.push(read_ef(&mut pos)?);
                }
            }
            let qp_nonce = if query_pow_bits[i] > 0 { read_u64(&mut pos)? } else { 0 };
            round_query_pow.push(qp_nonce);
        }

        let mut a_final = Vec::with_capacity(profile.final_len());
        for _ in 0..profile.final_len() {
            a_final.push(read_ef(&mut pos)?);
        }
        let mut fin_sc = Vec::with_capacity(profile.m_final());
        for _ in 0..profile.m_final() {
            fin_sc.push([read_ef(&mut pos)?, read_ef(&mut pos)?]);
        }

        let steps0 = geoms[0].merkle3_depth - cap_d3;
        let mut tree0_openings = Vec::with_capacity(geoms[0].q);
        for _ in 0..geoms[0].q {
            let mut leaf = Vec::with_capacity(geoms[0].leaf_elems);
            for _ in 0..geoms[0].leaf_elems {
                leaf.push(read_f(&mut pos)?);
            }
            let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
            let mut sibs = Vec::with_capacity(steps0);
            for _ in 0..steps0 {
                sibs.push([read_d(&mut pos)?, read_d(&mut pos)?]);
            }
            tree0_openings.push(Tree0Opening { leaf, salt, sibs });
        }

        let mut tree_elf_openings = Vec::new();
        if use_rt_elf {
            let elf_leaf_elems = 1usize << profile.k_elf();
            tree_elf_openings.reserve(geoms[0].q);
            for _ in 0..geoms[0].q {
                let mut leaf = Vec::with_capacity(elf_leaf_elems);
                for _ in 0..elf_leaf_elems {
                    leaf.push(read_f(&mut pos)?);
                }
                let mut sibs = Vec::with_capacity(steps0);
                for _ in 0..steps0 {
                    sibs.push([read_d(&mut pos)?, read_d(&mut pos)?]);
                }
                tree_elf_openings.push(TreeElfOpening { leaf, sibs });
            }
        }

        let mut tree_ef_openings = Vec::with_capacity(n_rounds - 1);
        for r in 1..n_rounds {
            let steps_r = geoms[r].merkle3_depth - cap_d3;
            let mut ops = Vec::with_capacity(geoms[r].q);
            for _ in 0..geoms[r].q {
                let mut leaf = Vec::with_capacity(geoms[r].leaf_elems);
                for _ in 0..geoms[r].leaf_elems {
                    leaf.push(read_ef(&mut pos)?);
                }
                let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
                let mut sibs = Vec::with_capacity(steps_r);
                for _ in 0..steps_r {
                    sibs.push([read_d(&mut pos)?, read_d(&mut pos)?]);
                }
                ops.push(TreeEfOpening { leaf, salt, sibs });
            }
            tree_ef_openings.push(ops);
        }

        if pos != raw.len() {
            return Err(format!("trailing bytes in InnerRv32Proof: {}", raw.len() - pos));
        }

        Ok(Self {
            profile_id,
            cap_d3: cap_d3_u8,
            use_rt_elf,
            fold_pow_bits,
            query_pow_bits,
            rt0_in,
            rt_elf,
            elf_max_addr,
            n_elf_init,
            cap0,
            cap_elf,
            mid_caps,
            gkr4,
            h_zc,
            zc_sc,
            zc_sc_deg9_hi,
            col_eval,
            next_eval,
            next_eval_boot_hi,
            v_g_zc,
            elf_eval,
            h_sh,
            sh_sc,
            sigma_shift,
            v_g_sh,
            sigma_shift_elf,
            round_sc,
            round_fold_pow,
            mid_roots,
            mid_ood_y,
            round_query_pow,
            a_final,
            fin_sc,
            tree0_openings,
            tree_elf_openings,
            tree_ef_openings,
        })
    }
}

#[derive(Clone, Debug)]
pub struct SumcheckStepTrace {
    pub claim_in: EF,
    pub full_coeffs: Vec<EF>,
    pub challenge: EF,
    pub claim_out: EF,
}

#[derive(Clone, Debug)]
pub struct PowCheckTrace {
    pub label: &'static str,
    pub round: usize,
    pub bits: u32,
    pub nonce: u64,
    pub state0_out: F,
}

#[derive(Clone, Debug)]
pub struct TreeQueryTrace {
    pub round: usize,
    pub query_pos: usize,
    pub leaf_idx: usize,
    pub leaf_digest: Digest5,
    pub leaf_perms: Vec<PermRecord>,
    pub merkle_trits: Vec<u8>,
    pub merkle_perms: Vec<PermRecord>,
    pub folded_val: EF,
    pub u_j: F,
}

/// Complete verification trace emitted by `verify_inner_rv32`, ready for `BCH-RecCPU` / `WCPU-128` verifier ROM!
#[derive(Clone, Debug)]
pub struct InnerVerificationTrace {
    pub profile: InnerProfile,
    pub cap_d3: usize,
    pub use_rt_elf: bool,
    pub pub_stmt: PubStmtBytes,
    pub pub_stmt_bytes: [u8; PUB_STMT_BYTES],
    pub rt_elf: Option<Digest5>,
    pub elf_max_addr: u32,
    pub n_elf_init: u32,
    pub elf_eval: Option<[EF; N_ELF_COLS]>,
    pub sigma_shift_elf: Option<EF>,
    pub beta_elf: Option<EF>,
    pub elf_stream_elems: Vec<F>,
    pub elf_stream_perms: Vec<PermRecord>,
    pub cap_root_perms: Vec<PermRecord>,
    pub transcript_perms: Vec<PermRecord>,
    pub gkr4: Gkr4ClaimOut,
    pub pow_checks: Vec<PowCheckTrace>,
    pub zc_steps: Vec<SumcheckStepTrace>,
    pub sh_steps: Vec<SumcheckStepTrace>,
    pub round_steps: Vec<Vec<SumcheckStepTrace>>,
    pub fin_steps: Vec<SumcheckStepTrace>,
    pub pub_elf: [EF; 6],
    pub pub_row_eval: PubRowEval,
    pub tau: Vec<EF>,
    pub r_zc: Vec<EF>,
    pub r_sh: Vec<EF>,
    pub alphas: Vec<Vec<EF>>,
    pub alphas_fin: Vec<EF>,
    pub ood_z: Vec<EF>,
    pub gammas: Vec<EF>,
    pub q_indices: Vec<Vec<usize>>,
    pub query_traces: Vec<Vec<TreeQueryTrace>>,
    pub elf_query_traces: Vec<TreeQueryTrace>,
    pub w0_val: EF,
    pub w_final_val: EF,
    pub f_fin_val: EF,
    pub witness_dm_gl16_perms: usize,
    pub elf_dm_gl16_perms: usize,
    pub total_dm_gl16_perms: usize,
}

// ===================================================================== Streaming AVX-512 3-ary Merkle Builders

fn build_tree0_3ary(
    f0_mono: &[F],
    m0: usize,
    lb0: usize,
    k0: usize,
    merkle_depth: usize,
    seed32: &[u8; 32],
    coset_g: F,
) -> Merkle3Tree {
    let log_n0 = m0 + lb0;
    let tree_h = log_n0 - k0;
    let n_cosets = 1usize << lb0;
    let coset_len = 1usize << m0;
    let leaf_elems = 1usize << k0;
    let q_per_coset = 1usize << (m0 - k0);
    let tw = precompute_twiddles(m0);
    let w_n0 = F::two_adic_generator(log_n0);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << tree_h];
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<(usize, usize, Vec<Digest5>)> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end {
                continue;
            }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let leaf_len = leaf_elems + SALT_ELEMS;
                let mut batch8: Vec<Vec<F>> = (0..8).map(|_| vec![F::ZERO; leaf_len]).collect();
                let mut local = vec![[F::ZERO; 5]; (end - start) * q_per_coset];
                let mut shift = coset_g.mul(w_n0.pow(start as u64));
                let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k0)).collect();
                let q_shift = m0 - k0;

                for (ci, k) in (start..end).enumerate() {
                    eval_coset_base(f0_mono, m0, shift, tw_ref, &mut buf);
                    let row_off = ci * q_per_coset;
                    let mut q = 0usize;
                    while q + 8 <= q_per_coset {
                        for lane in 0..8 {
                            let ql = q + lane;
                            let leaf_idx = (ql << lb0) | k;
                            let dst = &mut batch8[lane];
                            for pos in 0..leaf_elems {
                                dst[pos] = buf[ql + (bitrevs[pos] << q_shift)];
                            }
                            let salt = leaf_salt_f2(seed32, 0, leaf_idx);
                            dst[leaf_elems] = salt[0];
                            dst[leaf_elems + 1] = salt[1];
                        }
                        let refs: [&[F]; 8] = std::array::from_fn(|i| batch8[i].as_slice());
                        let digs = hash_leaf_8x(&refs);
                        local[row_off + q..row_off + q + 8].copy_from_slice(&digs);
                        q += 8;
                    }
                    while q < q_per_coset {
                        let leaf_idx = (q << lb0) | k;
                        let dst = &mut batch8[0];
                        for pos in 0..leaf_elems {
                            dst[pos] = buf[q + (bitrevs[pos] << q_shift)];
                        }
                        let salt = leaf_salt_f2(seed32, 0, leaf_idx);
                        dst[leaf_elems] = salt[0];
                        dst[leaf_elems + 1] = salt[1];
                        local[row_off + q] = hash_leaf(dst);
                        q += 1;
                    }
                    shift = shift.mul(w_n0);
                }
                (start, end, local)
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for (start, end, local) in results {
        for (ci, k) in (start..end).enumerate() {
            let row_off = ci * q_per_coset;
            for q in 0..q_per_coset {
                leaf_digests[(q << lb0) | k] = local[row_off + q];
            }
        }
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, merkle_depth)
}

fn open_tree0_leaf(
    f0_mono: &[F],
    m0: usize,
    lb0: usize,
    k0: usize,
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
    coset_g: F,
) -> (Vec<F>, [F; SALT_ELEMS]) {
    let k = leaf_idx & ((1 << lb0) - 1);
    let q = leaf_idx >> lb0;
    let w_n0 = F::two_adic_generator(m0 + lb0);
    let shift = coset_g.mul(w_n0.pow(k as u64));
    let mut buf = vec![F::ZERO; 1 << m0];
    eval_coset_base(f0_mono, m0, shift, tw, &mut buf);
    let leaf_elems = 1usize << k0;
    let mut vals = vec![F::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k0);
        vals[pos] = buf[q + (j << (m0 - k0))];
    }
    (vals, leaf_salt_f2(seed32, 0, leaf_idx))
}

fn build_tree_ef_3ary(
    f_mono: &[EF],
    tree_tag: u8,
    m: usize,
    lb: usize,
    k_fold: usize,
    merkle_depth: usize,
    seed32: &[u8; 32],
    coset_g: F,
) -> Merkle3Tree {
    let log_n = m + lb;
    let tree_h = log_n - k_fold;
    let n_cosets = 1usize << lb;
    let coset_len = 1usize << m;
    let leaf_elems = 1usize << k_fold;
    let q_per_coset = 1usize << (m - k_fold);
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << tree_h];
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<(usize, usize, Vec<Digest5>)> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end {
                continue;
            }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![EF::ZERO; coset_len];
                let leaf_len = leaf_elems * 3 + SALT_ELEMS;
                let mut batch8: Vec<Vec<F>> = (0..8).map(|_| vec![F::ZERO; leaf_len]).collect();
                let mut local = vec![[F::ZERO; 5]; (end - start) * q_per_coset];
                let mut shift = coset_g.mul(w_n.pow(start as u64));
                let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_fold)).collect();
                let q_shift = m - k_fold;

                for (ci, c) in (start..end).enumerate() {
                    eval_coset_ef(f_mono, m, shift, tw_ref, &mut buf);
                    let row_off = ci * q_per_coset;
                    let mut q = 0usize;
                    while q + 8 <= q_per_coset {
                        for lane in 0..8 {
                            let ql = q + lane;
                            let leaf_idx = (ql << lb) | c;
                            let dst = &mut batch8[lane];
                            for pos in 0..leaf_elems {
                                let v = buf[ql + (bitrevs[pos] << q_shift)];
                                dst[3 * pos] = v.0[0];
                                dst[3 * pos + 1] = v.0[1];
                                dst[3 * pos + 2] = v.0[2];
                            }
                            let salt = leaf_salt_f2(seed32, tree_tag, leaf_idx);
                            dst[leaf_elems * 3] = salt[0];
                            dst[leaf_elems * 3 + 1] = salt[1];
                        }
                        let refs: [&[F]; 8] = std::array::from_fn(|i| batch8[i].as_slice());
                        let digs = hash_leaf_r9_8x(&refs);
                        local[row_off + q..row_off + q + 8].copy_from_slice(&digs);
                        q += 8;
                    }
                    while q < q_per_coset {
                        let leaf_idx = (q << lb) | c;
                        let dst = &mut batch8[0];
                        for pos in 0..leaf_elems {
                            let v = buf[q + (bitrevs[pos] << q_shift)];
                            dst[3 * pos] = v.0[0];
                            dst[3 * pos + 1] = v.0[1];
                            dst[3 * pos + 2] = v.0[2];
                        }
                        let salt = leaf_salt_f2(seed32, tree_tag, leaf_idx);
                        dst[leaf_elems * 3] = salt[0];
                        dst[leaf_elems * 3 + 1] = salt[1];
                        local[row_off + q] = hash_leaf_r9(dst);
                        q += 1;
                    }
                    shift = shift.mul(w_n);
                }
                (start, end, local)
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for (start, end, local) in results {
        for (ci, c) in (start..end).enumerate() {
            let row_off = ci * q_per_coset;
            for q in 0..q_per_coset {
                leaf_digests[(q << lb) | c] = local[row_off + q];
            }
        }
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, merkle_depth)
}

fn open_tree_ef_leaf(
    f_mono: &[EF],
    tree_tag: u8,
    m: usize,
    lb: usize,
    k_fold: usize,
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
    coset_g: F,
) -> (Vec<EF>, [F; SALT_ELEMS]) {
    let c = leaf_idx & ((1 << lb) - 1);
    let q = leaf_idx >> lb;
    let w_n = F::two_adic_generator(m + lb);
    let shift = coset_g.mul(w_n.pow(c as u64));
    let mut buf = vec![EF::ZERO; 1 << m];
    eval_coset_ef(f_mono, m, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_fold;
    let mut vals = vec![EF::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    (vals, leaf_salt_f2(seed32, tree_tag, leaf_idx))
}

// ===================================================================== WHIR Fold Step Helper

fn run_fold_sc_step(
    f_cur: &mut Vec<EF>,
    w_cur: &mut Vec<EF>,
    whir_claim: &mut EF,
    tr: &mut Gl16Transcript,
    fold_pow: u32,
    bad_pow: bool,
) -> ([EF; 2], u64, EF) {
    let half = f_cur.len() / 2;
    let mut y0 = EF::ZERO;
    let mut y1 = EF::ZERO;
    let mut y2 = EF::ZERO;
    for i in 0..half {
        let f0v = f_cur[2 * i];
        let f1v = f_cur[2 * i + 1];
        let w0v = w_cur[2 * i];
        let w1v = w_cur[2 * i + 1];
        y0 = y0.add(f0v.mul(w0v));
        y1 = y1.add(f1v.mul(w1v));
        y2 = y2.add(f1v.add(f1v).sub(f0v).mul(w1v.add(w1v).sub(w0v)));
    }
    let coeffs = interp_deg2(y0, y1, y2);
    let send = [coeffs[0], coeffs[2]];
    tr.absorb_efs(&send);

    let nonce = if fold_pow > 0 {
        if bad_pow {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.check_pow(fold_pow, bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(fold_pow)
        }
    } else {
        0
    };

    let c1 = whir_claim.sub(send[0].add(send[0])).sub(send[1]);
    let a = tr.squeeze_ef();
    *whir_claim = eval_poly_ef(&[send[0], c1, send[1]], a);

    let mut nf = Vec::with_capacity(half);
    let mut nw = Vec::with_capacity(half);
    for i in 0..half {
        nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
        nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
    }
    *f_cur = nf;
    *w_cur = nw;
    (send, nonce, a)
}

// ===================================================================== Prover (`L0a M16` + `L0b M20` + `L0b M20 lb6`)

pub fn prove_inner_rv32(
    trace_raw: &[[F; N_COLS]],
    stmt: &PublicStatement,
    zk_seed: u64,
    cfg: &InnerWhirConfig,
    defect: ProofDefect,
) -> InnerRv32Proof {
    prove_inner_rv32_with_seed32(trace_raw, stmt, expand_zk_seed_u64(zk_seed), cfg, defect)
}

pub fn prove_inner_rv32_with_seed32(
    trace_raw: &[[F; N_COLS]],
    stmt: &PublicStatement,
    seed32: [u8; 32],
    cfg: &InnerWhirConfig,
    defect: ProofDefect,
) -> InnerRv32Proof {
    let profile = cfg.profile;
    assert_eq!(stmt.profile, profile, "stmt profile != cfg profile");
    assert_eq!(cfg.use_rt_elf, profile.use_rt_elf, "cfg.use_rt_elf != profile.use_rt_elf");
    let log_rows = profile.log_rows;
    let n_rows = profile.n_rows();
    let n_blind = profile.n_blind();
    let m0 = profile.m0_in();
    let gkr_layers = profile.gkr4_layers();
    let geoms = profile.round_geoms();
    let n_rounds = profile.n_rounds;
    let cap_d3 = cfg.cap_d3;
    let use_rt_elf = cfg.use_rt_elf;
    let use_boot_hash = profile.use_boot_hash;
    let is_zk = profile.is_zk();
    let mask_children = profile.use_factored_libra();
    let deg_zc = profile.deg_zc();
    let n_next = profile.n_next();
    assert_eq!(trace_raw.len(), n_rows);
    if is_zk {
        assert!(profile.n_libra_total() <= LIBRA_MAX_SLOTS);
    }
    for g in &geoms {
        assert!(cap_d3 < g.merkle3_depth, "cap_d3 {} >= merkle3_depth {}", cap_d3, g.merkle3_depth);
    }

    let pub_stmt = PubStmtBytes::from_statement(stmt);

    // 0. If use_rt_elf, build preprocessed ELF table f_elf (8,192 × 8) + 3-ary Tree_elf (m_elf=16, K_elf=1)
    let mut elf_bundle = if use_rt_elf {
        let (elf_rows, f_elf_evals, f_elf_mono, tree_elf) =
            build_elf_tree_3ary(profile, &stmt.rom, &stmt.elf_init);
        let rt_e = tree_elf.root();
        if let Some(expected_rt) = stmt.rt_elf {
            assert_eq!(rt_e, expected_rt, "computed rt_elf != stmt.rt_elf");
        }
        let cap_e = extract_merkle3_cap(&tree_elf, cap_d3);
        Some((elf_rows, f_elf_evals, f_elf_mono, tree_elf, rt_e, cap_e))
    } else {
        None
    };
    let rt_elf = elf_bundle.as_ref().map(|b| b.4);
    let cap_elf = elf_bundle.as_ref().map(|b| b.5.clone()).unwrap_or_default();
    let elf_max_addr = if (use_rt_elf || use_boot_hash) && !profile.use_chunk { stmt.elf_max_addr } else { 0 };
    let n_elf_init = if (use_rt_elf || use_boot_hash) && !profile.use_chunk { stmt.elf_init.len() as u32 } else { 0 };

    // 1. Apply Critic 1's Dual-Half B2 row blinding (when is_zk)
    let mut trace = trace_raw.to_vec();
    if is_zk {
        let mut b2_rand = vec![F::ZERO; n_blind * N_COLS];
        fill_randomizer(&seed32, b"B2RN", &mut b2_rand);
        apply_b2_blinding(&mut trace, profile, &b2_rand);
        let r0 = profile.blind_start_row();
        let r1 = r0 + 1;
        match defect {
            ProofDefect::BlindPairASwap => {
                for c in [37usize, 38, 39] {
                    let tmp = trace[r0][c];
                    trace[r0][c] = trace[r1][c];
                    trace[r1][c] = tmp;
                }
            }
            ProofDefect::BlindPairBSwap => {
                for c in [44usize, 50, 51] {
                    let tmp = trace[r0][c];
                    trace[r0][c] = trace[r1][c];
                    trace[r1][c] = tmp;
                }
            }
            ProofDefect::BlindPairCSwap => {
                for c in [47usize, 48, 27, 28, 29, 30] {
                    let tmp = trace[r0][c];
                    trace[r0][c] = trace[r1][c];
                    trace[r1][c] = tmp;
                }
            }
            _ => {}
        }
    }

    // 2. Build full hypercube f0_evals (len = 2^m0)
    let mut f0_evals = vec![F::ZERO; 1usize << m0];
    if !is_zk {
        // Direct m0 = 19 column-LSB Non-ZK layout: f0_evals[(r << 6) | c] = trace[r][c]
        for r in 0..n_rows {
            for c in 0..N_COLS {
                f0_evals[(r << LOG_COLS) | c] = trace[r][c];
            }
        }
    } else {
        let mut b1_rand = vec![F::ZERO; 1usize << (m0 - 1)];
        fill_randomizer(&seed32, b"B1RN", &mut b1_rand);
        for i in 0..(1usize << (m0 - 1)) {
            f0_evals[2 * i + 1] = b1_rand[i];
        }
        if use_rt_elf || profile.use_factored_libra() {
            // Column-LSB ZK witness layout (X_0 at bit 0, col[0..6] at bits 1..7, row[0..log_rows] at bits 7..m0)
            for r in 0..n_rows {
                for c in 0..N_COLS {
                    let idx = (r << (LOG_COLS + 1)) | (c << 1);
                    f0_evals[idx] = trace[r][c];
                }
            }
        } else {
            // Legacy Stage 3 v2.1 layout (X_0 at bit 0, row at bits 1..1+log_rows, col at MSBs)
            for r in 0..n_rows {
                for c in 0..N_COLS {
                    let idx = (c << (log_rows + 1)) | (r << 1);
                    f0_evals[idx] = trace[r][c];
                }
            }
        }
    }

    // Extract unified Libra masks (ZC + SH + GKR4 layers 1..=gkr_layers [+ blk=9 child masks iff mask_children]) iff is_zk
    let (libra_zc, libra_sh, libra_gkr, gkr_child_masks, h_zc, h_sh) = if is_zk {
        let root_is_4 = profile.gkr4_root_is_4();
        let (l_zc, l_sh, l_gkr, c_masks) = if profile.use_factored_libra() {
            // Stage 5 `4+4+4` block-aligned factored Libra mask addresses on `X_0 = 1`:
            //   addr = 1 | (lane << 1) | (0 << 3) | (d << 7) | (loc << 11) | (blk << 15)
            //   blk 0 = ZC, blk 1 = SH, blk 2..=8 = GKR4 layers 1..=7 (Round 0 deg-9 on internal layers),
            //   blk 9 = Libra §4.3 GKR child masks m_k[0..8] for internal layers k = 0..6 (loc = k, d = c)
            let read_444_ef = |blk: usize, loc: usize, d: usize| -> EF {
                let base = 1 | (d << 7) | (loc << 11) | (blk << 15);
                EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]])
            };
            let mut l_zc = Vec::with_capacity(profile.n_libra_zc());
            l_zc.push(read_444_ef(0, 0, 0));
            for loc in 0..log_rows {
                for d in 1..=deg_zc {
                    l_zc.push(read_444_ef(0, loc, d));
                }
            }
            let mut l_sh = Vec::with_capacity(profile.n_libra_sh());
            l_sh.push(read_444_ef(1, 0, 0));
            for loc in 0..log_rows {
                for d in 1..=2 {
                    l_sh.push(read_444_ef(1, loc, d));
                }
            }
            let mut l_gkr: Vec<Vec<EF>> = Vec::with_capacity(gkr_layers);
            for k in 1..=gkr_layers {
                let nv = gkr4_layer_n_vars(k, root_is_4);
                let blk = 2 + (k - 1);
                let mask_r0 = k < gkr_layers;
                let mut layer_m = Vec::with_capacity(gkr4_libra_layer_efs_full(k, root_is_4, mask_r0));
                layer_m.push(read_444_ef(blk, 0, 0));
                for loc in 0..nv {
                    let deg_loc = if loc == 0 && mask_r0 { GKR4_DEG_MASKED_R0 } else { GKR4_DEG };
                    for d in 1..=deg_loc {
                        layer_m.push(read_444_ef(blk, loc, d));
                    }
                }
                l_gkr.push(layer_m);
            }
            let mut c_masks: Vec<[EF; 8]> = Vec::with_capacity(gkr_layers - 1);
            for layer_idx in 0..(gkr_layers - 1) {
                c_masks.push(std::array::from_fn(|c| read_444_ef(9, layer_idx, c)));
            }
            (l_zc, l_sh, l_gkr, Some(c_masks))
        } else {
            let read_slot_ef = |slot: usize| -> EF {
                let base = 1 | (slot << (m0 - LIBRA_LOG_SLOTS));
                EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]])
            };
            let mut slot_cur = 0usize;
            let n_lzc = profile.n_libra_zc();
            let mut l_zc = Vec::with_capacity(n_lzc);
            for _ in 0..n_lzc {
                l_zc.push(read_slot_ef(slot_cur));
                slot_cur += 1;
            }
            let n_lsh = profile.n_libra_sh();
            let mut l_sh = Vec::with_capacity(n_lsh);
            for _ in 0..n_lsh {
                l_sh.push(read_slot_ef(slot_cur));
                slot_cur += 1;
            }
            let mut l_gkr: Vec<Vec<EF>> = Vec::with_capacity(gkr_layers);
            for k in 1..=gkr_layers {
                let cnt = gkr4_libra_layer_efs(k);
                let mut layer_m = Vec::with_capacity(cnt);
                for _ in 0..cnt {
                    layer_m.push(read_slot_ef(slot_cur));
                    slot_cur += 1;
                }
                l_gkr.push(layer_m);
            }
            debug_assert_eq!(slot_cur, profile.n_libra_total());
            (l_zc, l_sh, l_gkr, None)
        };

        let mut hz = l_zc[0].scale(F(n_rows as u64));
        for &c in &l_zc[1..] {
            hz = hz.add(c.scale(F((n_rows / 2) as u64)));
        }
        let mut hs = l_sh[0].scale(F(n_rows as u64));
        for &c in &l_sh[1..] {
            hs = hs.add(c.scale(F((n_rows / 2) as u64)));
        }
        (l_zc, l_sh, l_gkr, c_masks, hz, hs)
    } else {
        (Vec::new(), Vec::new(), Vec::new(), None, EF::ZERO, EF::ZERO)
    };

    // 3. Commit f0 via 3-ary DM-GL16 Merkle tree (Tree 0, AVX-512 accelerated!)
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, m0);
    let coset0 = whir_coset_shift(profile, 0);
    let tree0 = build_tree0_3ary(&f0_mono, m0, profile.lb0, geoms[0].k, geoms[0].merkle3_depth, &seed32, coset0);
    let rt0_in = tree0.root();
    let cap0 = extract_merkle3_cap(&tree0, cap_d3);

    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    tr.absorb(&pub_stmt.to_transcript_elems());
    tr.absorb_digest(&rt0_in);
    if profile.use_chunk {
        let cb = stmt.chunk.as_ref().expect("L0B_CHUNK_P2 statement missing ChunkBoundary");
        tr.absorb(&cb.to_transcript_elems());
    } else if use_boot_hash {
        tr.absorb(&[F(elf_max_addr as u64), F(n_elf_init as u64)]);
    }

    // 4. Libra-Masked 4-ary 1-Phase GKR-LogUp (`leaf_idx = (g << log_rows) | row`)
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let pub_tabs = PublicRowTables::build(stmt, gamma_lu);
    let (p_leaves, q_leaves) = build_gkr_leaves(&trace, &pub_tabs, profile, gamma_lu, beta_lu);

    let gkr_def = match defect {
        ProofDefect::GkrSumcheck => Gkr4Defect::SumcheckRound,
        ProofDefect::GkrLayer0ZeroDenom => Gkr4Defect::ZeroDenomLayer0,
        ProofDefect::GkrChildBoundary => Gkr4Defect::ChildBoundary,
        ProofDefect::GkrLibraMaskEval => Gkr4Defect::LibraMaskEval,
        _ => Gkr4Defect::None,
    };
    let (gkr4, gkr_out) = prove_gkr4_logup_full(
        &p_leaves,
        &q_leaves,
        gkr_layers,
        profile.gkr4_root_is_4(),
        if is_zk { Some(&libra_gkr) } else { None },
        gkr_child_masks.as_deref(),
        &mut tr,
        gkr_def,
    );
    // leaf_idx = (g << log_rows) | row => LSBs = row, MSBs = group!
    let r_row_lu = &gkr_out.r_leaf[0..log_rows];
    let r_group: [EF; LOG_GROUPS] = gkr_out.r_leaf[log_rows..log_rows + LOG_GROUPS].try_into().unwrap();

    // 5. Batched Outer Zerocheck (AIR + GKR Leaf [+ Libra ZC iff is_zk])
    if is_zk {
        tr.absorb_ef(h_zc);
    }
    let alpha_air = tr.squeeze_ef();
    let mut tau = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau.push(tr.squeeze_ef());
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = if is_zk { tr.squeeze_ef() } else { EF::ZERO };

    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = if is_zk {
        kappa.mul(leaf_target).add(rho_zc.mul(h_zc))
    } else {
        kappa.mul(leaf_target)
    };

    let mut eq_tau_cur = build_eq_table(&tau);
    let mut eq_lu_cur = build_eq_table(r_row_lu);
    let mut cols_cur: Vec<[EF; N_COLS]> = (0..n_rows)
        .map(|r| std::array::from_fn(|c| EF::from_base(trace[r][c])))
        .collect();
    let mut next_cur: Vec<[EF; N_NEXT_BOOT]> = (0..n_rows)
        .map(|r| {
            let nr = shift_row(r, n_rows);
            std::array::from_fn(|j| EF::from_base(trace[nr][NEXT_COLS_BOOT[j]]))
        })
        .collect();
    let mut pub_cur: Vec<PubRowEval> = (0..n_rows).map(|r| pub_tabs.at_row(r)).collect();
    let mut elf_cur: Vec<[EF; N_ELF_COLS]> = if let Some(ref eb) = elf_bundle {
        eb.0.iter()
            .map(|row| std::array::from_fn(|c| EF::from_base(row[c])))
            .collect()
    } else {
        Vec::new()
    };

    let mut r_zc = vec![EF::ZERO; log_rows];
    let mut zc_sc = vec![[EF::ZERO; DEG_ZC]; log_rows];
    let mut zc_sc_deg9_hi = if use_boot_hash { Some(vec![EF::ZERO; log_rows]) } else { None };
    let mut libra_prefix = if is_zk { libra_zc[0] } else { EF::ZERO };
    let mut libra_rem_sums = vec![EF::ZERO; log_rows];
    if is_zk {
        for i in 0..log_rows {
            let mut s = EF::ZERO;
            for d in 1..=deg_zc {
                s = s.add(libra_zc[1 + i * deg_zc + (d - 1)]);
            }
            libra_rem_sums[i] = s;
        }
    }

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let n_eval_pts = deg_zc + 1;

    for round in 0..log_rows {
        let half = 1usize << (log_rows - 1 - round);
        let rem_bits = log_rows - 1 - round;
        let mut suffix_libra = EF::ZERO;
        if rem_bits > 0 {
            let sc = F(1u64 << (rem_bits - 1));
            for j in (round + 1)..log_rows {
                suffix_libra = suffix_libra.add(libra_rem_sums[j].scale(sc));
            }
        }
        let mult_rem = F(1u64 << rem_bits);

        let eval_range = |b_start: usize, b_end: usize| -> [EF; 10] {
            let mut ys = [EF::ZERO; 10];
            let mut x_pt = vec![EF::ZERO; log_rows];
            for k in 0..round {
                x_pt[k] = r_zc[k];
            }
            for b in b_start..b_end {
                for bit in 0..rem_bits {
                    x_pt[round + 1 + bit] = if (b >> bit) & 1 == 1 { EF::ONE } else { EF::ZERO };
                }
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let et0 = eq_tau_cur[i0];
                let det = eq_tau_cur[i1].sub(et0);
                let el0 = eq_lu_cur[i0];
                let del = eq_lu_cur[i1].sub(el0);
                let c0 = &cols_cur[i0];
                let c1 = &cols_cur[i1];
                let n0 = &next_cur[i0];
                let n1 = &next_cur[i1];
                let p0 = &pub_cur[i0];
                let p1 = &pub_cur[i1];

                let dc: [EF; N_COLS] = std::array::from_fn(|j| c1[j].sub(c0[j]));
                let dn: [EF; N_NEXT_BOOT] = std::array::from_fn(|j| n1[j].sub(n0[j]));
                let dp = PubRowEval {
                    rom_active: p1.rom_active.sub(p0.rom_active),
                    rom_fp: p1.rom_fp.sub(p0.rom_fp),
                    is_elf_init: p1.is_elf_init.sub(p0.is_elf_init),
                    elf_init_addr: p1.elf_init_addr.sub(p0.elf_init_addr),
                    ram_init_val: p1.ram_init_val.sub(p0.ram_init_val),
                    is_extra_ram: p1.is_extra_ram.sub(p0.is_extra_ram),
                    is_ram_step: p1.is_ram_step.sub(p0.is_ram_step),
                    pub_in_active: p1.pub_in_active.sub(p0.pub_in_active),
                    pub_in_fp: p1.pub_in_fp.sub(p0.pub_in_fp),
                    pub_out_active: p1.pub_out_active.sub(p0.pub_out_active),
                    pub_out_fp: p1.pub_out_fp.sub(p0.pub_out_fp),
                };

                let mut cur_et = et0;
                let mut cur_el = el0;
                let mut cur_c = *c0;
                let mut cur_n = *n0;
                let mut cur_p = *p0;

                for t in 0..n_eval_pts {
                    x_pt[round] = EF::from_base(F(t as u64));
                    let rc = eval_row_coords_ext(&x_pt, use_boot_hash, profile.use_p2, profile.use_chunk);
                    let cur_n4 = [cur_n[0], cur_n[1], cur_n[16], cur_n[17]];
                    let air_v = eval_rv32im_air_ext(
                        &rc,
                        &cur_c,
                        &cur_n,
                        &cur_p,
                        stmt.pc_init,
                        stmt.exit_code,
                        elf_max_addr,
                        n_elf_init,
                        &stmt.prog_hash_gl16,
                        alpha_air,
                        profile.forbid_trap(),
                        use_boot_hash,
                        profile.use_p2,
                        stmt.chunk.as_ref(),
                    );
                    let leaf_v = eval_rv32im_leaf_combined_ext(
                        &rc,
                        &cur_c,
                        &cur_n4,
                        &cur_p,
                        gamma_lu,
                        beta_lu,
                        &r_group,
                        lambda_lu,
                        use_rt_elf,
                        use_boot_hash,
                        profile.use_p2,
                        profile.use_chunk,
                    );
                    ys[t] = ys[t].add(cur_et.mul(air_v).add(kappa.mul(cur_el.mul(leaf_v))));
                    if t + 1 < n_eval_pts {
                        cur_et = cur_et.add(det);
                        cur_el = cur_el.add(del);
                        for j in 0..N_COLS {
                            cur_c[j] = cur_c[j].add(dc[j]);
                        }
                        for j in 0..N_NEXT_BOOT {
                            cur_n[j] = cur_n[j].add(dn[j]);
                        }
                        cur_p.rom_active = cur_p.rom_active.add(dp.rom_active);
                        cur_p.rom_fp = cur_p.rom_fp.add(dp.rom_fp);
                        cur_p.is_elf_init = cur_p.is_elf_init.add(dp.is_elf_init);
                        cur_p.elf_init_addr = cur_p.elf_init_addr.add(dp.elf_init_addr);
                        cur_p.ram_init_val = cur_p.ram_init_val.add(dp.ram_init_val);
                        cur_p.is_extra_ram = cur_p.is_extra_ram.add(dp.is_extra_ram);
                        cur_p.is_ram_step = cur_p.is_ram_step.add(dp.is_ram_step);
                        cur_p.pub_in_active = cur_p.pub_in_active.add(dp.pub_in_active);
                        cur_p.pub_in_fp = cur_p.pub_in_fp.add(dp.pub_in_fp);
                        cur_p.pub_out_active = cur_p.pub_out_active.add(dp.pub_out_active);
                        cur_p.pub_out_fp = cur_p.pub_out_fp.add(dp.pub_out_fp);
                    }
                }
            }
            ys
        };

        let mut ys = if half >= 64 {
            let chunk = (half + n_threads - 1) / n_threads;
            let parts: Vec<[EF; 10]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let st = t * chunk;
                    let en = (st + chunk).min(half);
                    if st >= en {
                        continue;
                    }
                    let er = &eval_range;
                    hs.push(s.spawn(move || er(st, en)));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut acc = [EF::ZERO; 10];
            for p in parts {
                for t in 0..n_eval_pts {
                    acc[t] = acc[t].add(p[t]);
                }
            }
            acc
        } else {
            eval_range(0, half)
        };

        if is_zk {
            for t in 0..n_eval_pts {
                let tf = EF::from_base(F(t as u64));
                let mut g_cur = libra_prefix;
                let mut pw = tf;
                for d in 1..=deg_zc {
                    g_cur = g_cur.add(libra_zc[1 + round * deg_zc + (d - 1)].mul(pw));
                    pw = pw.mul(tf);
                }
                let libra_tot = g_cur.scale(mult_rem).add(suffix_libra);
                ys[t] = ys[t].add(rho_zc.mul(libra_tot));
            }
        }

        let ri = if deg_zc == DEG_ZC_BOOT {
            let mut coeffs = interp_deg9(&ys);
            if defect == ProofDefect::ZcRound && round == 0 {
                coeffs[0] = coeffs[0].add(EF::ONE);
            }
            let send9 = [
                coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5],
                coeffs[6], coeffs[7], coeffs[8], coeffs[9],
            ];
            zc_sc[round] = send9[0..8].try_into().unwrap();
            zc_sc_deg9_hi.as_mut().unwrap()[round] = send9[8];
            tr.absorb_efs(&send9);
            let mut c1 = zc_claim.sub(send9[0].add(send9[0]));
            for i in 1..9 {
                c1 = c1.sub(send9[i]);
            }
            let full_c = [
                send9[0], c1, send9[1], send9[2], send9[3], send9[4],
                send9[5], send9[6], send9[7], send9[8],
            ];
            let r_chal = tr.squeeze_ef();
            zc_claim = eval_poly_ef(&full_c, r_chal);
            r_chal
        } else {
            let ys9: [EF; 9] = ys[0..9].try_into().unwrap();
            let mut coeffs = interp_deg8(&ys9);
            if defect == ProofDefect::ZcRound && round == 0 {
                coeffs[0] = coeffs[0].add(EF::ONE);
            }
            let send = [
                coeffs[0], coeffs[2], coeffs[3], coeffs[4],
                coeffs[5], coeffs[6], coeffs[7], coeffs[8],
            ];
            zc_sc[round] = send;
            tr.absorb_efs(&send);
            let mut c1 = zc_claim.sub(send[0].add(send[0]));
            for i in 1..8 {
                c1 = c1.sub(send[i]);
            }
            let full_c = [send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7]];
            let r_chal = tr.squeeze_ef();
            zc_claim = eval_poly_ef(&full_c, r_chal);
            r_chal
        };
        r_zc[round] = ri;

        if is_zk {
            let mut pw = ri;
            for d in 1..=deg_zc {
                libra_prefix = libra_prefix.add(libra_zc[1 + round * deg_zc + (d - 1)].mul(pw));
                pw = pw.mul(ri);
            }
        }

        let mut net = Vec::with_capacity(half);
        let mut nel = Vec::with_capacity(half);
        let mut nc = Vec::with_capacity(half);
        let mut nn = Vec::with_capacity(half);
        let mut np = Vec::with_capacity(half);
        let mut ne = Vec::with_capacity(if use_rt_elf { half } else { 0 });
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            net.push(eq_tau_cur[i0].add(ri.mul(eq_tau_cur[i1].sub(eq_tau_cur[i0]))));
            nel.push(eq_lu_cur[i0].add(ri.mul(eq_lu_cur[i1].sub(eq_lu_cur[i0]))));
            nc.push(std::array::from_fn(|j| {
                cols_cur[i0][j].add(ri.mul(cols_cur[i1][j].sub(cols_cur[i0][j])))
            }));
            nn.push(std::array::from_fn(|j| {
                next_cur[i0][j].add(ri.mul(next_cur[i1][j].sub(next_cur[i0][j])))
            }));
            if use_rt_elf {
                ne.push(std::array::from_fn(|j| {
                    elf_cur[i0][j].add(ri.mul(elf_cur[i1][j].sub(elf_cur[i0][j])))
                }));
            }
            let p0 = &pub_cur[i0];
            let p1 = &pub_cur[i1];
            np.push(PubRowEval {
                rom_active: p0.rom_active.add(ri.mul(p1.rom_active.sub(p0.rom_active))),
                rom_fp: p0.rom_fp.add(ri.mul(p1.rom_fp.sub(p0.rom_fp))),
                is_elf_init: p0.is_elf_init.add(ri.mul(p1.is_elf_init.sub(p0.is_elf_init))),
                elf_init_addr: p0.elf_init_addr.add(ri.mul(p1.elf_init_addr.sub(p0.elf_init_addr))),
                ram_init_val: p0.ram_init_val.add(ri.mul(p1.ram_init_val.sub(p0.ram_init_val))),
                is_extra_ram: p0.is_extra_ram.add(ri.mul(p1.is_extra_ram.sub(p0.is_extra_ram))),
                is_ram_step: p0.is_ram_step.add(ri.mul(p1.is_ram_step.sub(p0.is_ram_step))),
                pub_in_active: p0.pub_in_active.add(ri.mul(p1.pub_in_active.sub(p0.pub_in_active))),
                pub_in_fp: p0.pub_in_fp.add(ri.mul(p1.pub_in_fp.sub(p0.pub_in_fp))),
                pub_out_active: p0.pub_out_active.add(ri.mul(p1.pub_out_active.sub(p0.pub_out_active))),
                pub_out_fp: p0.pub_out_fp.add(ri.mul(p1.pub_out_fp.sub(p0.pub_out_fp))),
            });
        }
        eq_tau_cur = net;
        eq_lu_cur = nel;
        cols_cur = nc;
        next_cur = nn;
        pub_cur = np;
        if use_rt_elf {
            elf_cur = ne;
        }
    }

    let mut col_eval = cols_cur[0];
    if defect == ProofDefect::AirCol {
        col_eval[0] = col_eval[0].add(EF::ONE);
    }
    let next_full = next_cur[0];
    let next_eval = [next_full[0], next_full[1], next_full[16], next_full[17]];
    let next_eval_boot_hi = if use_boot_hash {
        let mut bhi = [EF::ZERO; 14];
        bhi.copy_from_slice(&next_full[2..16]);
        Some(bhi)
    } else {
        None
    };
    let v_g_zc = if is_zk { eval_libra_zc(&libra_zc, &r_zc, deg_zc) } else { EF::ZERO };
    let elf_eval = if use_rt_elf { Some(elf_cur[0]) } else { None };
    let mut all_out = Vec::with_capacity(N_COLS + n_next + 1 + if use_rt_elf { N_ELF_COLS } else { 0 });
    all_out.extend_from_slice(&col_eval);
    if use_boot_hash {
        all_out.extend_from_slice(&next_full);
    } else {
        all_out.extend_from_slice(&next_eval);
    }
    if is_zk {
        all_out.push(v_g_zc);
    }
    if let Some(ref ee) = elf_eval {
        all_out.extend_from_slice(ee);
    }
    tr.absorb_efs(&all_out);

    // 6. Deg-2 Outer Shift Sumcheck
    if is_zk {
        tr.absorb_ef(h_sh);
    }
    let beta_sh = tr.squeeze_ef();
    let rho_sh = if is_zk { tr.squeeze_ef() } else { EF::ZERO };

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    if use_boot_hash {
        for j in 0..N_NEXT_BOOT {
            sh_target = sh_target.add(bp.mul(next_full[j]));
            bp = bp.mul(beta_sh);
        }
    } else {
        for j in 0..N_NEXT {
            sh_target = sh_target.add(bp.mul(next_eval[j]));
            bp = bp.mul(beta_sh);
        }
    }
    let mut sh_claim = if is_zk {
        sh_target.add(rho_sh.mul(h_sh))
    } else {
        sh_target
    };

    let mut shift_t = build_shift_t_table(&r_zc);
    let mut sigma_cur: Vec<EF> = (0..n_rows)
        .map(|r| {
            let mut acc = EF::ZERO;
            let mut bpow = EF::ONE;
            if use_boot_hash {
                for j in 0..N_NEXT_BOOT {
                    acc = acc.add(bpow.scale(trace[r][NEXT_COLS_BOOT[j]]));
                    bpow = bpow.mul(beta_sh);
                }
            } else {
                for j in 0..N_NEXT {
                    acc = acc.add(bpow.scale(trace[r][NEXT_COLS[j]]));
                    bpow = bpow.mul(beta_sh);
                }
            }
            acc
        })
        .collect();

    let mut r_sh = vec![EF::ZERO; log_rows];
    let mut sh_sc = vec![[EF::ZERO; 2]; log_rows];
    let mut lsh_pref = if is_zk { libra_sh[0] } else { EF::ZERO };
    let mut lsh_rem = vec![EF::ZERO; log_rows];
    if is_zk {
        for i in 0..log_rows {
            lsh_rem[i] = libra_sh[1 + 2 * i].add(libra_sh[1 + 2 * i + 1]);
        }
    }
    for round in 0..log_rows {
        let half = 1usize << (log_rows - 1 - round);
        let rem_bits = log_rows - 1 - round;
        let mut suf = EF::ZERO;
        if is_zk && rem_bits > 0 {
            let sc = F(1u64 << (rem_bits - 1));
            for j in (round + 1)..log_rows {
                suf = suf.add(lsh_rem[j].scale(sc));
            }
        }
        let mult_rem = F(1u64 << rem_bits);

        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            let t0 = shift_t[i0];
            let t1 = shift_t[i1];
            let s0 = sigma_cur[i0];
            let s1 = sigma_cur[i1];
            y0 = y0.add(t0.mul(s0));
            y1 = y1.add(t1.mul(s1));
            y2 = y2.add(t1.add(t1).sub(t0).mul(s1.add(s1).sub(s0)));
        }
        if is_zk {
            let b1 = libra_sh[1 + 2 * round];
            let b2 = libra_sh[1 + 2 * round + 1];
            for (t, y_slot) in [&mut y0, &mut y1, &mut y2].into_iter().enumerate() {
                let tf = EF::from_base(F(t as u64));
                let g_v = lsh_pref.add(b1.mul(tf)).add(b2.mul(tf.square()));
                *y_slot = y_slot.add(rho_sh.mul(g_v.scale(mult_rem).add(suf)));
            }
        }

        let mut coeffs = interp_deg2(y0, y1, y2);
        if defect == ProofDefect::ShRound && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        let send = [coeffs[0], coeffs[2]];
        sh_sc[round] = send;
        tr.absorb_efs(&send);

        let c1 = sh_claim.sub(send[0].add(send[0])).sub(send[1]);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[send[0], c1, send[1]], ri);
        if is_zk {
            let b1 = libra_sh[1 + 2 * round];
            let b2 = libra_sh[1 + 2 * round + 1];
            lsh_pref = lsh_pref.add(b1.mul(ri)).add(b2.mul(ri.square()));
        }

        let mut nt = Vec::with_capacity(half);
        let mut ns = Vec::with_capacity(half);
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            nt.push(shift_t[i0].add(ri.mul(shift_t[i1].sub(shift_t[i0]))));
            ns.push(sigma_cur[i0].add(ri.mul(sigma_cur[i1].sub(sigma_cur[i0]))));
        }
        shift_t = nt;
        sigma_cur = ns;
    }

    let sigma_shift = sigma_cur[0];
    let v_g_sh = if is_zk { eval_libra_sh(&libra_sh, &r_sh) } else { EF::ZERO };
    let eq_rsh = build_eq_table(&r_sh);
    let sigma_shift_elf = if let Some(ref eb) = elf_bundle {
        let mut acc = EF::ZERO;
        for r in 0..n_rows {
            let row_v = EF::from_base(eb.0[r][0]).add(beta_sh.scale(eb.0[r][1]));
            acc = acc.add(eq_rsh[r].mul(row_v));
        }
        Some(acc)
    } else {
        None
    };
    if let Some(sse) = sigma_shift_elf {
        tr.absorb_efs(&[sigma_shift, v_g_sh, sse]);
    } else if is_zk {
        tr.absorb_efs(&[sigma_shift, v_g_sh]);
    } else {
        tr.absorb_ef(sigma_shift);
    }

    // 7. Initial WHIR claim + full weight table w_cur[0..2^m0] (including ALL Libra GKR layers!)
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_elf = if use_rt_elf { Some(tr.squeeze_ef()) } else { None };

    let mut col_g = [EF::ONE; N_COLS];
    for c in 1..N_COLS {
        col_g[c] = col_g[c - 1].mul(gamma_col);
    }
    let mut sigma_loc = EF::ZERO;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(col_g[c].mul(col_eval[c]));
    }

    let mut whir_claim = sigma_loc.add(eta.mul(sigma_shift));
    if is_zk {
        let mut ep = eta.square();
        whir_claim = whir_claim.add(ep.mul(h_zc));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(v_g_zc));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(h_sh));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(v_g_sh));
        for k in 0..gkr_layers {
            ep = ep.mul(eta);
            whir_claim = whir_claim.add(ep.mul(gkr_out.h_masks[k]));
            ep = ep.mul(eta);
            whir_claim = whir_claim.add(ep.mul(gkr_out.v_masks[k]));
        }
    }
    if let (Some(be), Some(ref ee), Some(sse)) = (beta_elf, &elf_eval, sigma_shift_elf) {
        let mut sigma_loc_elf = EF::ZERO;
        for j in 0..N_ELF_COLS {
            sigma_loc_elf = sigma_loc_elf.add(col_g[ELF_COL_MAP[j]].mul(ee[j]));
        }
        whir_claim = whir_claim.add(be.mul(sigma_loc_elf.add(eta.mul(sse))));
    }

    let eq_rzc = build_eq_table(&r_zc);
    let mut col_b = [EF::ZERO; N_COLS];
    let mut bpow = EF::ONE;
    if use_boot_hash {
        for j in 0..N_NEXT_BOOT {
            col_b[NEXT_COLS_BOOT[j]] = bpow;
            bpow = bpow.mul(beta_sh);
        }
    } else {
        for j in 0..N_NEXT {
            col_b[NEXT_COLS[j]] = bpow;
            bpow = bpow.mul(beta_sh);
        }
    }

    let mut w_cur = vec![EF::ZERO; 1usize << m0];
    if use_boot_hash && !is_zk {
        for r in 0..n_rows {
            let er = eq_rzc[r];
            let es = eq_rsh[r].mul(eta);
            for c in 0..N_COLS {
                let idx = (r << LOG_COLS) | c;
                w_cur[idx] = er.mul(col_g[c]).add(es.mul(col_b[c]));
            }
        }
    } else if use_rt_elf || profile.use_factored_libra() {
        for r in 0..n_rows {
            let er = eq_rzc[r];
            let es = eq_rsh[r].mul(eta);
            for c in 0..N_COLS {
                let idx = (r << (LOG_COLS + 1)) | (c << 1);
                w_cur[idx] = er.mul(col_g[c]).add(es.mul(col_b[c]));
            }
        }
    } else {
        for r in 0..n_rows {
            let er = eq_rzc[r];
            let es = eq_rsh[r].mul(eta);
            for c in 0..N_COLS {
                let idx = (c << (log_rows + 1)) | (r << 1);
                w_cur[idx] = er.mul(col_g[c]).add(es.mul(col_b[c]));
            }
        }
    }

    if is_zk {
        let root_is_4 = profile.gkr4_root_is_4();
        if profile.use_factored_libra() {
            let mut set_444_w = |blk: usize, loc: usize, d: usize, w_ef: EF| {
                let base = 1 | (d << 7) | (loc << 11) | (blk << 15);
                w_cur[base] = w_ef;
                w_cur[base | 2] = w_ef.mul(EF::U);
                w_cur[base | 4] = w_ef.mul(EF::U2);
            };
            let n_rows_f = F(n_rows as u64);
            let half_rows_f = F((n_rows / 2) as u64);
            let mut w_h = eta.square();
            let mut w_v = w_h.mul(eta);

            // blk 0: ZC
            set_444_w(0, 0, 0, w_h.scale(n_rows_f).add(w_v));
            for (loc, &ri) in r_zc.iter().enumerate() {
                let mut rp = ri;
                for d in 1..=deg_zc {
                    set_444_w(0, loc, d, w_h.scale(half_rows_f).add(w_v.mul(rp)));
                    rp = rp.mul(ri);
                }
            }
            // blk 1: SH
            w_h = w_v.mul(eta);
            w_v = w_h.mul(eta);
            set_444_w(1, 0, 0, w_h.scale(n_rows_f).add(w_v));
            for (loc, &ri) in r_sh.iter().enumerate() {
                set_444_w(1, loc, 1, w_h.scale(half_rows_f).add(w_v.mul(ri)));
                set_444_w(1, loc, 2, w_h.scale(half_rows_f).add(w_v.mul(ri.square())));
            }
            // blk 2..=8: GKR4 layers 1..=7 (+ blk 9 negative handoff weights for layers 2..=7 when mask_children)
            for k in 1..=gkr_layers {
                let layer_idx = k - 1;
                let n_vars = gkr4_layer_n_vars(k, root_is_4);
                let blk = 2 + layer_idx;
                let mask_r0 = mask_children && k < gkr_layers;
                let n_scale = F(1u64 << n_vars);
                let h_scale = F(1u64 << (n_vars - 1));
                w_h = w_v.mul(eta);
                w_v = w_h.mul(eta);
                set_444_w(blk, 0, 0, w_h.scale(n_scale).add(w_v));
                for (loc, &ri) in gkr_out.r_scs[layer_idx].iter().enumerate() {
                    let deg_loc = if loc == 0 && mask_r0 { GKR4_DEG_MASKED_R0 } else { GKR4_DEG };
                    let mut rp = ri;
                    for d in 1..=deg_loc {
                        set_444_w(blk, loc, d, w_h.scale(h_scale).add(w_v.mul(rp)));
                        rp = rp.mul(ri);
                    }
                }
                if mask_children && layer_idx >= 1 {
                    let prev = layer_idx - 1;
                    let r0_prev = gkr_out.r_scs[prev][0];
                    let delta_prev = r0_prev.mul(EF::ONE.sub(r0_prev));
                    let s0 = gkr_out.layer_traces[prev].s0;
                    let s1 = gkr_out.layer_traces[prev].s1;
                    let om0 = EF::ONE.sub(s0);
                    let om1 = EF::ONE.sub(s1);
                    let wj = [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)];
                    let lam_cur = gkr_out.lambdas[layer_idx];
                    let neg_wh_delta = w_h.mul(delta_prev).neg();
                    for j in 0..4 {
                        set_444_w(9, prev, 2 * j, neg_wh_delta.mul(wj[j]));
                        set_444_w(9, prev, 2 * j + 1, neg_wh_delta.mul(wj[j]).mul(lam_cur));
                    }
                }
            }
        } else {
            let mut set_slot_w = |slot: usize, w_ef: EF| {
                let base = 1 | (slot << (m0 - LIBRA_LOG_SLOTS));
                w_cur[base] = w_ef;
                w_cur[base | 2] = w_ef.mul(EF::U);
                w_cur[base | 4] = w_ef.mul(EF::U2);
            };

            let n_rows_f = F(n_rows as u64);
            let half_rows_f = F((n_rows / 2) as u64);
            let mut slot = 0usize;
            let mut w_h = eta.square();
            let mut w_v = w_h.mul(eta);

            // ZC Libra weights
            set_slot_w(slot, w_h.scale(n_rows_f).add(w_v));
            slot += 1;
            for i in 0..log_rows {
                let mut rp = r_zc[i];
                for _d in 1..=deg_zc {
                    set_slot_w(slot, w_h.scale(half_rows_f).add(w_v.mul(rp)));
                    rp = rp.mul(r_zc[i]);
                    slot += 1;
                }
            }
            // SH Libra weights
            w_h = w_v.mul(eta);
            w_v = w_h.mul(eta);
            set_slot_w(slot, w_h.scale(n_rows_f).add(w_v));
            slot += 1;
            for i in 0..log_rows {
                let r1 = r_sh[i];
                let r2 = r1.square();
                set_slot_w(slot, w_h.scale(half_rows_f).add(w_v.mul(r1)));
                set_slot_w(slot + 1, w_h.scale(half_rows_f).add(w_v.mul(r2)));
                slot += 2;
            }
            // GKR4 Libra weights
            for k in 1..=gkr_layers {
                let n_vars = 2 * k - 1;
                let n_scale = F(1u64 << n_vars);
                let h_scale = F(1u64 << (n_vars - 1));
                w_h = w_v.mul(eta);
                w_v = w_h.mul(eta);
                set_slot_w(slot, w_h.scale(n_scale).add(w_v));
                slot += 1;
                for &ri in &gkr_out.r_scs[k - 1] {
                    let mut rp = ri;
                    for _d in 1..=GKR4_DEG {
                        set_slot_w(slot, w_h.scale(h_scale).add(w_v.mul(rp)));
                        rp = rp.mul(ri);
                        slot += 1;
                    }
                }
            }
            debug_assert_eq!(slot, profile.n_libra_total());
        }
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();
    if let (Some(be), Some(ref eb)) = (beta_elf, &elf_bundle) {
        let f_elf_evals = &eb.1;
        for r in 0..n_rows {
            for c_elf in 0..N_ELF_COLS {
                let idx_f0 = (r << (LOG_COLS + 1)) | (ELF_COL_MAP[c_elf] << 1);
                let idx_elf = (r << LOG_ELF_COLS) | c_elf;
                f_cur[idx_f0] = f_cur[idx_f0].add(be.scale(f_elf_evals[idx_elf]));
            }
        }
    }
    if defect == ProofDefect::None {
        let mut ip_chk = EF::ZERO;
        for i in 0..f_cur.len() {
            ip_chk = ip_chk.add(f_cur[i].mul(w_cur[i]));
        }
        debug_assert_eq!(ip_chk, whir_claim, "initial WHIR <f_cur, w_cur> != whir_claim!");
    }

    // 8. Parametric Multi-Round WHIR (`2` rounds for L0a, `3` rounds for L0b / L0b-lb6!)
    let mut round_sc: Vec<Vec<[EF; 2]>> = Vec::with_capacity(n_rounds);
    let mut round_fold_pow: Vec<u64> = Vec::with_capacity(n_rounds);
    let mut mid_roots: Vec<Digest5> = Vec::with_capacity(n_rounds - 1);
    let mut mid_caps: Vec<Vec<Digest5>> = Vec::with_capacity(if cap_d3 > 0 { n_rounds - 1 } else { 0 });
    let mut mid_ood_y: Vec<EF> = Vec::with_capacity((n_rounds - 1) * profile.n_ood);
    let mut round_query_pow: Vec<u64> = Vec::with_capacity(n_rounds);
    let mut tree0_openings: Vec<Tree0Opening> = Vec::new();
    let mut tree_elf_openings: Vec<TreeElfOpening> = Vec::new();
    let mut tree_ef_openings: Vec<Vec<TreeEfOpening>> = Vec::with_capacity(n_rounds - 1);

    let mut cur_tree0 = Some(tree0);
    let mut cur_tree_ef: Option<Merkle3Tree> = None;
    let mut cur_f_ef_mono: Option<Vec<EF>> = None;

    for i in 0..n_rounds {
        let g = geoms[i];
        let mut r_sc = Vec::with_capacity(g.k);
        let mut alphas_i = Vec::with_capacity(g.k);
        let mut fp_nonce = 0u64;

        for s in 0..g.k {
            // 1 fold PoW per WHIR round at s == 0 (before squeezing alpha_{i,0}!)
            let pow_bits = if s == 0 { cfg.fold_pow[i] } else { 0 };
            let (send, nonce, a) = run_fold_sc_step(
                &mut f_cur,
                &mut w_cur,
                &mut whir_claim,
                &mut tr,
                pow_bits,
                defect == ProofDefect::PowFold && i == 0 && s == 0,
            );
            r_sc.push(send);
            if s == 0 {
                fp_nonce = nonce;
            }
            alphas_i.push(a);
        }
        round_sc.push(r_sc);
        round_fold_pow.push(fp_nonce);

        let coset_i = whir_coset_shift(profile, i);
        let u_shift_i = coset_i.pow(1u64 << g.k);
        if !g.is_final {
            let g_next = geoms[i + 1];
            let coset_next = whir_coset_shift(profile, i + 1);
            let mut f_next_mono = f_cur.clone();
            evals_to_monomials_ef(&mut f_next_mono, g.m_next);
            let next_tree = build_tree_ef_3ary(
                &f_next_mono,
                (i + 1) as u8,
                g_next.m,
                g_next.ell,
                g_next.k,
                g_next.merkle3_depth,
                &seed32,
                coset_next,
            );
            let rt_next = next_tree.root();
            mid_roots.push(rt_next);
            if cap_d3 > 0 {
                mid_caps.push(extract_merkle3_cap(&next_tree, cap_d3));
            }
            tr.absorb_digest(&rt_next);

            let n_ood = profile.n_ood;
            let mut round_ood_pts: Vec<Vec<EF>> = Vec::with_capacity(n_ood);
            let mut round_ood_ys: Vec<EF> = Vec::with_capacity(n_ood);
            for _ in 0..n_ood {
                let ood_z = tr.squeeze_ef();
                round_ood_pts.push(pow_vec_ef(ood_z, g.m_next));
            }
            for o in 0..n_ood {
                let mut ood_y = eval_mono_mle(&f_next_mono, &round_ood_pts[o]);
                if defect == ProofDefect::OodVal && i == 0 && o == 0 {
                    ood_y = ood_y.add(EF::ONE);
                }
                mid_ood_y.push(ood_y);
                round_ood_ys.push(ood_y);
            }
            tr.absorb_efs(&round_ood_ys);

            let q_pow = if cfg.query_pow[i] > 0 {
                if defect == ProofDefect::PowQuery && i == 0 {
                    let mut bad = 0u64;
                    loop {
                        let mut chk = tr.clone();
                        if !chk.check_pow(cfg.query_pow[i], bad) {
                            tr.advance_pow_unchecked(bad);
                            break bad;
                        }
                        bad += 1;
                    }
                } else {
                    tr.grind_pow(cfg.query_pow[i])
                }
            } else {
                0
            };
            round_query_pow.push(q_pow);

            let q_idx = tr.squeeze_indices_raw(g.q, g.tree_h);
            let gamma_i = tr.squeeze_ef();

            let w_th = F::two_adic_generator(g.tree_h);
            let mut folded_vals = Vec::with_capacity(g.q);

            if i == 0 {
                let tw0 = precompute_twiddles(g.m);
                let t0 = cur_tree0.take().unwrap();
                let mut eb_take = elf_bundle.take();
                let tw_elf = if use_rt_elf {
                    Some(precompute_twiddles(profile.m_elf()))
                } else {
                    None
                };
                let scale_elf = beta_elf.map(|be| {
                    be.mul(EF::ONE.sub(alphas_i[0]))
                        .mul(EF::ONE.sub(alphas_i[2]))
                        .mul(EF::ONE.sub(alphas_i[3]))
                        .mul(EF::ONE.sub(alphas_i[4]))
                });

                for (qi, &leaf_idx) in q_idx.iter().enumerate() {
                    let (mut vals, salt) = open_tree0_leaf(&f0_mono, g.m, g.ell, g.k, &seed32, leaf_idx, &tw0, coset_i);
                    let mut sibs = open_merkle3_to_cap(&t0, leaf_idx, cap_d3);
                    let (mut fv, _) = fold_leaf_base_traced_coset(&vals, leaf_idx, g.log_n, &alphas_i, coset_i);

                    if let (Some(ref eb), Some(ref twe), Some(se)) = (&eb_take, &tw_elf, scale_elf) {
                        let m_elf = profile.m_elf();
                        let k_elf = profile.k_elf();
                        let log_n_elf = profile.log_n_elf();
                        let elf_vals = open_elf_tree_leaf(&eb.2, m_elf, profile.lb0, k_elf, leaf_idx, twe);
                        let elf_sibs = open_merkle3_to_cap(&eb.3, leaf_idx, cap_d3);
                        let elf_alphas: Vec<EF> = if k_elf == 1 {
                            vec![alphas_i[1]]
                        } else {
                            debug_assert_eq!(k_elf, 2);
                            vec![alphas_i[1], alphas_i[5]]
                        };
                        let (fv_elf, _) = fold_leaf_base_traced(&elf_vals, leaf_idx, log_n_elf, &elf_alphas);
                        fv = fv.add(se.mul(fv_elf));
                        tree_elf_openings.push(TreeElfOpening { leaf: elf_vals, sibs: elf_sibs });
                    }
                    if defect == ProofDefect::None {
                        let u_j = u_shift_i.mul(w_th.pow(leaf_idx as u64));
                        debug_assert_eq!(
                            fv,
                            eval_poly_at_base(&f_next_mono, u_j),
                            "Round 0 folded leaf mismatch at query {} (idx={})",
                            qi,
                            leaf_idx
                        );
                    }
                    if defect == ProofDefect::MerkleLeaf0 && qi == 0 {
                        vals[0] = vals[0].add(F::ONE);
                    }
                    if defect == ProofDefect::MerkleSibling0 && qi == 0 {
                        let s_idx = 5.min(sibs.len() - 1);
                        sibs[s_idx][1][0] = sibs[s_idx][1][0].add(F::ONE);
                    }
                    folded_vals.push(fv);
                    tree0_openings.push(Tree0Opening { leaf: vals, salt, sibs });
                }
                drop(eb_take.take());
                // t0 & tree_elf dropped here!
            } else {
                let tw_i = precompute_twiddles(g.m);
                let ti = cur_tree_ef.take().unwrap();
                let fm = cur_f_ef_mono.take().unwrap();
                let mut ops = Vec::with_capacity(g.q);
                for &leaf_idx in &q_idx {
                    let (vals, salt) = open_tree_ef_leaf(&fm, i as u8, g.m, g.ell, g.k, &seed32, leaf_idx, &tw_i, coset_i);
                    let sibs = open_merkle3_to_cap(&ti, leaf_idx, cap_d3);
                    let (fv, _) = fold_leaf_ef_traced_coset(&vals, leaf_idx, g.log_n, &alphas_i, coset_i);
                    folded_vals.push(fv);
                    ops.push(TreeEfOpening { leaf: vals, salt, sibs });
                }
                tree_ef_openings.push(ops);
                // ti & fm dropped here!
            }

            // Add OOD + query constraints to w_cur and whir_claim
            let mut gpow = gamma_i;
            for o in 0..n_ood {
                let eq_ood = build_eq_table(&round_ood_pts[o]);
                for idx_m in 0..(1 << g.m_next) {
                    w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_ood[idx_m]));
                }
                whir_claim = whir_claim.add(gpow.mul(round_ood_ys[o]));
                gpow = gpow.mul(gamma_i);
            }

            for (j, &leaf_idx) in q_idx.iter().enumerate() {
                let u_j = u_shift_i.mul(w_th.pow(leaf_idx as u64));
                let eq_u = build_eq_table(&pow_vec_base(u_j, g.m_next));
                for idx_m in 0..(1 << g.m_next) {
                    w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_u[idx_m]));
                }
                whir_claim = whir_claim.add(gpow.mul(folded_vals[j]));
                gpow = gpow.mul(gamma_i);
            }

            cur_tree_ef = Some(next_tree);
            cur_f_ef_mono = Some(f_next_mono);
        } else {
            // Final round!
            let mut a_final = f_cur.clone();
            evals_to_monomials_ef(&mut a_final, profile.m_final());
            tr.absorb_efs(&a_final);

            let fin_batch_t2 = matches!(
                profile,
                InnerProfile::L0B_M20_LB7
                    | InnerProfile::L0B_M20_LB9
                    | InnerProfile::L0B_M20_LB9_2R
                    | InnerProfile::L0B_M20_LB10_2R
                    | InnerProfile::L0B_1TREE_LB9_2R
                    | InnerProfile::L0B_1TREE_LB10_2R
                    | InnerProfile::L0B_1TREE_P2
                    | InnerProfile::L0B_M19_ZK_P2
                    | InnerProfile::L0B_CHUNK_P2
            );
            let (fin_sc, q_pow, ops) = if fin_batch_t2 {
                // `fin_sc`-batched Tree-2 verification (`> 188 b` SZ soundness):
                // derive `q_idx` & `gamma_fin` right after `a_final`, batch all `Q_last` Tree-2 folded values
                // into `(w_cur, whir_claim)` BEFORE `fin_sc` so verifier needs ONLY `Q_last` `eq_u` evals!
                let q_pow = if cfg.query_pow[i] > 0 { tr.grind_pow(cfg.query_pow[i]) } else { 0 };
                let q_idx = tr.squeeze_indices_raw(g.q, g.tree_h);
                let gamma_fin = tr.squeeze_ef();

                let w_th = F::two_adic_generator(g.tree_h);
                let tw_i = precompute_twiddles(g.m);
                let ti = cur_tree_ef.take().unwrap();
                let fm = cur_f_ef_mono.take().unwrap();
                let mut ops = Vec::with_capacity(g.q);
                let mut gpow = gamma_fin;
                for (qi, &leaf_idx) in q_idx.iter().enumerate() {
                    let (vals, salt) = open_tree_ef_leaf(&fm, i as u8, g.m, g.ell, g.k, &seed32, leaf_idx, &tw_i, coset_i);
                    let mut sibs = open_merkle3_to_cap(&ti, leaf_idx, cap_d3);
                    if defect == ProofDefect::MerkleSiblingLast && qi == 0 {
                        let s_idx = 7.min(sibs.len() - 1);
                        sibs[s_idx][0][2] = sibs[s_idx][0][2].add(F::ONE);
                    }
                    let (fv, _) = fold_leaf_ef_traced_coset(&vals, leaf_idx, g.log_n, &alphas_i, coset_i);
                    let u_j = u_shift_i.mul(w_th.pow(leaf_idx as u64));
                    let eq_u = build_eq_table(&pow_vec_base(u_j, profile.m_final()));
                    for idx_m in 0..(1 << profile.m_final()) {
                        w_cur[idx_m] = w_cur[idx_m].add(gpow.mul(eq_u[idx_m]));
                    }
                    whir_claim = whir_claim.add(gpow.mul(fv));
                    gpow = gpow.mul(gamma_fin);
                    ops.push(TreeEfOpening { leaf: vals, salt, sibs });
                }

                let mut fin_sc = Vec::with_capacity(profile.m_final());
                for _ in 0..profile.m_final() {
                    let (send, _, _) =
                        run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, 0, false);
                    fin_sc.push(send);
                }
                (fin_sc, q_pow, ops)
            } else {
                let mut fin_sc = Vec::with_capacity(profile.m_final());
                for _ in 0..profile.m_final() {
                    let (send, _, _) =
                        run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, 0, false);
                    fin_sc.push(send);
                }

                let q_pow = if cfg.query_pow[i] > 0 { tr.grind_pow(cfg.query_pow[i]) } else { 0 };
                let q_idx = tr.squeeze_indices_raw(g.q, g.tree_h);

                let tw_i = precompute_twiddles(g.m);
                let ti = cur_tree_ef.take().unwrap();
                let fm = cur_f_ef_mono.take().unwrap();
                let mut ops = Vec::with_capacity(g.q);
                for (qi, &leaf_idx) in q_idx.iter().enumerate() {
                    let (vals, salt) = open_tree_ef_leaf(&fm, i as u8, g.m, g.ell, g.k, &seed32, leaf_idx, &tw_i, coset_i);
                    let mut sibs = open_merkle3_to_cap(&ti, leaf_idx, cap_d3);
                    if defect == ProofDefect::MerkleSiblingLast && qi == 0 {
                        let s_idx = 7.min(sibs.len() - 1);
                        sibs[s_idx][0][2] = sibs[s_idx][0][2].add(F::ONE);
                    }
                    ops.push(TreeEfOpening { leaf: vals, salt, sibs });
                }
                (fin_sc, q_pow, ops)
            };
            round_query_pow.push(q_pow);
            tree_ef_openings.push(ops);

            return InnerRv32Proof {
                profile_id: profile_to_id(profile),
                cap_d3: cap_d3 as u8,
                use_rt_elf,
                fold_pow_bits: cfg.fold_pow.clone(),
                query_pow_bits: cfg.query_pow.clone(),
                rt0_in,
                rt_elf,
                elf_max_addr,
                n_elf_init,
                cap0,
                cap_elf,
                mid_caps,
                gkr4,
                h_zc,
                zc_sc,
                zc_sc_deg9_hi,
                col_eval,
                next_eval,
                next_eval_boot_hi,
                v_g_zc,
                elf_eval,
                h_sh,
                sh_sc,
                sigma_shift,
                v_g_sh,
                sigma_shift_elf,
                round_sc,
                round_fold_pow,
                mid_roots,
                mid_ood_y,
                round_query_pow,
                a_final,
                fin_sc,
                tree0_openings,
                tree_elf_openings,
                tree_ef_openings,
            };
        }
    }
    unreachable!()
}

// ===================================================================== Independent Native Verifier + Trace Recorder

pub fn verify_inner_rv32(
    proof: &InnerRv32Proof,
    stmt: &PublicStatement,
    cfg: &InnerWhirConfig,
) -> Result<InnerVerificationTrace, String> {
    let profile = cfg.profile;
    if stmt.profile != profile {
        return Err(format!("stmt profile '{}' != cfg profile '{}'", stmt.profile.name, profile.name));
    }
    if cfg.use_rt_elf != profile.use_rt_elf {
        return Err("cfg.use_rt_elf != profile.use_rt_elf".into());
    }
    if proof.profile_id != profile_to_id(profile) {
        return Err(format!("proof profile_id {} mismatch", proof.profile_id));
    }
    if proof.cap_d3 as usize != cfg.cap_d3 || proof.use_rt_elf != cfg.use_rt_elf {
        return Err("proof cap_d3 / use_rt_elf mismatch vs expected InnerWhirConfig".into());
    }
    if proof.fold_pow_bits != cfg.fold_pow || proof.query_pow_bits != cfg.query_pow {
        return Err("proof PoW config mismatch vs expected InnerWhirConfig".into());
    }

    let log_rows = profile.log_rows;
    let gkr_layers = profile.gkr4_layers();
    let geoms = profile.round_geoms();
    let n_rounds = profile.n_rounds;
    let cap_d3 = cfg.cap_d3;
    let use_rt_elf = cfg.use_rt_elf;
    let use_boot_hash = profile.use_boot_hash;
    let is_zk = profile.is_zk();
    let deg_zc = profile.deg_zc();
    let cap_len = if cap_d3 > 0 { pow3(cap_d3) } else { 0 };

    if proof.zc_sc.len() != log_rows || proof.sh_sc.len() != log_rows {
        return Err("ZC/SH sumcheck round count mismatch".into());
    }
    if use_boot_hash {
        let hi = proof
            .zc_sc_deg9_hi
            .as_ref()
            .ok_or_else(|| "missing zc_sc_deg9_hi in boot_hash proof".to_string())?;
        if hi.len() != log_rows {
            return Err("zc_sc_deg9_hi len mismatch".into());
        }
        if proof.next_eval_boot_hi.is_none() {
            return Err("missing next_eval_boot_hi in boot_hash proof".into());
        }
    }
    if proof.round_sc.len() != n_rounds
        || proof.round_fold_pow.len() != n_rounds
        || proof.round_query_pow.len() != n_rounds
        || proof.mid_roots.len() != n_rounds - 1
        || proof.mid_ood_y.len() != (n_rounds - 1) * profile.n_ood
        || proof.tree_ef_openings.len() != n_rounds - 1
        || proof.a_final.len() != profile.final_len()
        || proof.fin_sc.len() != profile.m_final()
        || proof.tree0_openings.len() != geoms[0].q
    {
        return Err("InnerRv32Proof structural length mismatch".into());
    }
    if cap_d3 > 0 {
        if proof.cap0.len() != cap_len || proof.mid_caps.len() != n_rounds - 1 {
            return Err("InnerRv32Proof cap0/mid_caps length mismatch".into());
        }
        for (i, mc) in proof.mid_caps.iter().enumerate() {
            if mc.len() != cap_len {
                return Err(format!("mid_caps[{}] len {} != {}", i, mc.len(), cap_len));
            }
        }
        if use_rt_elf && proof.cap_elf.len() != cap_len {
            return Err(format!("cap_elf len {} != {}", proof.cap_elf.len(), cap_len));
        }
    }
    if use_rt_elf && proof.tree_elf_openings.len() != geoms[0].q {
        return Err(format!(
            "tree_elf_openings len {} != {}",
            proof.tree_elf_openings.len(),
            geoms[0].q
        ));
    }

    let mut cap_root_perms: Vec<PermRecord> = Vec::new();
    let mut cap_elf_root_perm_count: usize = 0;

    // 0. Recompute & verify PROG_HASH_GL16 (either via preprocessed rt_elf + meta, in-trace boot_hash, OR legacy ELF_STREAM)
    let (elf_stream_elems, elf_stream_perms) = if use_boot_hash {
        // PROG_HASH_GL16 is proven directly inside rows 6,144..8,191 of the RV32IM execution trace!
        (Vec::new(), Vec::new())
    } else if use_rt_elf {
        let rt_e = proof.rt_elf.ok_or_else(|| "missing rt_elf in use_rt_elf proof".to_string())?;
        if cap_d3 > 0 {
            let (rt_from_cap, perms) = merkle3_root_from_cap_traced(&proof.cap_elf, cap_d3)?;
            cap_elf_root_perm_count = perms.len();
            cap_root_perms.extend(perms);
            if rt_from_cap != rt_e {
                return Err("cap_elf Merkle root != rt_elf".into());
            }
        }
        if let Some(expected_rt) = stmt.rt_elf {
            if rt_e != expected_rt {
                return Err("proof rt_elf != stmt.rt_elf".into());
            }
        }
        if proof.elf_max_addr != stmt.elf_max_addr
            || proof.n_elf_init != (stmt.elf_init.len() as u32)
        {
            return Err("proof elf_max_addr / n_elf_init mismatch against statement".into());
        }
        let (computed_prog_hash, rec) = compute_prog_hash_gl16_rt_elf_traced(
            rt_e,
            stmt.pc_init,
            proof.elf_max_addr,
            proof.n_elf_init,
        );
        if computed_prog_hash != stmt.prog_hash_gl16 {
            return Err("PROG_HASH_GL16 mismatch against compress3(rt_elf, meta, 0)".into());
        }
        (Vec::new(), vec![rec])
    } else {
        let (computed_prog_hash, elems, perms) =
            compute_prog_hash_gl16_traced(stmt.pc_init, &stmt.rom, &stmt.elf_init);
        if computed_prog_hash != stmt.prog_hash_gl16 {
            return Err("PROG_HASH_GL16 mismatch against ELF ROM/init".into());
        }
        (elems, perms)
    };

    // Critic 1 M3: bind all 3^{cap_d3} cap digests of Tree 0 via merkle3_root(cap0) == rt0_in
    if cap_d3 > 0 {
        let (rt0_from_cap, perms) = merkle3_root_from_cap_traced(&proof.cap0, cap_d3)?;
        cap_root_perms.extend(perms);
        if rt0_from_cap != proof.rt0_in {
            return Err("cap0 Merkle root != rt0_in".into());
        }
    }

    let pub_stmt = PubStmtBytes::from_statement(stmt);
    let pub_stmt_bytes = pub_stmt.to_bytes();
    let _ = PubStmtBytes::from_bytes(&pub_stmt_bytes)?;

    let mut tr = Gl16Transcript::init_with_trace(true);
    tr.absorb(&cfg.header_elems());
    tr.absorb(&pub_stmt.to_transcript_elems());
    tr.absorb_digest(&proof.rt0_in);
    if profile.use_chunk {
        let cb = stmt
            .chunk
            .as_ref()
            .ok_or_else(|| "missing ChunkBoundary for use_chunk proof".to_string())?;
        tr.absorb(&cb.to_transcript_elems());
    } else if use_boot_hash {
        tr.absorb(&[F(proof.elf_max_addr as u64), F(proof.n_elf_init as u64)]);
    }

    let mut pow_checks = Vec::with_capacity(2 * n_rounds);

    // 1. Verify 4-ary 1-Phase GKR-LogUp (Libra-masked iff is_zk; Libra §4.3 masked-children iff use_factored_libra)
    let mask_children = profile.use_factored_libra();
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let gkr4_out = verify_gkr4_logup_full(
        &proof.gkr4,
        gkr_layers,
        profile.gkr4_root_is_4(),
        is_zk,
        mask_children,
        &mut tr,
    )?;
    let r_row_lu = &gkr4_out.r_leaf[0..log_rows];
    let r_group: [EF; LOG_GROUPS] = gkr4_out.r_leaf[log_rows..log_rows + LOG_GROUPS].try_into().unwrap();

    // 2. Verify Batched Outer Zerocheck
    if is_zk {
        tr.absorb_ef(proof.h_zc);
    }
    let alpha_air = tr.squeeze_ef();
    let mut tau = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau.push(tr.squeeze_ef());
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = if is_zk { tr.squeeze_ef() } else { EF::ZERO };

    let leaf_target = gkr4_out.p_leaf.add(lambda_lu.mul(gkr4_out.q_leaf));
    let mut zc_claim = if is_zk {
        kappa.mul(leaf_target).add(rho_zc.mul(proof.h_zc))
    } else {
        kappa.mul(leaf_target)
    };
    let mut r_zc = Vec::with_capacity(log_rows);
    let mut zc_steps = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let claim_in = zc_claim;
        let send = proof.zc_sc[round];
        let full_c = if deg_zc == DEG_ZC_BOOT {
            let hi = proof.zc_sc_deg9_hi.as_ref().unwrap()[round];
            let send9 = [
                send[0], send[1], send[2], send[3], send[4], send[5], send[6], send[7], hi,
            ];
            tr.absorb_efs(&send9);
            let mut c1 = zc_claim.sub(send9[0].add(send9[0]));
            for i in 1..9 {
                c1 = c1.sub(send9[i]);
            }
            vec![
                send9[0], c1, send9[1], send9[2], send9[3], send9[4],
                send9[5], send9[6], send9[7], send9[8],
            ]
        } else {
            tr.absorb_efs(&send);
            let mut c1 = zc_claim.sub(send[0].add(send[0]));
            for i in 1..DEG_ZC {
                c1 = c1.sub(send[i]);
            }
            vec![
                send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7],
            ]
        };
        let ri = tr.squeeze_ef();
        r_zc.push(ri);
        zc_claim = eval_poly_ef(&full_c, ri);
        zc_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: full_c,
            challenge: ri,
            claim_out: zc_claim,
        });
    }

    let mut next_full = [EF::ZERO; N_NEXT_BOOT];
    next_full[0] = proof.next_eval[0];
    next_full[1] = proof.next_eval[1];
    next_full[16] = proof.next_eval[2];
    next_full[17] = proof.next_eval[3];
    if let Some(ref bhi) = proof.next_eval_boot_hi {
        next_full[2..16].copy_from_slice(bhi);
    }

    let mut all_out = Vec::with_capacity(N_COLS + profile.n_next() + 1 + if use_rt_elf { N_ELF_COLS } else { 0 });
    all_out.extend_from_slice(&proof.col_eval);
    if use_boot_hash {
        all_out.extend_from_slice(&next_full);
    } else {
        all_out.extend_from_slice(&proof.next_eval);
    }
    if is_zk {
        all_out.push(proof.v_g_zc);
    }
    if use_rt_elf {
        let ee = proof
            .elf_eval
            .as_ref()
            .ok_or_else(|| "missing elf_eval in use_rt_elf proof".to_string())?;
        all_out.extend_from_slice(ee);
    }
    tr.absorb_efs(&all_out);

    let rc = eval_row_coords_ext(&r_zc, use_boot_hash, profile.use_p2, profile.use_chunk);
    let (pub_elf, pub_row_eval) = if use_boot_hash {
        let pr = pub_row_eval_boot_io_ext(
            &rc,
            proof.elf_max_addr,
            pub_stmt.active_pub_in(),
            pub_stmt.active_pub_out(),
            &pub_stmt.ctx,
            &r_zc,
            gamma_lu,
            profile.use_chunk,
        );
        let pe6 = [
            EF::ZERO,
            EF::ZERO,
            pr.is_elf_init,
            pr.elf_init_addr,
            EF::ZERO,
            rc.eq_row32,
        ];
        (pe6, pr)
    } else if use_rt_elf {
        let ee = proof.elf_eval.as_ref().unwrap();
        let pr = pub_row_eval_from_elf_evals_and_io(
            &rc,
            ee,
            pub_stmt.active_pub_in(),
            pub_stmt.active_pub_out(),
            &pub_stmt.ctx,
            &r_zc,
            gamma_lu,
        );
        let pe6 = [
            pr.rom_active,
            pr.rom_fp,
            pr.is_elf_init,
            pr.elf_init_addr,
            pr.ram_init_val,
            ee[7],
        ];
        (pe6, pr)
    } else {
        let pe6 = eval_pub_elf_at_point(stmt, &r_zc, gamma_lu);
        let pr = pub_row_eval_from_elf_and_io(
            &rc,
            &pe6,
            pub_stmt.active_pub_in(),
            pub_stmt.active_pub_out(),
            &r_zc,
            gamma_lu,
        );
        (pe6, pr)
    };
    let eq_tau_val = eval_eq(&tau, &r_zc);
    let eq_lu_val = eval_eq(r_row_lu, &r_zc);
    let air_eval = eval_rv32im_air_ext(
        &rc,
        &proof.col_eval,
        &next_full,
        &pub_row_eval,
        stmt.pc_init,
        stmt.exit_code,
        proof.elf_max_addr,
        proof.n_elf_init,
        &stmt.prog_hash_gl16,
        alpha_air,
        profile.forbid_trap(),
        use_boot_hash,
        profile.use_p2,
        stmt.chunk.as_ref(),
    );
    let leaf_eval = eval_rv32im_leaf_combined_ext(
        &rc,
        &proof.col_eval,
        &proof.next_eval,
        &pub_row_eval,
        gamma_lu,
        beta_lu,
        &r_group,
        lambda_lu,
        use_rt_elf,
        use_boot_hash,
        profile.use_p2,
        profile.use_chunk,
    );
    let mut expected_zc = eq_tau_val
        .mul(air_eval)
        .add(kappa.mul(eq_lu_val.mul(leaf_eval)));
    if is_zk {
        expected_zc = expected_zc.add(rho_zc.mul(proof.v_g_zc));
    }
    if zc_claim != expected_zc {
        return Err("outer batched zerocheck terminal check failed".into());
    }

    // 3. Verify Deg-2 Outer Shift Sumcheck
    if is_zk {
        tr.absorb_ef(proof.h_sh);
    }
    let beta_sh = tr.squeeze_ef();
    let rho_sh = if is_zk { tr.squeeze_ef() } else { EF::ZERO };

    let mut sigma_next = EF::ZERO;
    let mut bp = EF::ONE;
    if use_boot_hash {
        for j in 0..N_NEXT_BOOT {
            sigma_next = sigma_next.add(bp.mul(next_full[j]));
            bp = bp.mul(beta_sh);
        }
    } else {
        for j in 0..N_NEXT {
            sigma_next = sigma_next.add(bp.mul(proof.next_eval[j]));
            bp = bp.mul(beta_sh);
        }
    }
    let mut sh_claim = if is_zk {
        sigma_next.add(rho_sh.mul(proof.h_sh))
    } else {
        sigma_next
    };
    let mut r_sh = Vec::with_capacity(log_rows);
    let mut sh_steps = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let claim_in = sh_claim;
        let [c0, c2] = proof.sh_sc[round];
        tr.absorb_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh.push(ri);
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
        sh_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: ri,
            claim_out: sh_claim,
        });
    }
    if use_rt_elf {
        let sse = proof
            .sigma_shift_elf
            .ok_or_else(|| "missing sigma_shift_elf in use_rt_elf proof".to_string())?;
        tr.absorb_efs(&[proof.sigma_shift, proof.v_g_sh, sse]);
    } else if is_zk {
        tr.absorb_efs(&[proof.sigma_shift, proof.v_g_sh]);
    } else {
        tr.absorb_ef(proof.sigma_shift);
    }
    let t_shift_val = eval_shift_t(&r_zc, &r_sh);
    let mut expected_sh = t_shift_val.mul(proof.sigma_shift);
    if is_zk {
        expected_sh = expected_sh.add(rho_sh.mul(proof.v_g_sh));
    }
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 4. Initial WHIR claim (cols + shift [+ Libra masks iff is_zk] [+ rt_elf])
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let beta_elf = if use_rt_elf { Some(tr.squeeze_ef()) } else { None };
    let mut col_g = [EF::ONE; N_COLS];
    for c in 1..N_COLS {
        col_g[c] = col_g[c - 1].mul(gamma_col);
    }
    let mut sigma_loc = EF::ZERO;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(col_g[c].mul(proof.col_eval[c]));
    }
    let mut whir_claim = sigma_loc.add(eta.mul(proof.sigma_shift));
    if is_zk {
        let mut ep = eta.square();
        whir_claim = whir_claim.add(ep.mul(proof.h_zc));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(proof.v_g_zc));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(proof.h_sh));
        ep = ep.mul(eta);
        whir_claim = whir_claim.add(ep.mul(proof.v_g_sh));
        for k in 0..gkr_layers {
            ep = ep.mul(eta);
            whir_claim = whir_claim.add(ep.mul(gkr4_out.h_masks[k]));
            ep = ep.mul(eta);
            whir_claim = whir_claim.add(ep.mul(gkr4_out.v_masks[k]));
        }
    }
    if let (Some(be), Some(ref ee), Some(sse)) = (beta_elf, &proof.elf_eval, proof.sigma_shift_elf) {
        let mut sigma_loc_elf = EF::ZERO;
        for j in 0..N_ELF_COLS {
            sigma_loc_elf = sigma_loc_elf.add(col_g[ELF_COL_MAP[j]].mul(ee[j]));
        }
        whir_claim = whir_claim.add(be.mul(sigma_loc_elf.add(eta.mul(sse))));
    }

    // 5. Replay WHIR transcript for all rounds (collecting alphas, ood_z, gammas, q_indices, PoWs)
    let mut alphas: Vec<Vec<EF>> = Vec::with_capacity(n_rounds);
    let mut ood_z: Vec<EF> = Vec::with_capacity((n_rounds - 1) * profile.n_ood);
    let mut gammas: Vec<EF> = Vec::with_capacity(n_rounds - 1);
    let mut q_indices: Vec<Vec<usize>> = Vec::with_capacity(n_rounds);

    for i in 0..n_rounds {
        let g = geoms[i];
        if proof.round_sc[i].len() != g.k {
            return Err(format!("WHIR R{} sc len {} != {}", i, proof.round_sc[i].len(), g.k));
        }
        let mut alphas_i = Vec::with_capacity(g.k);
        for s in 0..g.k {
            tr.absorb_efs(&proof.round_sc[i][s]);
            if s == 0 && cfg.fold_pow[i] > 0 {
                if !tr.check_pow(cfg.fold_pow[i], proof.round_fold_pow[i]) {
                    return Err(format!("WHIR R{} fold PoW failed", i));
                }
                pow_checks.push(PowCheckTrace {
                    label: "fold_pow",
                    round: i,
                    bits: cfg.fold_pow[i],
                    nonce: proof.round_fold_pow[i],
                    state0_out: tr.state[0],
                });
            }
            alphas_i.push(tr.squeeze_ef());
        }
        alphas.push(alphas_i);

        if !g.is_final {
            if cap_d3 > 0 {
                let (rt_from_cap, perms) = merkle3_root_from_cap_traced(&proof.mid_caps[i], cap_d3)?;
                cap_root_perms.extend(perms);
                if rt_from_cap != proof.mid_roots[i] {
                    return Err(format!("mid_caps[{}] Merkle root != mid_roots[{}]", i, i));
                }
            }
            tr.absorb_digest(&proof.mid_roots[i]);
            let n_ood = profile.n_ood;
            for _ in 0..n_ood {
                ood_z.push(tr.squeeze_ef());
            }
            tr.absorb_efs(&proof.mid_ood_y[i * n_ood..(i + 1) * n_ood]);
            if cfg.query_pow[i] > 0 {
                if !tr.check_pow(cfg.query_pow[i], proof.round_query_pow[i]) {
                    return Err(format!("WHIR R{} query PoW failed", i));
                }
                pow_checks.push(PowCheckTrace {
                    label: "query_pow",
                    round: i,
                    bits: cfg.query_pow[i],
                    nonce: proof.round_query_pow[i],
                    state0_out: tr.state[0],
                });
            }
            q_indices.push(tr.squeeze_indices_raw(g.q, g.tree_h));
            gammas.push(tr.squeeze_ef());
        } else {
            tr.absorb_efs(&proof.a_final);
        }
    }

    let fin_batch_t2 = matches!(
        profile,
        InnerProfile::L0B_M20_LB7
            | InnerProfile::L0B_M20_LB9
            | InnerProfile::L0B_M20_LB9_2R
            | InnerProfile::L0B_M20_LB10_2R
            | InnerProfile::L0B_1TREE_LB9_2R
            | InnerProfile::L0B_1TREE_LB10_2R
            | InnerProfile::L0B_1TREE_P2
            | InnerProfile::L0B_M19_ZK_P2
            | InnerProfile::L0B_CHUNK_P2
    );
    let last_r = n_rounds - 1;
    let mut alphas_fin = Vec::with_capacity(profile.m_final());
    if fin_batch_t2 {
        if cfg.query_pow[last_r] > 0 {
            if !tr.check_pow(cfg.query_pow[last_r], proof.round_query_pow[last_r]) {
                return Err(format!("WHIR R{} final query PoW failed", last_r));
            }
            pow_checks.push(PowCheckTrace {
                label: "query_pow",
                round: last_r,
                bits: cfg.query_pow[last_r],
                nonce: proof.round_query_pow[last_r],
                state0_out: tr.state[0],
            });
        }
        q_indices.push(tr.squeeze_indices_raw(geoms[last_r].q, geoms[last_r].tree_h));
        gammas.push(tr.squeeze_ef());
        for s in 0..profile.m_final() {
            tr.absorb_efs(&proof.fin_sc[s]);
            alphas_fin.push(tr.squeeze_ef());
        }
    } else {
        for s in 0..profile.m_final() {
            tr.absorb_efs(&proof.fin_sc[s]);
            alphas_fin.push(tr.squeeze_ef());
        }
        if cfg.query_pow[last_r] > 0 {
            if !tr.check_pow(cfg.query_pow[last_r], proof.round_query_pow[last_r]) {
                return Err(format!("WHIR R{} final query PoW failed", last_r));
            }
            pow_checks.push(PowCheckTrace {
                label: "query_pow",
                round: last_r,
                bits: cfg.query_pow[last_r],
                nonce: proof.round_query_pow[last_r],
                state0_out: tr.state[0],
            });
        }
        q_indices.push(tr.squeeze_indices_raw(geoms[last_r].q, geoms[last_r].tree_h));
    }
    let transcript_perms = tr.take_trace();

    // Build z_full = [alphas[0], ..., alphas[n_rounds-1], alphas_fin]
    let mut z_full = Vec::with_capacity(profile.m0_in());
    for a in &alphas {
        z_full.extend_from_slice(a);
    }
    z_full.extend_from_slice(&alphas_fin);
    debug_assert_eq!(z_full.len(), profile.m0_in());

    // 6. Verify all trees & replay WHIR sumcheck claims + accumulate w_final!
    let mut round_steps: Vec<Vec<SumcheckStepTrace>> = Vec::with_capacity(n_rounds);
    let mut query_traces: Vec<Vec<TreeQueryTrace>> = Vec::with_capacity(n_rounds);
    let mut elf_query_traces: Vec<TreeQueryTrace> = Vec::new();
    let mut w_extra = EF::ZERO;
    let mut z_offset = 0usize;

    for i in 0..n_rounds {
        let g = geoms[i];
        z_offset += g.k;
        let z_suffix = &z_full[z_offset..];
        let expected_sibs = g.merkle3_depth - cap_d3;

        let mut steps_i = Vec::with_capacity(g.k);
        for s in 0..g.k {
            let claim_in = whir_claim;
            let [c0, c2] = proof.round_sc[i][s];
            let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
            let a = alphas[i][s];
            whir_claim = eval_poly_ef(&[c0, c1, c2], a);
            steps_i.push(SumcheckStepTrace {
                claim_in,
                full_coeffs: vec![c0, c1, c2],
                challenge: a,
                claim_out: whir_claim,
            });
        }
        round_steps.push(steps_i);

        let w_th = F::two_adic_generator(g.tree_h);
        let coset_i = whir_coset_shift(profile, i);
        let u_shift_i = coset_i.pow(1u64 << g.k);
        let root_i = if i == 0 { proof.rt0_in } else { proof.mid_roots[i - 1] };
        let cap_i: Option<&[Digest5]> = if cap_d3 > 0 {
            Some(if i == 0 { &proof.cap0 } else { &proof.mid_caps[i - 1] })
        } else {
            None
        };
        let mut q_tr = Vec::with_capacity(g.q);

        if !g.is_final {
            let n_ood = profile.n_ood;
            let gamma_i = gammas[i];
            let mut sum_s = EF::ZERO;
            let mut sum_w = EF::ZERO;
            let mut gpow = gamma_i;
            for o in 0..n_ood {
                let w_ood = gpow.mul(eval_eq(&pow_vec_ef(ood_z[i * n_ood + o], g.m_next), z_suffix));
                w_extra = w_extra.add(w_ood);
                whir_claim = whir_claim.add(gpow.mul(proof.mid_ood_y[i * n_ood + o]));
                gpow = gpow.mul(gamma_i);
            }

            let scale_elf = if i == 0 {
                beta_elf.map(|be| {
                    be.mul(EF::ONE.sub(alphas[0][0]))
                        .mul(EF::ONE.sub(alphas[0][2]))
                        .mul(EF::ONE.sub(alphas[0][3]))
                        .mul(EF::ONE.sub(alphas[0][4]))
                })
            } else {
                None
            };

            for j in 0..g.q {
                let idx = q_indices[i][j];
                let u_j = u_shift_i.mul(w_th.pow(idx as u64));
                let (leaf_digest, leaf_perms, merkle_trits, merkle_perms, mut folded_val) = if i == 0 {
                    let op = &proof.tree0_openings[j];
                    if op.leaf.len() != g.leaf_elems || op.sibs.len() != expected_sibs {
                        return Err("Tree 0 opening shape mismatch".into());
                    }
                    let mut buf = Vec::with_capacity(g.leaf_elems + SALT_ELEMS);
                    buf.extend_from_slice(&op.leaf);
                    buf.extend_from_slice(&op.salt);
                    let (ld, lp) = hash_leaf_traced(&buf);
                    let (ok, _, mt, mp) = if let Some(cap) = cap_i {
                        verify_merkle3_to_cap_traced(cap, cap_d3, g.merkle3_depth, idx, ld, &op.sibs)
                    } else {
                        Merkle3Tree::verify_path_traced(root_i, idx, ld, &op.sibs)
                    };
                    if !ok {
                        return Err(format!("Tree 0 3-ary Merkle path failed at query {}", j));
                    }
                    let (fv, _) = fold_leaf_base_traced_coset(&op.leaf, idx, g.log_n, &alphas[i], coset_i);
                    (ld, lp, mt, mp, fv)
                } else {
                    let op = &proof.tree_ef_openings[i - 1][j];
                    if op.leaf.len() != g.leaf_elems || op.sibs.len() != expected_sibs {
                        return Err(format!("Tree {} opening shape mismatch", i));
                    }
                    let mut buf = Vec::with_capacity(g.leaf_elems * 3 + SALT_ELEMS);
                    for &v in &op.leaf {
                        buf.extend_from_slice(&v.0);
                    }
                    buf.extend_from_slice(&op.salt);
                    let (ld, lp) = hash_leaf_r9_traced(&buf);
                    let (ok, _, mt, mp) = if let Some(cap) = cap_i {
                        verify_merkle3_to_cap_traced(cap, cap_d3, g.merkle3_depth, idx, ld, &op.sibs)
                    } else {
                        Merkle3Tree::verify_path_traced(root_i, idx, ld, &op.sibs)
                    };
                    if !ok {
                        return Err(format!("Tree {} 3-ary Merkle path failed at query {}", i, j));
                    }
                    let (fv, _) = fold_leaf_ef_traced_coset(&op.leaf, idx, g.log_n, &alphas[i], coset_i);
                    (ld, lp, mt, mp, fv)
                };

                // Aligned 2-tree Round-0 preprocessed ELF opening verification
                if i == 0 && use_rt_elf {
                    let op_e = &proof.tree_elf_openings[j];
                    let elf_leaf_elems = 1usize << profile.k_elf();
                    if op_e.leaf.len() != elf_leaf_elems || op_e.sibs.len() != expected_sibs {
                        return Err(format!("Tree_elf opening shape mismatch at query {}", j));
                    }
                    let (ld_e, lp_e) = hash_leaf_traced(&op_e.leaf);
                    let rt_e = proof.rt_elf.unwrap();
                    let (ok_e, _, mt_e, mp_e) = if cap_d3 > 0 {
                        verify_merkle3_to_cap_traced(
                            &proof.cap_elf,
                            cap_d3,
                            g.merkle3_depth,
                            idx,
                            ld_e,
                            &op_e.sibs,
                        )
                    } else {
                        Merkle3Tree::verify_path_traced(rt_e, idx, ld_e, &op_e.sibs)
                    };
                    if !ok_e {
                        return Err(format!("Tree_elf 3-ary Merkle path failed at query {}", j));
                    }
                    let elf_alphas: Vec<EF> = if profile.k_elf() == 1 {
                        vec![alphas[0][1]]
                    } else {
                        debug_assert_eq!(profile.k_elf(), 2);
                        vec![alphas[0][1], alphas[0][5]]
                    };
                    let (fv_e, _) = fold_leaf_base_traced(
                        &op_e.leaf,
                        idx,
                        profile.log_n_elf(),
                        &elf_alphas,
                    );
                    folded_val = folded_val.add(scale_elf.unwrap().mul(fv_e));
                    elf_query_traces.push(TreeQueryTrace {
                        round: 0,
                        query_pos: j,
                        leaf_idx: idx,
                        leaf_digest: ld_e,
                        leaf_perms: lp_e,
                        merkle_trits: mt_e,
                        merkle_perms: mp_e,
                        folded_val: fv_e,
                        u_j,
                    });
                }

                let eq_u = eval_eq(&pow_vec_base(u_j, g.m_next), z_suffix);
                sum_s = sum_s.add(gpow.mul(folded_val));
                sum_w = sum_w.add(gpow.mul(eq_u));
                gpow = gpow.mul(gamma_i);

                q_tr.push(TreeQueryTrace {
                    round: i,
                    query_pos: j,
                    leaf_idx: idx,
                    leaf_digest,
                    leaf_perms,
                    merkle_trits,
                    merkle_perms,
                    folded_val,
                    u_j,
                });
            }

            w_extra = w_extra.add(sum_w);
            whir_claim = whir_claim.add(sum_s);
        } else {
            // Final tree check: either `fin_sc`-batched (`L0B_M20_LB7`, >188b SZ) or direct `a_final(u_j)`
            let ops = &proof.tree_ef_openings[i - 1];
            if ops.len() != g.q {
                return Err(format!("Final tree opening count {} != {}", ops.len(), g.q));
            }
            let mut sum_s_fin = EF::ZERO;
            let mut sum_w_fin = EF::ZERO;
            let gamma_fin = if fin_batch_t2 { gammas[i] } else { EF::ZERO };
            let mut gpow_fin = gamma_fin;
            for j in 0..g.q {
                let idx = q_indices[i][j];
                let op = &ops[j];
                if op.leaf.len() != g.leaf_elems || op.sibs.len() != expected_sibs {
                    return Err(format!("Final tree opening shape mismatch at query {}", j));
                }
                let mut buf = Vec::with_capacity(g.leaf_elems * 3 + SALT_ELEMS);
                for &v in &op.leaf {
                    buf.extend_from_slice(&v.0);
                }
                buf.extend_from_slice(&op.salt);
                let (ld, lp) = hash_leaf_r9_traced(&buf);
                let (ok, _, mt, mp) = if let Some(cap) = cap_i {
                    verify_merkle3_to_cap_traced(cap, cap_d3, g.merkle3_depth, idx, ld, &op.sibs)
                } else {
                    Merkle3Tree::verify_path_traced(root_i, idx, ld, &op.sibs)
                };
                if !ok {
                    return Err(format!("Final tree 3-ary Merkle path failed at query {}", j));
                }
                let (fv, _) = fold_leaf_ef_traced_coset(&op.leaf, idx, g.log_n, &alphas[i], coset_i);
                let u_j = u_shift_i.mul(w_th.pow(idx as u64));
                if fin_batch_t2 {
                    let eq_u = eval_eq(&pow_vec_base(u_j, profile.m_final()), &alphas_fin);
                    sum_s_fin = sum_s_fin.add(gpow_fin.mul(fv));
                    sum_w_fin = sum_w_fin.add(gpow_fin.mul(eq_u));
                    gpow_fin = gpow_fin.mul(gamma_fin);
                } else {
                    let a_eval = eval_poly_at_base(&proof.a_final, u_j);
                    if fv != a_eval {
                        return Err(format!("Final tree fold != a_final(u_j) at query {}", j));
                    }
                }
                q_tr.push(TreeQueryTrace {
                    round: i,
                    query_pos: j,
                    leaf_idx: idx,
                    leaf_digest: ld,
                    leaf_perms: lp,
                    merkle_trits: mt,
                    merkle_perms: mp,
                    folded_val: fv,
                    u_j,
                });
            }
            if fin_batch_t2 {
                w_extra = w_extra.add(sum_w_fin);
                whir_claim = whir_claim.add(sum_s_fin);
            }
        }
        query_traces.push(q_tr);
    }

    // Final sumcheck steps
    let mut fin_steps = Vec::with_capacity(profile.m_final());
    for s in 0..profile.m_final() {
        let claim_in = whir_claim;
        let [c0, c2] = proof.fin_sc[s];
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = alphas_fin[s];
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        fin_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }

    // 7. Terminal WHIR equation
    let gkr_s_pairs_vec: Vec<(EF, EF)> = if mask_children {
        gkr4_out.layer_traces.iter().map(|lt| (lt.s0, lt.s1)).collect()
    } else {
        Vec::new()
    };
    let w0_val = eval_w0_rv32im_full(
        profile,
        &z_full,
        &r_zc,
        &r_sh,
        &gkr4_out.r_scs,
        if mask_children { Some(&gkr_s_pairs_vec) } else { None },
        if mask_children { Some(&gkr4_out.lambdas) } else { None },
        gamma_col,
        beta_sh,
        eta,
    );
    let w_final_val = w0_val.add(w_extra);
    let f_fin_val = eval_mono_mle(&proof.a_final, &alphas_fin);
    if whir_claim != w_final_val.mul(f_fin_val) {
        return Err("WHIR terminal equation whir_claim != w_final * f_fin failed".into());
    }

    let witness_query_perms: usize = query_traces
        .iter()
        .flat_map(|v| v.iter())
        .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
        .sum();
    let elf_query_perms: usize = elf_query_traces
        .iter()
        .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
        .sum();
    let witness_cap_perms = cap_root_perms.len() - cap_elf_root_perm_count;
    let witness_dm_gl16_perms = transcript_perms.len() + witness_cap_perms + witness_query_perms;
    let elf_dm_gl16_perms = elf_stream_perms.len() + cap_elf_root_perm_count + elf_query_perms;
    let total_dm_gl16_perms = witness_dm_gl16_perms + elf_dm_gl16_perms;

    Ok(InnerVerificationTrace {
        profile,
        cap_d3,
        use_rt_elf,
        pub_stmt,
        pub_stmt_bytes,
        rt_elf: proof.rt_elf,
        elf_max_addr: proof.elf_max_addr,
        n_elf_init: proof.n_elf_init,
        elf_eval: proof.elf_eval,
        sigma_shift_elf: proof.sigma_shift_elf,
        beta_elf,
        elf_stream_elems,
        elf_stream_perms,
        cap_root_perms,
        transcript_perms,
        gkr4: gkr4_out,
        pow_checks,
        zc_steps,
        sh_steps,
        round_steps,
        fin_steps,
        pub_elf,
        pub_row_eval,
        tau,
        r_zc,
        r_sh,
        alphas,
        alphas_fin,
        ood_z,
        gammas,
        q_indices,
        query_traces,
        elf_query_traces,
        w0_val,
        w_final_val,
        f_fin_val,
        witness_dm_gl16_perms,
        elf_dm_gl16_perms,
        total_dm_gl16_perms,
    })
}

// ===================================================================== Guest Loader (`fibonacci`, `rollup_transfer`, `sha256_preimage`)

pub fn default_guests_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../rv32im/guests/build")
}

pub fn default_rust_guests_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../guests-rs/build")
}

/// Compact ARX/Murmur 256-bit rollup root matching `guests-rs/src/rollup.rs::compute_root_compact`.
fn compute_rust_rollup_compact_root(accounts: &[(u32, u32)], fee_pool: u32) -> Vec<u32> {
    const DOMAIN_LEAF: u32 = 0x4c45_4146;
    const DOMAIN_ROOT: u32 = 0x524f_4f54;
    let mix32 = |mut acc: u32, x: u32| -> u32 {
        acc ^= x
            .wrapping_add(0x9e37_79b9)
            .wrapping_add(acc << 6)
            .wrapping_add(acc >> 2);
        acc = acc.wrapping_mul(0x85eb_ca6b) ^ (acc >> 13);
        acc = acc.wrapping_mul(0xc2b2_ae35) ^ (acc >> 16);
        acc
    };
    let mut out: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    for (i, &(bal, nonce)) in accounts.iter().enumerate() {
        let tag = (i as u32).wrapping_mul(0x0101_0101) ^ DOMAIN_LEAF;
        let la = i & 7;
        let lb = (i + 3) & 7;
        let lc = (i + 5) & 7;
        out[la] = mix32(out[la], bal ^ tag);
        out[lb] = mix32(out[lb], nonce ^ out[la]);
        out[lc] = mix32(out[lc], bal.wrapping_add(nonce) ^ out[lb]);
    }
    let mut prev = mix32(DOMAIN_ROOT ^ (accounts.len() as u32), fee_pool);
    for k in 0..8 {
        prev = mix32(out[k] ^ prev, fee_pool.wrapping_add(k as u32));
        out[k] = prev;
    }
    out.to_vec()
}

fn p2_compress_pair(left: &[u32; 8], right: &[u32; 8]) -> [u32; 8] {
    let mut buf = [0u32; 16];
    buf[0..8].copy_from_slice(left);
    buf[8..16].copy_from_slice(right);
    crate::dm_gl16::compress16_u32(&buf)
}

fn compute_p2_rollup_state_root(accts: &[(u32, u32); 8], fee_pool: u32) -> [u32; 8] {
    const DOMAIN_P2_LEAF: u32 = 0x5032_4C46;
    const DOMAIN_P2_STATE: u32 = 0x5032_5354;
    let mut leaves = [[0u32; 8]; 8];
    for i in 0..8 {
        let mut inp = [0u32; 16];
        inp[0] = DOMAIN_P2_LEAF;
        inp[1] = i as u32;
        inp[2] = accts[i].0;
        inp[3] = accts[i].1;
        leaves[i] = crate::dm_gl16::compress16_u32(&inp);
    }
    let mut lvl1 = [[0u32; 8]; 4];
    for j in 0..4 {
        lvl1[j] = p2_compress_pair(&leaves[2 * j], &leaves[2 * j + 1]);
    }
    let mut lvl2 = [[0u32; 8]; 2];
    for k in 0..2 {
        lvl2[k] = p2_compress_pair(&lvl1[2 * k], &lvl1[2 * k + 1]);
    }
    let merkle_root = p2_compress_pair(&lvl2[0], &lvl2[1]);
    let mut root_in = [0u32; 16];
    root_in[0..8].copy_from_slice(&merkle_root);
    root_in[8] = DOMAIN_P2_STATE;
    root_in[9] = 8;
    root_in[10] = fee_pool;
    crate::dm_gl16::compress16_u32(&root_in)
}

fn compute_p2_rollup_state_root_paired(accts: &[(u32, u32); 8], fee_pool: u32) -> [u32; 8] {
    const DOMAIN_P2_LEAF2: u32 = 0x5032_4C32;
    const DOMAIN_P2_STATE: u32 = 0x5032_5354;
    let mut leaves = [[0u32; 8]; 4];
    for k in 0..4 {
        let mut inp = [0u32; 16];
        inp[0] = DOMAIN_P2_LEAF2;
        inp[1] = k as u32;
        inp[2] = accts[2 * k].0;
        inp[3] = accts[2 * k].1;
        inp[4] = accts[2 * k + 1].0;
        inp[5] = accts[2 * k + 1].1;
        leaves[k] = crate::dm_gl16::compress16_u32(&inp);
    }
    let q0 = p2_compress_pair(&leaves[0], &leaves[1]);
    let q1 = p2_compress_pair(&leaves[2], &leaves[3]);
    let merkle_root = p2_compress_pair(&q0, &q1);
    let meta = [DOMAIN_P2_STATE, 8, fee_pool, 0, 0, 0, 0, 0];
    p2_compress_pair(&merkle_root, &meta)
}

fn wots_c_chain_128(start: &[u32; 4], pk_seed: &[u32; 4], ch: u32, from_step: u32, to_step: u32) -> [u32; 4] {
    const DOMAIN_WOTS_CHAIN: u32 = 0x574F_5453;
    // Matches `poseidon2_compress_shift4`: input is `buf[4..20]` = `[state[0..4], DOMAIN, ps0..3, ch, step, 0..0]`,
    // next 128-bit state is `out[4..8]` (written directly into `buf[4..8]` with zero extra stores!)
    let mut inp = [0u32; 16];
    inp[0..4].copy_from_slice(start);
    inp[4] = DOMAIN_WOTS_CHAIN;
    inp[5..9].copy_from_slice(pk_seed);
    inp[9] = ch;
    for step in from_step..to_step {
        inp[10] = step;
        let out = crate::dm_gl16::compress16_u32(&inp);
        inp[0..4].copy_from_slice(&out[4..8]);
    }
    inp[0..4].try_into().unwrap()
}

/// Real 128-bit Post-Quantum Constant-Sum Winternitz (`WOTS+C`, `w=16, L=36, S=360, V=180`,
/// `log2|C(36,16,360)| = 130.136 b > 128 b`, 128-bit NIST Cat 1 tweakable chains + 256-bit PK sponge)
/// keygen & signer for `rust_rollup_pq_signed.elf`.
fn build_pq_signed_rollup_io(
    old_state_root: &[u32; 8],
    new_state_root: &[u32; 8],
    ctx_words: &[u32; 8],
    base_wit: &[u32],
) -> (Vec<u32>, Vec<u32>, [u32; 8]) {
    const DOMAIN_WOTS_PK: u32 = 0x5750_4B30;
    const DOMAIN_WOTS_MSG: u32 = 0x574D_5347;
    const WOTS_L: usize = 36;
    const WOTS_MAX_STEP: u32 = 15;
    const WOTS_TARGET_SUM: u32 = 360;

    let sk_seed: [u32; 4] = [0x514B_534B, 0x1337_CAFE, 0xDEAD_BEEF, 0x2026_0515];
    let pk_seed: [u32; 4] = [0x504B_5344, 0x4243_4821, 0x900D_F00D, 0x0001_2800];
    // Independent next-epoch key material for key rotation (`cur_pk_root -> next_pk_root`)
    let next_pk_seed: [u32; 4] = [0x4E58_5453, 0x2026_0516, 0xCAFE_BABE, 0x0002_2800];
    let next_pk_root: [u32; 8] = {
        let mut inp = [0u32; 16];
        inp[0] = 0x4E45_5854; // "NEXT"
        inp[1..5].copy_from_slice(&next_pk_seed);
        crate::dm_gl16::compress16_u32(&inp)
    };

    let mut sks = [[0u32; 4]; WOTS_L];
    let mut tops = [[0u32; 4]; WOTS_L];
    for ch in 0..WOTS_L {
        let mut s_in = [0u32; 16];
        s_in[0] = 0x5753_4B30; // "WSK0"
        s_in[1..5].copy_from_slice(&sk_seed);
        s_in[5] = ch as u32;
        let out = crate::dm_gl16::compress16_u32(&s_in);
        sks[ch] = out[0..4].try_into().unwrap();
        tops[ch] = wots_c_chain_128(&sks[ch], &pk_seed, ch as u32, 0, WOTS_MAX_STEP);
    }
    let mut pk_buf = [0u32; 16];
    pk_buf[0] = DOMAIN_WOTS_PK;
    pk_buf[1..5].copy_from_slice(&pk_seed);
    pk_buf[5] = WOTS_L as u32;
    for pair in 0..(WOTS_L / 2) {
        pk_buf[8..12].copy_from_slice(&tops[2 * pair]);
        pk_buf[12..16].copy_from_slice(&tops[2 * pair + 1]);
        let out = crate::dm_gl16::compress16_u32(&pk_buf);
        pk_buf[0..8].copy_from_slice(&out);
    }
    let cur_pk_root: [u32; 8] = pk_buf[0..8].try_into().unwrap();
    let old_root = p2_compress_pair(old_state_root, &cur_pk_root);
    let new_root = p2_compress_pair(new_state_root, &next_pk_root);

    let h1 = p2_compress_pair(&old_root, &new_root);
    let h2 = p2_compress_pair(&h1, ctx_words);

    // 64-bit hedged randomizing salt `(salt0, salt1)` derived from `sk_seed || h2` for `>= 128`-bit EUF-CMA!
    let (salt0, salt1) = {
        let mut s_in = [0u32; 16];
        s_in[0] = 0x5753_4C54; // "WSLT"
        s_in[1..5].copy_from_slice(&sk_seed);
        s_in[5..13].copy_from_slice(&h2);
        let out = crate::dm_gl16::compress16_u32(&s_in);
        (out[0] | 1, out[1] | 1)
    };

    // Grind constant-sum counter ctr until sum(36 4-bit nibbles) == 360 (~14,910 expected tries, ~2 ms!)
    let msg_hdr = [DOMAIN_WOTS_MSG, 0, pk_seed[0], pk_seed[1], pk_seed[2], pk_seed[3], salt0, salt1];
    let mut ctr = 0u32;
    let digits: [u32; WOTS_L] = loop {
        let mut hdr = msg_hdr;
        hdr[1] = ctr;
        let digest = p2_compress_pair(&hdr, &h2);
        let mut digs = [0u32; WOTS_L];
        let mut sum = 0u32;
        let mut pos = 0usize;
        for wi in 0..5 {
            let mut word = digest[wi];
            let count = if wi < 4 { 8 } else { 4 };
            for _ in 0..count {
                let d = word & 0xf;
                digs[pos] = d;
                sum += d;
                word >>= 4;
                pos += 1;
            }
        }
        if sum == WOTS_TARGET_SUM {
            break digs;
        }
        ctr = ctr.checked_add(1).expect("WOTS+C counter overflow");
    };

    let mut wit = base_wit.to_vec();
    wit.extend_from_slice(&next_pk_root);
    wit.push(ctr);
    wit.extend_from_slice(&pk_seed);
    wit.push(salt0);
    wit.push(salt1);
    for ch in 0..WOTS_L {
        let sig_i = wots_c_chain_128(&sks[ch], &pk_seed, ch as u32, 0, digits[ch]);
        wit.extend_from_slice(&sig_i);
    }
    (old_root.to_vec(), wit, new_root)
}

fn p2_hash4_domain(dom: u32, w0: u32, w1: u32, w2: u32, w3: u32) -> [u32; 8] {
    let inp = [dom, w0, w1, w2, w3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    crate::dm_gl16::compress16_u32(&inp)
}

/// Build realistic 16-level (`65,536`-note) Full-ZK 256-Bit Shielded Transfer witness + public I/O
/// for `rust_private_pool.elf` (zero 32b/64b truncation; 256-bit `sk/pk/cm_in/cm_out/nullifier/root/tx_out_hash`,
/// 128-bit `in_blind/out_blind`, explicit `DOMAIN_POOL_OUT` domain separation).
fn build_private_pool_io(ctx_words: &[u32; 8]) -> (Vec<u32>, Vec<u32>, [u32; 8]) {
    const DOMAIN_POOL_PK: u32 = 0x504C_504B;
    const DOMAIN_POOL_CM: u32 = 0x504C_434D;
    const DOMAIN_POOL_NULL: u32 = 0x504C_4E4C;
    const DOMAIN_POOL_OUT: u32 = 0x504C_4F54;
    const POOL_DEPTH: usize = 16;

    let in_val: u32 = 1_000_000;
    let fee: u32 = 1_500;
    let out_val: u32 = in_val - fee;
    let leaf_idx: u32 = 0x5A3C; // 23,100 in 0..65,536
    let sk: [u32; 8] = [
        0x1337_CAFE, 0xDEAD_BEEF, 0xA1B2_C3D4, 0x5E6F_7081,
        0x92A3_B4C5, 0xD6E7_F809, 0x1A2B_3C4D, 0x5E6F_8091,
    ];
    let in_blind: [u32; 4] = [0x900D_F00D, 0x1122_3344, 0x5566_7788, 0x99AA_BBCC];
    let rcpt_pk: [u32; 8] = [
        0xB0B0_1234, 0xB0B0_5678, 0xB0B0_9ABC, 0xB0B0_DEF0,
        0xC0C0_2468, 0xC0C0_ACE0, 0xC0C0_1357, 0xC0C0_9BDF,
    ];
    let out_blind: [u32; 4] = [0xCAFE_BABE, 0xFEED_FACE, 0x0123_4567, 0x89AB_CDEF];

    let mut pk_in = [0u32; 16];
    pk_in[0] = DOMAIN_POOL_PK;
    pk_in[8..16].copy_from_slice(&sk);
    let pk = crate::dm_gl16::compress16_u32(&pk_in);

    let mut cm_in_buf = [0u32; 16];
    cm_in_buf[0] = DOMAIN_POOL_CM;
    cm_in_buf[1] = in_val;
    cm_in_buf[2..6].copy_from_slice(&in_blind);
    cm_in_buf[8..16].copy_from_slice(&pk);
    let cm_in = crate::dm_gl16::compress16_u32(&cm_in_buf);

    let mut wit = Vec::with_capacity(28 + POOL_DEPTH * 8);
    wit.extend_from_slice(&[in_val, fee, out_val, leaf_idx]);
    wit.extend_from_slice(&sk);
    wit.extend_from_slice(&in_blind);
    wit.extend_from_slice(&rcpt_pk);
    wit.extend_from_slice(&out_blind);

    let mut cur = cm_in;
    let mut idx = leaf_idx;
    for lvl in 0..POOL_DEPTH {
        let sib = p2_hash4_domain(0x5349_4200 | (lvl as u32), lvl as u32, idx ^ 1, 0x1234_5678, 0);
        wit.extend_from_slice(&sib);
        cur = if (idx & 1) == 0 {
            p2_compress_pair(&cur, &sib)
        } else {
            p2_compress_pair(&sib, &cur)
        };
        idx >>= 1;
    }

    let mut null_in = [0u32; 16];
    null_in[0] = DOMAIN_POOL_NULL;
    null_in[1] = leaf_idx;
    null_in[8..16].copy_from_slice(&sk);
    let nullifier = crate::dm_gl16::compress16_u32(&null_in);

    let mut cm_out_buf = [0u32; 16];
    cm_out_buf[0] = DOMAIN_POOL_CM;
    cm_out_buf[1] = out_val;
    cm_out_buf[2..6].copy_from_slice(&out_blind);
    cm_out_buf[8..16].copy_from_slice(&rcpt_pk);
    let cm_out = crate::dm_gl16::compress16_u32(&cm_out_buf);

    let h_nc = p2_compress_pair(&nullifier, &cm_out);
    let mut fc_buf = [0u32; 16];
    fc_buf[0] = DOMAIN_POOL_OUT;
    fc_buf[1] = fee;
    fc_buf[8..16].copy_from_slice(ctx_words);
    let h_fc = crate::dm_gl16::compress16_u32(&fc_buf);
    let tx_out_hash = p2_compress_pair(&h_nc, &h_fc);

    (cur.to_vec(), wit, tx_out_hash)
}

/// Build realistic 4-account / 4-tx Full-ZK Operator-Sequenced Balance-Hiding Poseidon2 Merkle Rollup witness + public I/O
/// for `rust_private_rollup.elf` (with 128-bit per-account blinding salts on both `old_root` and `new_root`!).
fn build_private_rollup_io(ctx_words: &[u32; 8]) -> (Vec<u32>, Vec<u32>, [u32; 8]) {
    const DOMAIN_PRIV_LEAF: u32 = 0x5052_4C46;
    const DOMAIN_PRIV_BIND: u32 = 0x5052_424E;
    let compute_salted_root = |bals: &[u32; 4], salts: &[[u32; 4]; 4]| -> [u32; 8] {
        let mut leaves = [[0u32; 8]; 4];
        for i in 0..4 {
            let mut inp = [0u32; 16];
            inp[0] = DOMAIN_PRIV_LEAF;
            inp[1] = i as u32;
            inp[2] = bals[i];
            inp[4..8].copy_from_slice(&salts[i]);
            leaves[i] = crate::dm_gl16::compress16_u32(&inp);
        }
        let n0 = p2_compress_pair(&leaves[0], &leaves[1]);
        let n1 = p2_compress_pair(&leaves[2], &leaves[3]);
        p2_compress_pair(&n0, &n1)
    };

    let init_bals = [500_000u32, 250_000, 125_000, 75_000];
    let old_salts: [[u32; 4]; 4] = [
        [0x1010_0001, 0x2020_0002, 0x3030_0003, 0x4040_0004],
        [0x1111_0011, 0x2222_0022, 0x3333_0033, 0x4444_0044],
        [0x1212_0101, 0x2323_0202, 0x3434_0303, 0x4545_0404],
        [0x1313_1010, 0x2424_2020, 0x3535_3030, 0x4646_4040],
    ];
    let new_salts: [[u32; 4]; 4] = [
        [0xA0A0_0001, 0xB0B0_0002, 0xC0C0_0003, 0xD0D0_0004],
        [0xA1A1_0011, 0xB2B2_0022, 0xC3C3_0033, 0xD4D4_0044],
        [0xA2A2_0101, 0xB3B3_0202, 0xC4C4_0303, 0xD5D5_0404],
        [0xA3A3_1010, 0xB4B4_2020, 0xC5C5_3030, 0xD6D6_4040],
    ];
    let txs: [(u32, u32, u32); 4] = [
        (0, 1, 100_000),
        (1, 2, 150_000),
        (2, 3, 80_000),
        (3, 0, 30_000),
    ];
    let mut final_bals = init_bals;
    let mut wit = Vec::with_capacity(4 + 16 + 12 + 16);
    wit.extend_from_slice(&init_bals);
    for s in &old_salts {
        wit.extend_from_slice(s);
    }
    for &(from, to, amt) in &txs {
        wit.extend_from_slice(&[from, to, amt]);
        final_bals[from as usize] -= amt;
        final_bals[to as usize] += amt;
    }
    for s in &new_salts {
        wit.extend_from_slice(s);
    }

    let old_root = compute_salted_root(&init_bals, &old_salts);
    let new_root = compute_salted_root(&final_bals, &new_salts);
    let mut ctx_in = [0u32; 16];
    ctx_in[0] = DOMAIN_PRIV_BIND;
    ctx_in[1] = 4;
    ctx_in[8..16].copy_from_slice(ctx_words);
    let h_ctx = crate::dm_gl16::compress16_u32(&ctx_in);
    let out_commit = p2_compress_pair(&new_root, &h_ctx);
    (old_root.to_vec(), wit, out_commit)
}

pub fn load_guest_instance(
    which: &str,
    profile_override: Option<InnerProfile>,
) -> (crate::elf::ElfImage, crate::emu::ExecutionTrace, PublicStatement, Vec<[F; N_COLS]>) {
    load_guest_instance_with_ctx(which, profile_override, None)
}

/// Load & emulate a guest ELF with an optional live `CTX` (`[F; 4]`, each `< 2^56`) threaded
/// directly into `emulate_elf_with_ctx` BEFORE trace generation (so `SYSCALL_READ_CTX` guests
/// observe the exact live `CTX`!).
pub fn load_guest_instance_with_ctx(
    which: &str,
    profile_override: Option<InnerProfile>,
    ctx_override: Option<[F; 4]>,
) -> (crate::elf::ElfImage, crate::emu::ExecutionTrace, PublicStatement, Vec<[F; N_COLS]>) {
    use crate::elf::ElfImage;
    use crate::emu::{emulate_elf_with_ctx, pack_sha256_witness};
    use crate::rv32im_air::build_rv32im_trace;

    let expected_sha_abc: [u32; 8] = [
        0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
        0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad,
    ];
    let rust_rollup_init_accts: [(u32, u32); 4] = [
        (100_000, 0),
        (50_000, 0),
        (25_000, 0),
        (10_000, 0),
    ];
    let rust_rollup_final_accts: [(u32, u32); 4] = [
        (77_655, 2),
        (39_950, 1),
        (39_950, 1),
        (27_258, 0),
    ];
    let p2_init_accts: [(u32, u32); 8] = [
        (100_000, 0), (80_000, 0), (60_000, 0), (50_000, 0),
        (40_000, 0), (30_000, 0), (20_000, 0), (10_000, 0),
    ];
    // 8 realistic L2 transfers touching ALL 8 accounts (nonces, rounding fees, conservation)
    let p2_txs: [(u32, u32, u32, u32, u32); 8] = [
        (0, 1, 10_000, 0, 50),  // fee=50,  net=9,950
        (1, 2, 20_000, 0, 25),  // fee=50,  net=19,950
        (2, 3, 15_000, 0, 40),  // fee=60,  net=14,940
        (3, 4, 12_345, 0, 30),  // fee=37,  net=12,308
        (4, 5,  8_000, 0, 50),  // fee=40,  net=7,960
        (5, 6,  7_500, 0, 60),  // fee=45,  net=7,455
        (6, 7,  5_000, 0, 100), // fee=50,  net=4,950
        (7, 0,  2_500, 0, 20),  // fee=5,   net=2,495
    ];
    let mut p2_final_accts = p2_init_accts;
    let mut p2_final_pool = 0u32;
    let mut p2_base_wit: Vec<u32> = Vec::with_capacity(18 + 5 * 8);
    p2_base_wit.push(0); // old_fee_pool
    for &(b, n) in &p2_init_accts {
        p2_base_wit.push(b);
        p2_base_wit.push(n);
    }
    p2_base_wit.push(p2_txs.len() as u32);
    for &(from, to, amt, exp_n, fee_bps) in &p2_txs {
        p2_base_wit.extend_from_slice(&[from, to, amt, exp_n, fee_bps]);
        let prod = amt * fee_bps;
        let mut fee = prod / 10_000;
        if prod % 10_000 >= 5_000 && fee < amt {
            fee += 1;
        }
        p2_final_accts[from as usize].0 -= amt;
        p2_final_accts[from as usize].1 += 1;
        p2_final_accts[to as usize].0 += amt - fee;
        p2_final_pool += fee;
    }

    let ctx = ctx_override.unwrap_or([
        F(0x1111_2222_3333),
        F(0x4444_5555_6666),
        F(0x7777_8888_9999),
        F(0xaaaa_bbbb_cccc),
    ]);
    let ctx_u64 = [ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0];
    let ctx_words = crate::emu::ctx_limbs_to_u32_words(&ctx_u64);
    let mut expected_p2_out: Option<[u32; 8]> = None;

    let (is_rust, elf_name, pub_in, priv_wit, default_prof): (bool, &str, Vec<u32>, Vec<u32>, InnerProfile) = match which {
        "fib" | "fibonacci" => (false, "fibonacci.elf", vec![10], vec![], InnerProfile::L0A_M16),
        "rollup" | "rollup_transfer" => (
            false,
            "rollup_transfer.elf",
            vec![100_000, 50_000, 25_000, 10_000, 50, 10_000],
            vec![3, 0, 1, 10_000, 1, 2, 20_000, 2, 3, 5_000],
            InnerProfile::L0A_M16,
        ),
        "sha256" | "sha256_preimage" => (
            false,
            "sha256_preimage.elf",
            vec![],
            pack_sha256_witness(b"abc"),
            InnerProfile::L0B_M20_LB6,
        ),
        "rust_sha256" => (
            true,
            "rust_sha256.elf",
            expected_sha_abc.to_vec(),
            pack_sha256_witness(b"abc"),
            InnerProfile::L0B_M20_LB6,
        ),
        "rust_rollup_compact" => (
            true,
            "rust_rollup_compact.elf",
            compute_rust_rollup_compact_root(&rust_rollup_init_accts, 0),
            vec![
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
            ],
            InnerProfile::L0B_M20_LB6,
        ),
        "rust_rollup_p2" => {
            let old_sr = compute_p2_rollup_state_root(&p2_init_accts, 0);
            let new_sr = compute_p2_rollup_state_root(&p2_final_accts, p2_final_pool);
            expected_p2_out = Some(p2_compress_pair(&new_sr, &ctx_words));
            (true, "rust_rollup_p2.elf", old_sr.to_vec(), p2_base_wit, InnerProfile::L0B_1TREE_P2)
        }
        "rust_rollup_pq_signed" => {
            let old_sr = compute_p2_rollup_state_root_paired(&p2_init_accts, 0);
            let new_sr = compute_p2_rollup_state_root_paired(&p2_final_accts, p2_final_pool);
            let (old_root, wit, new_root) =
                build_pq_signed_rollup_io(&old_sr, &new_sr, &ctx_words, &p2_base_wit);
            expected_p2_out = Some(new_root);
            (true, "rust_rollup_pq_signed.elf", old_root, wit, InnerProfile::L0B_1TREE_P2)
        }
        "private_pool" | "rust_private_pool" => {
            let (pub_in, wit, exp_out) = build_private_pool_io(&ctx_words);
            expected_p2_out = Some(exp_out);
            (true, "rust_private_pool.elf", pub_in, wit, InnerProfile::L0B_M19_ZK_P2)
        }
        "private_rollup" | "rust_private_rollup" => {
            let (pub_in, wit, exp_out) = build_private_rollup_io(&ctx_words);
            expected_p2_out = Some(exp_out);
            (true, "rust_private_rollup.elf", pub_in, wit, InnerProfile::L0B_M19_ZK_P2)
        }
        other => panic!(
            "unknown guest '{}': expected 'fib', 'rollup', 'sha256', 'rust_sha256', 'rust_rollup_compact', 'rust_rollup_p2', 'rust_rollup_pq_signed', 'private_pool', or 'private_rollup'",
            other
        ),
    };

    let profile = profile_override.unwrap_or(default_prof);
    let path = if is_rust {
        default_rust_guests_dir().join(elf_name)
    } else {
        default_guests_dir().join(elf_name)
    };
    let elf = ElfImage::from_file(&path).unwrap_or_else(|e| panic!("load {}: {}", path.display(), e));
    let exec = emulate_elf_with_ctx(&elf, &pub_in, &priv_wit, &ctx_u64, 100_000)
        .unwrap_or_else(|e| panic!("emulate {}: {}", elf_name, e));
    assert_eq!(exec.exit_code, 0, "{} exited with {}", elf_name, exec.exit_code);

    // Extra NIST FIPS 180-4 / rollup digest sanity checks
    if elf_name == "sha256_preimage.elf" || elf_name == "rust_sha256.elf" {
        for (i, &w) in expected_sha_abc.iter().enumerate() {
            assert_eq!(exec.pub_outputs.get(&(i as u32)), Some(&w), "SHA-256('abc') word {} mismatch", i);
        }
    } else if elf_name == "rust_rollup_compact.elf" {
        let expected_new = compute_rust_rollup_compact_root(&rust_rollup_final_accts, 187);
        for (i, &w) in expected_new.iter().enumerate() {
            assert_eq!(exec.pub_outputs.get(&(i as u32)), Some(&w), "rust_rollup_compact new_root[{}] mismatch", i);
        }
    } else if let Some(exp_out) = expected_p2_out {
        for (i, &w) in exp_out.iter().enumerate() {
            assert_eq!(exec.pub_outputs.get(&(i as u32)), Some(&w), "{} pub_out[{}] mismatch", elf_name, i);
        }
    }

    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        profile,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx,
    )
    .unwrap();
    let trace = build_rv32im_trace(&elf, &exec, &stmt);
    (elf, exec, stmt, trace)
}

// ===================================================================== Comprehensive Test Suite

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rv32im_air::{verify_trace_direct, verify_zerocheck_degree, C_PC};
    use std::time::Instant;

    #[test]
    fn test_l0a_fibonacci_and_rollup_degree_and_zk_blinding() {
        for prog in ["fib", "rollup"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog, Some(InnerProfile::L0A_M16));
            verify_trace_direct(&trace, &stmt).expect("direct trace verify failed");
            verify_zerocheck_degree(&trace, &stmt).expect("zerocheck degree audit failed");

            let cfg = InnerWhirConfig::dev_pow8(InnerProfile::L0A_M16);
            let tp = Instant::now();
            let proof1 = prove_inner_rv32(&trace, &stmt, 0x1111_2222_3333_4444, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

            let raw = proof1.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes failed");
            assert_eq!(proof1, dec);

            let tv = Instant::now();
            let vt1 = verify_inner_rv32(&dec, &stmt, &cfg).expect("honest L0a verify failed");
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            eprintln!(
                "[L0a-M16 {} dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={}",
                prog, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                raw.len(), prove_ms, verify_ms, vt1.total_dm_gl16_perms,
            );

            // Critic 1 Full B1-B3 ZK Blinding Test!
            // Prove the EXACT SAME ELF + witness with a second fresh seed and verify:
            //   1. Layer-0 (pl0, ql0, pr0, qr0) are ALL completely different!
            //   2. Even the RATIONAL RATIOS pl0/ql0, pr0/qr0, AND ql0/qr0 are completely different!
            //      (Proving neither the left-half rational sum NOR the denominator ratio leaks!)
            //   3. Every GKR4 layer's Libra h_mask, v_mask, and sumcheck polynomial is randomized!
            //   4. Tree roots, col_eval, next_eval, ZC/SH sumchecks, and a_final are all randomized!
            let proof2 = prove_inner_rv32(&trace, &stmt, 0x9999_8888_7777_6666, &cfg, ProofDefect::None);
            let vt2 = verify_inner_rv32(&proof2, &stmt, &cfg).expect("seed2 verify failed");

            assert_ne!(proof1.rt0_in, proof2.rt0_in);
            assert_ne!(proof1.mid_roots, proof2.mid_roots);
            assert_ne!(proof1.gkr4.pl0, proof2.gkr4.pl0, "ZK FAIL: pl0 leaked!");
            assert_ne!(proof1.gkr4.ql0, proof2.gkr4.ql0, "ZK FAIL: ql0 leaked!");
            assert_ne!(proof1.gkr4.pr0, proof2.gkr4.pr0, "ZK FAIL: pr0 leaked!");
            assert_ne!(proof1.gkr4.qr0, proof2.gkr4.qr0, "ZK FAIL: qr0 leaked!");

            // Check rational ratios pl0/ql0, pr0/qr0, ql0/qr0!
            let ratio_l1 = proof1.gkr4.pl0.mul(proof1.gkr4.ql0.inv());
            let ratio_l2 = proof2.gkr4.pl0.mul(proof2.gkr4.ql0.inv());
            assert_ne!(ratio_l1, ratio_l2, "ZK FAIL: pl0/ql0 ratio is deterministic (unblinded)!");
            let ratio_r1 = proof1.gkr4.pr0.mul(proof1.gkr4.qr0.inv());
            let ratio_r2 = proof2.gkr4.pr0.mul(proof2.gkr4.qr0.inv());
            assert_ne!(ratio_r1, ratio_r2, "ZK FAIL: pr0/qr0 ratio is deterministic (unblinded)!");
            let den_ratio1 = proof1.gkr4.ql0.mul(proof1.gkr4.qr0.inv());
            let den_ratio2 = proof2.gkr4.ql0.mul(proof2.gkr4.qr0.inv());
            assert_ne!(den_ratio1, den_ratio2, "ZK FAIL: ql0/qr0 denominator ratio leaked!");

            // Check Libra GKR4 sumcheck polynomials are completely independent
            for k in 0..InnerProfile::L0A_M16.gkr4_layers() {
                assert_ne!(proof1.gkr4.layers[k].h_mask, proof2.gkr4.layers[k].h_mask);
                assert_ne!(proof1.gkr4.layers[k].v_mask, proof2.gkr4.layers[k].v_mask);
                assert_ne!(proof1.gkr4.layers[k].sc_polys[0], proof2.gkr4.layers[k].sc_polys[0]);
            }
            assert_ne!(proof1.h_zc, proof2.h_zc);
            assert_ne!(proof1.zc_sc[0], proof2.zc_sc[0]);
            assert_ne!(proof1.h_sh, proof2.h_sh);
            assert_ne!(proof1.sh_sc[0], proof2.sh_sc[0]);
            assert_ne!(proof1.col_eval, proof2.col_eval);
            assert_ne!(proof1.next_eval, proof2.next_eval);
            assert_ne!(proof1.a_final, proof2.a_final);
            assert_eq!(vt1.total_dm_gl16_perms, vt2.total_dm_gl16_perms);
        }
    }

    #[test]
    fn test_l0b_sha256_preimage_4810_cycles() {
        let (_elf, exec, stmt, trace) = load_guest_instance("sha256", Some(InnerProfile::L0B_M20));
        assert_eq!(exec.steps.len(), 4810, "expected 4,810 cycles for sha256_preimage('abc')");
        verify_trace_direct(&trace, &stmt).expect("L0b direct trace verify failed");

        let cfg = InnerWhirConfig::dev_pow8(InnerProfile::L0B_M20);
        let tp = Instant::now();
        let proof = prove_inner_rv32(&trace, &stmt, 0xCAFE_BABE_1234_5678, &cfg, ProofDefect::None);
        let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

        let raw = proof.to_bytes();
        let dec = InnerRv32Proof::from_bytes(&raw).expect("L0b from_bytes failed");
        assert_eq!(proof, dec);

        let tv = Instant::now();
        let vt = verify_inner_rv32(&dec, &stmt, &cfg).expect("honest L0b sha256 verify failed");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

        assert_eq!(vt.profile, InnerProfile::L0B_M20);
        assert_eq!(vt.gkr4.layers, 8);
        assert_eq!(vt.alphas.len(), 3);
        assert_eq!(vt.query_traces.len(), 3);

        // Quick tamper check on L0b (final tree + OOD + pub_out)
        {
            let mut bad_stmt = stmt.clone();
            bad_stmt.pub_outputs[0].1 ^= 1;
            assert!(verify_inner_rv32(&dec, &bad_stmt, &cfg).is_err());
        }
        {
            let mut bad = proof.clone();
            bad.mid_ood_y[1] = bad.mid_ood_y[1].add(EF::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err());
        }
        {
            let mut bad = proof.clone();
            bad.tree_ef_openings[1][0].sibs[10][0][0] =
                bad.tree_ef_openings[1][0].sibs[10][0][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err());
        }

        eprintln!(
            "[L0b-M20 sha256 dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={}",
            exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
            raw.len(), prove_ms, verify_ms, vt.total_dm_gl16_perms,
        );
    }

    #[test]
    fn test_16_adversarial_proof_defects_and_trace_mutations() {
        let (_elf, _exec, stmt, trace) = load_guest_instance("rollup", Some(InnerProfile::L0A_M16));
        let cfg = InnerWhirConfig::dev_pow8(InnerProfile::L0A_M16);
        let proof = prove_inner_rv32(&trace, &stmt, 42, &cfg, ProofDefect::None);
        assert!(verify_inner_rv32(&proof, &stmt, &cfg).is_ok());

        // 1-6: Statement tampers
        {
            let mut s = stmt.clone();
            s.prog_hash_gl16[0] = s.prog_hash_gl16[0].add(F::ONE);
            assert!(verify_inner_rv32(&proof, &s, &cfg).is_err(), "defect 1: PROG_HASH_GL16");
        }
        {
            let mut s = stmt.clone();
            s.pc_init = s.pc_init.wrapping_add(4);
            assert!(verify_inner_rv32(&proof, &s, &cfg).is_err(), "defect 2: pc_init");
        }
        {
            let mut s = stmt.clone();
            s.exit_code = 1;
            assert!(verify_inner_rv32(&proof, &s, &cfg).is_err(), "defect 3: exit_code");
        }
        {
            let mut s = stmt.clone();
            s.pub_outputs[0].1 = s.pub_outputs[0].1.wrapping_add(1);
            assert!(verify_inner_rv32(&proof, &s, &cfg).is_err(), "defect 4: pub_out");
        }
        {
            let mut s = stmt.clone();
            s.ctx[0] = s.ctx[0].add(F::ONE);
            assert!(verify_inner_rv32(&proof, &s, &cfg).is_err(), "defect 5: ctx");
        }
        // 6-13: Proof defect injections via prover
        for (label, def) in [
            ("GkrSumcheck", ProofDefect::GkrSumcheck),
            ("GkrLayer0ZeroDenom", ProofDefect::GkrLayer0ZeroDenom),
            ("GkrChildBoundary", ProofDefect::GkrChildBoundary),
            ("GkrLibraMaskEval", ProofDefect::GkrLibraMaskEval),
            ("ZcRound", ProofDefect::ZcRound),
            ("AirCol", ProofDefect::AirCol),
            ("ShRound", ProofDefect::ShRound),
            ("PowFold", ProofDefect::PowFold),
            ("PowQuery", ProofDefect::PowQuery),
            ("OodVal", ProofDefect::OodVal),
            ("MerkleLeaf0", ProofDefect::MerkleLeaf0),
            ("MerkleSibling0", ProofDefect::MerkleSibling0),
            ("MerkleSiblingLast", ProofDefect::MerkleSiblingLast),
        ] {
            let bad = prove_inner_rv32(&trace, &stmt, 42, &cfg, def);
            assert!(
                verify_inner_rv32(&bad, &stmt, &cfg).is_err(),
                "adversarial ProofDefect '{}' was wrongly accepted!",
                label
            );
        }

        // 14-16: Direct witness trace mutations (PC corruption, register value corruption, broken B2 pair!)
        {
            let mut bad_tr = trace.clone();
            bad_tr[5][C_PC] = bad_tr[5][C_PC].add(F(4));
            assert!(verify_trace_direct(&bad_tr, &stmt).is_err(), "mutated PC accepted by direct trace");
            let bad_p = prove_inner_rv32(&bad_tr, &stmt, 42, &cfg, ProofDefect::None);
            assert!(verify_inner_rv32(&bad_p, &stmt, &cfg).is_err(), "mutated PC proof accepted!");
        }
        {
            let mut bad_tr = trace.clone();
            bad_tr[10][crate::rv32im_air::C_NEW_RD] = bad_tr[10][crate::rv32im_air::C_NEW_RD].add(F::ONE);
            assert!(verify_trace_direct(&bad_tr, &stmt).is_err(), "mutated NEW_RD accepted");
            let bad_p = prove_inner_rv32(&bad_tr, &stmt, 42, &cfg, ProofDefect::None);
            assert!(verify_inner_rv32(&bad_p, &stmt, &cfg).is_err(), "mutated NEW_RD proof accepted!");
        }
        {
            // Tamper a_final directly on serialized proof
            let mut bad_p = proof.clone();
            bad_p.a_final[0] = bad_p.a_final[0].add(EF::ONE);
            assert!(verify_inner_rv32(&bad_p, &stmt, &cfg).is_err(), "tampered a_final accepted!");
        }
    }

    #[test]
    fn test_l0b_lb6_sha256_preimage_cap3_rt_elf_and_tampers() {
        let spec = L0bLb6Spec::canonical();
        assert_eq!(spec.m_w, 20);
        assert_eq!(spec.m_elf, 16);
        assert_eq!(spec.lb0, 6);
        assert_eq!(spec.k_w, [5, 4, 4]);
        assert_eq!(spec.k_elf, 1);
        assert_eq!(spec.ds, [1, 1]);
        assert_eq!(spec.q, [41, 26, 19]);
        assert_eq!(spec.m_final, 7);
        assert_eq!(spec.tree_h, [21, 21, 20]);
        assert_eq!(spec.merkle3_depth, [14, 14, 13]);
        assert_eq!(spec.cap_d3, 3);
        assert_eq!(spec.cap_len, 27);
        assert_eq!(spec.merkle_steps, [11, 11, 10]);
        assert_eq!(spec.elf_tree_h, 21);
        assert_eq!(spec.elf_merkle_steps, 11);
        assert_eq!(spec.elf_leaf_elems, 2);

        let (_elf, exec, stmt, trace) = load_guest_instance("sha256", Some(InnerProfile::L0B_M20_LB6));
        assert_eq!(exec.steps.len(), 4810);
        assert!(stmt.rt_elf.is_some());
        verify_trace_direct(&trace, &stmt).expect("L0b-lb6 direct trace verify failed");
        verify_zerocheck_degree(&trace, &stmt).expect("L0b-lb6 zerocheck degree audit failed");

        let cfg = InnerWhirConfig::dev_pow8_l0b_lb6();
        let tp = Instant::now();
        let proof = prove_inner_rv32(&trace, &stmt, 0xCAFE_BABE_1234_5678, &cfg, ProofDefect::None);
        let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

        let raw = proof.to_bytes();
        let dec = InnerRv32Proof::from_bytes(&raw).expect("L0b-lb6 from_bytes failed");
        assert_eq!(proof, dec);

        let tv = Instant::now();
        let vt = verify_inner_rv32(&dec, &stmt, &cfg).expect("honest L0b-lb6 verify failed");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

        assert_eq!(vt.profile, InnerProfile::L0B_M20_LB6);
        assert_eq!(vt.cap_d3, 3);
        assert!(vt.use_rt_elf);
        assert_eq!(vt.gkr4.layers, 8);
        assert_eq!(vt.alphas.len(), 3);
        assert_eq!(vt.query_traces.len(), 3);
        assert_eq!(vt.elf_query_traces.len(), 41);
        assert_eq!(vt.cap_root_perms.len(), 4 * 13); // 4 trees × 13 compress3 perms per 27-digest cap!
        // Critic 1 M3: verify every query decomposed ALL total_depth trits (including cap_d3 top trits!)
        for q in &vt.query_traces[0] {
            assert_eq!(q.merkle_trits.len(), 14);
            assert_eq!(q.merkle_perms.len(), 11);
        }
        for q in &vt.elf_query_traces {
            assert_eq!(q.merkle_trits.len(), 14);
            assert_eq!(q.merkle_perms.len(), 11);
            assert_eq!(q.leaf_perms.len(), 1);
        }
        for q in &vt.query_traces[1] {
            assert_eq!(q.merkle_trits.len(), 14);
            assert_eq!(q.merkle_perms.len(), 11);
        }
        for q in &vt.query_traces[2] {
            assert_eq!(q.merkle_trits.len(), 13);
            assert_eq!(q.merkle_perms.len(), 10);
        }

        eprintln!(
            "[L0b-M20-lb6 sha256 dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | witness_perms={} elf_perms={} total_perms={}",
            exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
            raw.len(), prove_ms, verify_ms,
            vt.witness_dm_gl16_perms, vt.elf_dm_gl16_perms, vt.total_dm_gl16_perms,
        );

        // Full B1-B3 ZK blinding check on L0b-M20-lb6: fresh seed randomizes witness & GKR while keeping public rt_elf identical!
        let proof2 = prove_inner_rv32(&trace, &stmt, 0x9999_8888_7777_6666, &cfg, ProofDefect::None);
        let vt2 = verify_inner_rv32(&proof2, &stmt, &cfg).expect("L0b-lb6 seed2 verify failed");
        assert_eq!(proof.rt_elf, proof2.rt_elf);
        assert_eq!(proof.cap_elf, proof2.cap_elf);
        assert_ne!(proof.rt0_in, proof2.rt0_in);
        assert_ne!(proof.cap0, proof2.cap0);
        assert_ne!(proof.gkr4.pl0, proof2.gkr4.pl0);
        assert_ne!(proof.gkr4.ql0, proof2.gkr4.ql0);
        assert_ne!(proof.a_final, proof2.a_final);
        assert_eq!(vt.total_dm_gl16_perms, vt2.total_dm_gl16_perms);

        // Comprehensive Mutation / Tamper Tests (ALL MUST BE REJECTED!)
        {
            // 1. Tamper rt_elf
            let mut bad = proof.clone();
            bad.rt_elf.as_mut().unwrap()[0] = bad.rt_elf.unwrap()[0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered rt_elf accepted!");
        }
        {
            // 2. Tamper pc_init
            let mut bad_stmt = stmt.clone();
            bad_stmt.pc_init = bad_stmt.pc_init.wrapping_add(4);
            assert!(verify_inner_rv32(&proof, &bad_stmt, &cfg).is_err(), "tampered pc_init accepted!");
        }
        {
            // 3. Tamper elf_max_addr
            let mut bad = proof.clone();
            bad.elf_max_addr = bad.elf_max_addr.wrapping_add(4);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered elf_max_addr accepted!");
        }
        {
            // 4. Tamper n_elf_init
            let mut bad = proof.clone();
            bad.n_elf_init += 1;
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered n_elf_init accepted!");
        }
        {
            // 5. Tamper cap0 digest (Critic 1 M3)
            let mut bad = proof.clone();
            bad.cap0[13][0] = bad.cap0[13][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered cap0 accepted!");
        }
        {
            // 6. Tamper cap_elf digest (Critic 1 M3)
            let mut bad = proof.clone();
            bad.cap_elf[7][0] = bad.cap_elf[7][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered cap_elf accepted!");
        }
        {
            // 7. Tamper mid_caps[0] digest (Critic 1 M3)
            let mut bad = proof.clone();
            bad.mid_caps[0][5][0] = bad.mid_caps[0][5][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered mid_caps[0] accepted!");
        }
        {
            // 8. Tamper ctx
            let mut bad_stmt = stmt.clone();
            bad_stmt.ctx[2] = bad_stmt.ctx[2].add(F::ONE);
            assert!(verify_inner_rv32(&proof, &bad_stmt, &cfg).is_err(), "tampered ctx accepted!");
        }
        {
            // 9. Tamper a_final
            let mut bad = proof.clone();
            bad.a_final[0] = bad.a_final[0].add(EF::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered a_final accepted!");
        }
        {
            // 10. Tamper Tree 0 witness leaf
            let mut bad = proof.clone();
            bad.tree0_openings[0].leaf[0] = bad.tree0_openings[0].leaf[0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered tree0 leaf accepted!");
        }
        {
            // 11. Tamper Tree_elf leaf
            let mut bad = proof.clone();
            bad.tree_elf_openings[0].leaf[0] = bad.tree_elf_openings[0].leaf[0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered tree_elf leaf accepted!");
        }
        {
            // 12. Tamper Tree_elf sibling
            let mut bad = proof.clone();
            bad.tree_elf_openings[0].sibs[3][0][0] =
                bad.tree_elf_openings[0].sibs[3][0][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered tree_elf sib accepted!");
        }
        {
            // 13. Tamper elf_eval
            let mut bad = proof.clone();
            bad.elf_eval.as_mut().unwrap()[2] = bad.elf_eval.unwrap()[2].add(EF::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered elf_eval accepted!");
        }
        {
            // 14. Tamper sigma_shift_elf
            let mut bad = proof.clone();
            bad.sigma_shift_elf = Some(bad.sigma_shift_elf.unwrap().add(EF::ONE));
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered sigma_shift_elf accepted!");
        }
        {
            // 15. Tamper Tree 0 sibling
            let mut bad = proof.clone();
            bad.tree0_openings[0].sibs[5][1][0] =
                bad.tree0_openings[0].sibs[5][1][0].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered tree0 sib accepted!");
        }
        {
            // 16. Tamper final tree sibling
            let mut bad = proof.clone();
            bad.tree_ef_openings[1][0].sibs[7][0][2] =
                bad.tree_ef_openings[1][0].sibs[7][0][2].add(F::ONE);
            assert!(verify_inner_rv32(&bad, &stmt, &cfg).is_err(), "tampered final sib accepted!");
        }
    }

    /// Profiles without a trap constraint must refuse programs that contain EBREAK or UNIMP.
    #[test]
    fn test_profiles_without_trap_constraint_refuse_trap_instructions() {
        use crate::elf::ElfImage;
        use std::collections::BTreeMap;
        let elf_with = |last: u32| {
            // addi a0,x0,0 ; addi a7,x0,0 ; ecall ; <last>
            let words: BTreeMap<u32, u32> = [0x0000_0513u32, 0x0000_0893, 0x0000_0073, last]
                .iter()
                .enumerate()
                .map(|(i, &w)| (0x1000 + 4 * i as u32, w))
                .collect();
            ElfImage {
                pc_init: 0x1000,
                segments: Vec::new(),
                init_words: words.clone(),
                code_words: words,
                prog_hash: [0u8; 32],
            }
        };
        let stmt = |last, profile| {
            PublicStatement::from_elf_and_io(&elf_with(last), profile, &[], &BTreeMap::new(), 0, [F::ZERO; 4])
        };
        assert!(!InnerProfile::L0A_M16.forbid_trap() && InnerProfile::L0B_1TREE_LB9_2R.forbid_trap());
        for trap in [0x0010_0073, 0xc000_1073] {
            assert!(stmt(trap, InnerProfile::L0A_M16).is_err());
            assert!(stmt(trap, InnerProfile::L0B_1TREE_LB9_2R).is_ok());
        }
        assert!(stmt(0x0000_0013, InnerProfile::L0A_M16).is_ok()); // NOP
    }

    /// The loader refuses two PT_LOAD segments that cover the same address.
    #[test]
    fn test_loader_refuses_overlapping_segments() {
        use crate::elf::ElfImage;
        let elf = |second_vaddr: u32| {
            let mut b = vec![0u8; 52 + 2 * 32 + 8];
            b[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 1, 1, 1]);
            let mut put = |off: usize, v: &[u8]| b[off..off + v.len()].copy_from_slice(v);
            put(16, &2u16.to_le_bytes()); // ET_EXEC
            put(18, &243u16.to_le_bytes()); // EM_RISCV
            put(20, &1u32.to_le_bytes());
            put(24, &0x1000u32.to_le_bytes()); // entry
            put(28, &52u32.to_le_bytes()); // phoff
            put(40, &52u16.to_le_bytes());
            put(42, &32u16.to_le_bytes());
            put(44, &2u16.to_le_bytes());
            for (i, vaddr) in [0x1000u32, second_vaddr].into_iter().enumerate() {
                let words = [1u32, 116 + 4 * i as u32, vaddr, vaddr, 4, 4, 5, 4];
                for (j, w) in words.iter().enumerate() {
                    put(52 + 32 * i + 4 * j, &w.to_le_bytes());
                }
            }
            put(116, &0x0000_0013u32.to_le_bytes());
            put(120, &0x0000_0013u32.to_le_bytes());
            ElfImage::parse(&b)
        };
        elf(0x1004).expect("adjacent segments are fine");
        assert!(elf(0x1000).unwrap_err().contains("Overlapping"));
    }

    #[test]
    fn test_syscall_read_ctx_and_unreachable_trap_and_large_rom_400() {
        use crate::elf::{ElfImage, ElfSegment, PF_R, PF_X};
        use crate::emu::{
            ctx_limbs_to_u32_words, decode_rv32im, emulate_elf_with_ctx, Op,
            SYSCALL_HALT, SYSCALL_READ_CTX_BASE, SYSCALL_READ_PUB, SYSCALL_WRITE_OUT,
        };
        use crate::rv32im_air::{build_rv32im_trace, C_F_ARITH, C_S1};
        use std::collections::BTreeMap;

        // 1. Verify UNIMP (0xc0001073) & EBREAK (0x00100073) decode to Op::Trap
        assert_eq!(decode_rv32im(0xc000_1073).unwrap().op, Op::Trap);
        assert_eq!(decode_rv32im(0x0010_0073).unwrap().op, Op::Trap);

        // Helpers to encode RV32I ADDI / ECALL / NOP
        let enc_addi = |rd: u32, rs1: u32, imm: i32| -> u32 {
            (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x13
        };
        let ecall: u32 = 0x0000_0073;
        let nop: u32 = enc_addi(0, 0, 0);
        let unimp: u32 = 0xc000_1073;
        let ebreak: u32 = 0x0010_0073;

        // Build synthetic guest program that:
        //   - Reads all 8 ctx u32 words via SYSCALL_READ_PUB(a0 = 8..15)
        //   - Writes each ctx word to public output slot 0..7 via SYSCALL_WRITE_OUT(a0 = j, a1 = word)
        //   - Cleanly HALTs with exit_code = 0
        //   - Followed by unreachable UNIMP + EBREAK + 400 NOPs (> MAX_ROM = 320!) in .text
        let mut instrs: Vec<u32> = Vec::new();
        for j in 0u32..8 {
            // a7 = SYSCALL_READ_PUB (1), a0 = 8 + j
            instrs.push(enc_addi(17, 0, SYSCALL_READ_PUB as i32));
            instrs.push(enc_addi(10, 0, (SYSCALL_READ_CTX_BASE + j) as i32));
            instrs.push(ecall); // returns ctx_word[j] in a0 (x10)
            // a1 = a0, a0 = j, a7 = SYSCALL_WRITE_OUT (3)
            instrs.push(enc_addi(11, 10, 0));
            instrs.push(enc_addi(10, 0, j as i32));
            instrs.push(enc_addi(17, 0, SYSCALL_WRITE_OUT as i32));
            instrs.push(ecall);
        }
        // HALT(0)
        instrs.push(enc_addi(10, 0, 0));
        instrs.push(enc_addi(17, 0, SYSCALL_HALT as i32));
        instrs.push(ecall);
        // Unreachable trap block (Rust/LLVM style) + 400 NOPs lifting ROM > 320!
        let trap_pc_offset = instrs.len() as u32 * 4;
        instrs.push(unimp);
        instrs.push(ebreak);
        for _ in 0..400 {
            instrs.push(nop);
        }

        let base_pc: u32 = 0x1000;
        let mut code_words = BTreeMap::new();
        let mut init_words = BTreeMap::new();
        for (i, &w) in instrs.iter().enumerate() {
            let addr = base_pc + (i as u32) * 4;
            code_words.insert(addr, w);
            init_words.insert(addr, w);
        }
        assert!(code_words.len() > 400, "ROM must exceed legacy MAX_ROM=320");
        let elf = ElfImage {
            pc_init: base_pc,
            segments: vec![ElfSegment {
                vaddr: base_pc,
                filesz: (instrs.len() * 4) as u32,
                memsz: (instrs.len() * 4) as u32,
                flags: PF_R | PF_X,
                data: Vec::new(),
            }],
            init_words,
            code_words,
            prog_hash: [0x5Au8; 32],
        };

        // 2. Verify executing UNIMP directly fails emulation cleanly
        let mut trap_elf = elf.clone();
        trap_elf.pc_init = base_pc + trap_pc_offset;
        assert!(
            emulate_elf_with_ctx(&trap_elf, &[], &[], &[0; 4], 100).is_err(),
            "executing UNIMP must error in emulator!"
        );
        trap_elf.pc_init = base_pc + trap_pc_offset + 4;
        assert!(
            emulate_elf_with_ctx(&trap_elf, &[], &[], &[0; 4], 100).is_err(),
            "executing EBREAK must error in emulator!"
        );

        // 3. Honest execution reading all 4 × 56-bit ctx limbs via SYSCALL_READ_CTX
        let ctx_u64 = [
            0x0012_3456_789A_BCDE,
            0x00FE_DCBA_9876_5432,
            0x0011_2233_4455_6677,
            0x00AA_BBCC_DDEE_FF01,
        ];
        let ctx_f = [F(ctx_u64[0]), F(ctx_u64[1]), F(ctx_u64[2]), F(ctx_u64[3])];
        let expected_ctx_words = ctx_limbs_to_u32_words(&ctx_u64);

        let exec = emulate_elf_with_ctx(&elf, &[], &[], &ctx_u64, 10_000)
            .expect("emulate_elf_with_ctx failed");
        assert_eq!(exec.exit_code, 0);
        for j in 0..8 {
            assert_eq!(
                exec.pub_outputs.get(&(j as u32)),
                Some(&expected_ctx_words[j]),
                "ctx word {} mismatch",
                j
            );
        }

        let stmt = PublicStatement::from_elf_and_io(
            &elf,
            InnerProfile::L0B_M20_LB6,
            &[],
            &exec.pub_outputs,
            exec.exit_code,
            ctx_f,
        )
        .expect("from_elf_and_io with ROM > 400 and UNIMP/EBREAK failed");
        let trace = build_rv32im_trace(&elf, &exec, &stmt);
        verify_trace_direct(&trace, &stmt).expect("SYSCALL_READ_CTX direct trace verify failed");

        // 4. Verify AIR forbids Op::Trap (f_sys == 1, s1 == 1) on an active row
        {
            let mut bad_trace = trace.clone();
            // Turn row 0 into f_sys=1 (all f_arith..f_mem = 0), s1=1 (Op::Trap!)
            for col in C_F_ARITH..(C_F_ARITH + 7) {
                bad_trace[0][col] = F::ZERO;
            }
            bad_trace[0][C_S1] = F::ONE;
            assert!(
                verify_trace_direct(&bad_trace, &stmt).is_err(),
                "forged Op::Trap execution row must fail AIR!"
            );
        }

        // 5. Full prove + verify + ctx tamper check under L0B_M20_LB6
        let cfg = InnerWhirConfig::dev_pow8_l0b_lb6();
        let proof = prove_inner_rv32(&trace, &stmt, 0xDEAD_BEEF_CAFE_0001, &cfg, ProofDefect::None);
        let vt = verify_inner_rv32(&proof, &stmt, &cfg)
            .expect("SYSCALL_READ_CTX + large ROM L0b-lb6 verify failed");
        assert_eq!(vt.profile, InnerProfile::L0B_M20_LB6);

        let mut bad_stmt = stmt.clone();
        bad_stmt.ctx[1] = F(ctx_u64[1] ^ 1);
        assert!(
            verify_inner_rv32(&proof, &bad_stmt, &cfg).is_err(),
            "tampered ctx in SYSCALL_READ_CTX proof was accepted!"
        );
    }

    #[test]
    fn test_l0b_lb6_rust_sha256_and_rollup_compact() {
        for prog in ["rust_sha256", "rust_rollup_compact"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog, Some(InnerProfile::L0B_M20_LB6));
            verify_trace_direct(&trace, &stmt).unwrap_or_else(|e| panic!("{prog} direct trace failed: {e}"));
            let cfg = InnerWhirConfig::dev_pow8_l0b_lb6();
            let tp = Instant::now();
            let proof = prove_inner_rv32(&trace, &stmt, 0x5255_5354_0000_0001, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let raw = proof.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes failed");
            assert_eq!(proof, dec);
            let tv = Instant::now();
            let vt = verify_inner_rv32(&dec, &stmt, &cfg)
                .unwrap_or_else(|e| panic!("{prog} L0B_M20_LB6 verify failed: {e}"));
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
            eprintln!(
                "[L0b-M20-lb6 {} dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={} (wit={} elf={})",
                prog, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                raw.len(), prove_ms, verify_ms,
                vt.total_dm_gl16_perms, vt.witness_dm_gl16_perms, vt.elf_dm_gl16_perms,
            );
        }
    }

    #[test]
    fn test_l0b_lb7_all_three_elfs() {
        for prog in ["sha256", "rust_sha256", "rust_rollup_compact"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog, Some(InnerProfile::L0B_M20_LB7));
            verify_trace_direct(&trace, &stmt).unwrap_or_else(|e| panic!("{prog} direct trace failed: {e}"));
            let cfg = InnerWhirConfig::dev_pow8_l0b_lb7();
            let tp = Instant::now();
            let proof = prove_inner_rv32(&trace, &stmt, 0x3342_4C42_3700_0001, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let raw = proof.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes failed");
            assert_eq!(proof, dec);
            let tv = Instant::now();
            let vt = verify_inner_rv32(&dec, &stmt, &cfg)
                .unwrap_or_else(|e| panic!("{prog} L0B_M20_LB7 verify failed: {e}"));
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
            eprintln!(
                "[L0b-M20-lb7 {} dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={} (wit={} elf={})",
                prog, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                raw.len(), prove_ms, verify_ms,
                vt.total_dm_gl16_perms, vt.witness_dm_gl16_perms, vt.elf_dm_gl16_perms,
            );
        }
    }

    #[test]
    fn test_l0b_lb9_2r_all_three_elfs() {
        for prog in ["sha256", "rust_sha256", "rust_rollup_compact"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog, Some(InnerProfile::L0B_M20_LB9_2R));
            verify_trace_direct(&trace, &stmt).unwrap_or_else(|e| panic!("{prog} direct trace failed: {e}"));
            let cfg = InnerWhirConfig::dev_pow8_l0b_lb9_2r();
            let tp = Instant::now();
            let proof = prove_inner_rv32(&trace, &stmt, 0x3342_3252_3900_0001, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let raw = proof.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes failed");
            assert_eq!(proof, dec);
            let tv = Instant::now();
            let vt = verify_inner_rv32(&dec, &stmt, &cfg)
                .unwrap_or_else(|e| panic!("{prog} L0B_M20_LB9_2R verify failed: {e}"));
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
            eprintln!(
                "[L0b-M20-lb9-2R {} dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={} (wit={} elf={})",
                prog, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                raw.len(), prove_ms, verify_ms,
                vt.total_dm_gl16_perms, vt.witness_dm_gl16_perms, vt.elf_dm_gl16_perms,
            );
        }
    }

    #[test]
    fn test_l0b_1tree_lb9_all_three_elfs_and_tampers() {
        for prog in ["sha256", "rust_sha256", "rust_rollup_compact"] {
            let (_elf, exec, stmt, trace) =
                load_guest_instance(prog, Some(InnerProfile::L0B_1TREE_LB9_2R));
            verify_trace_direct(&trace, &stmt)
                .unwrap_or_else(|e| panic!("{prog} 1-tree direct trace failed: {e}"));
            if prog == "rust_rollup_compact" {
                verify_zerocheck_degree(&trace, &stmt)
                    .unwrap_or_else(|e| panic!("{prog} 1-tree deg-9 audit failed: {e}"));
            }
            let cfg = InnerWhirConfig::dev_pow8_l0b_1tree_lb9();
            let tp = Instant::now();
            let proof = prove_inner_rv32(&trace, &stmt, 0x3154_5245_4539_0001, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let raw = proof.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("1-tree from_bytes failed");
            assert_eq!(proof, dec);
            let tv = Instant::now();
            let vt = verify_inner_rv32(&dec, &stmt, &cfg)
                .unwrap_or_else(|e| panic!("{prog} L0B_1TREE_LB9_2R verify failed: {e}"));
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
            eprintln!(
                "[L0b-1tree-lb9-2R {} dev8] cycles={} rom={} init={} | proof={} B | prove={:.1} ms | verify={:.2} ms | perms={}",
                prog, exec.steps.len(), stmt.rom.len(), stmt.elf_init.len(),
                raw.len(), prove_ms, verify_ms, vt.total_dm_gl16_perms,
            );

            if prog == "rust_rollup_compact" {
                // Adversarial tampers on 1-tree boot-hash proof:
                // 1. Tamper prog_hash_gl16 in statement
                let mut s1 = stmt.clone();
                s1.prog_hash_gl16[0] = s1.prog_hash_gl16[0].add(F::ONE);
                assert!(verify_inner_rv32(&proof, &s1, &cfg).is_err(), "tampered prog_hash accepted!");
                // 2. Tamper elf_max_addr in proof
                let mut p2 = proof.clone();
                p2.elf_max_addr ^= 4;
                assert!(verify_inner_rv32(&p2, &stmt, &cfg).is_err(), "tampered elf_max_addr accepted!");
                // 3. Tamper n_elf_init in proof
                let mut p3 = proof.clone();
                p3.n_elf_init += 1;
                assert!(verify_inner_rv32(&p3, &stmt, &cfg).is_err(), "tampered n_elf_init accepted!");
                // 4. Tamper zc_sc_deg9_hi
                let mut p4 = proof.clone();
                p4.zc_sc_deg9_hi.as_mut().unwrap()[0] = p4.zc_sc_deg9_hi.as_ref().unwrap()[0].add(EF::ONE);
                assert!(verify_inner_rv32(&p4, &stmt, &cfg).is_err(), "tampered deg9_hi accepted!");
                // 5. Tamper next_eval_boot_hi
                let mut p5 = proof.clone();
                p5.next_eval_boot_hi.as_mut().unwrap()[3] = p5.next_eval_boot_hi.as_ref().unwrap()[3].add(EF::ONE);
                assert!(verify_inner_rv32(&p5, &stmt, &cfg).is_err(), "tampered next_eval_boot_hi accepted!");
                // 6. Tamper boot row in trace directly (inactive m_rom0 != 0)
                let mut bad_t = trace.clone();
                let unused_blk = (stmt.rom.len() + 1) / 2;
                bad_t[crate::rv32im_air::BOOT_START_ROW + 4 * unused_blk][46] = F::ONE;
                assert!(verify_trace_direct(&bad_t, &stmt).is_err(), "inactive m_rom0 accepted!");
                // 7. Tamper boot sponge state on row 6144 (capacity lane 13 = elf_max_addr)
                let mut bad_t2 = trace.clone();
                bad_t2[crate::rv32im_air::BOOT_START_ROW][13] = bad_t2[crate::rv32im_air::BOOT_START_ROW][13].add(F::ONE);
                assert!(verify_trace_direct(&bad_t2, &stmt).is_err(), "tampered boot IV accepted!");
                // 8. Tamper row 32 anchor addr
                let mut bad_t3 = trace.clone();
                bad_t3[32][crate::rv32im_air::C_RAM_ADDR] = bad_t3[32][crate::rv32im_air::C_RAM_ADDR].add(F(4));
                assert!(verify_trace_direct(&bad_t3, &stmt).is_err(), "tampered row32 anchor accepted!");
            }
        }
    }

    /// Critic 1 Finding #1 Regression Test: Verify Block-0 capacity-lane separation (`st[11..16]`)
    /// defeats BOTH Exploit A (rewriting `rom[0]` to `BEQ x0, x0, +16` via additive cancellation
    /// between `elf_max_addr`/`n_elf_init` and `r0_ctl`/`r0_imm`) AND Exploit B (`AUIPC sp, 0x30000`
    /// `.rodata` double-init by lowering `elf_max_addr` with compensating `r0_ctl` delta).
    #[test]
    fn test_boot_hash_block0_capacity_defeats_exploits_a_and_b() {
        use crate::rv32im_air::{compute_prog_hash_gl16_boot, RomEntry, BOOT_START_ROW};
        let (_elf, _exec, stmt, trace) =
            load_guest_instance("sha256", Some(InnerProfile::L0B_1TREE_LB9_2R));
        let orig_hash = stmt.prog_hash_gl16;
        let orig_r0 = stmt.rom[0];
        let orig_ctl = F(orig_r0.ctl_reg_pack());
        let orig_imm = F(orig_r0.imm as u64);

        // --- Exploit A: Rewrite rom[0] to `BEQ x0, x0, +16` (class=1=ctrl, sub=2=BEQ, rd=0, rs1=0, rs2=0, imm=16) ---
        let evil_r0 = RomEntry {
            pc: orig_r0.pc,
            class_idx: 1,
            sub: 2,
            use_imm: 0,
            rd: 0,
            rs1: 0,
            rs2: 0,
            imm: 16,
            rd_nz: 0,
        };
        let evil_ctl = F(evil_r0.ctl_reg_pack());
        let evil_imm = F(evil_r0.imm as u64);
        let delta_ctl = evil_ctl.sub(orig_ctl);
        let delta_imm = evil_imm.sub(orig_imm);
        let fake_ema_a = F(stmt.elf_max_addr as u64).sub(delta_ctl);
        let fake_nei_a = F(stmt.elf_init.len() as u64).sub(delta_imm);

        // 1. Direct boot-hash with simultaneous compensating delta (fake_ema_a + evil_rom_a) MUST NOT collide!
        let mut evil_rom_a = stmt.rom.clone();
        evil_rom_a[0] = evil_r0;
        let h_a = compute_prog_hash_gl16_boot(stmt.pc_init, fake_ema_a.0 as u32, &evil_rom_a, &stmt.elf_init);
        assert_ne!(h_a, orig_hash, "Exploit A collided PROG_HASH_GL16!");

        // 2. Direct trace injection on row 6,144 with field-level cancellation MUST FAIL AIR!
        let mut bad_trace_a = trace.clone();
        bad_trace_a[BOOT_START_ROW][13] = fake_ema_a;
        bad_trace_a[BOOT_START_ROW][14] = fake_nei_a;
        bad_trace_a[BOOT_START_ROW][34] = evil_ctl;
        bad_trace_a[BOOT_START_ROW][35] = evil_imm;
        assert!(
            verify_trace_direct(&bad_trace_a, &stmt).is_err(),
            "Exploit A trace cancellation unexpectedly passed verify_trace_direct!"
        );

        // 3. Exploit B: Lowering elf_max_addr below .rodata while shifting r0_ctl by +delta
        //    MUST NOT collide with orig_hash AND MUST FAIL AIR!
        let evil_ema_b = stmt.elf_max_addr.saturating_sub(0x100);
        let delta_b = F(stmt.elf_max_addr as u64).sub(F(evil_ema_b as u64));
        let mut bad_trace_b = trace.clone();
        bad_trace_b[BOOT_START_ROW][13] = F(evil_ema_b as u64);
        bad_trace_b[BOOT_START_ROW][34] = orig_ctl.add(delta_b);
        let mut stmt_b = stmt.clone();
        stmt_b.elf_max_addr = evil_ema_b;
        let mut evil_rom_b = stmt.rom.clone();
        evil_rom_b[0].sub = orig_r0.sub + 1; // LUI -> AUIPC (+256 in ctl_reg_pack)
        evil_rom_b[0].imm = (orig_imm.0 as u32).wrapping_sub(0x10000);
        let h_b = compute_prog_hash_gl16_boot(stmt.pc_init, evil_ema_b, &evil_rom_b, &stmt.elf_init);
        assert_ne!(h_b, orig_hash, "Exploit B collided PROG_HASH_GL16!");
        assert!(
            verify_trace_direct(&bad_trace_b, &stmt_b).is_err(),
            "Exploit B trace cancellation unexpectedly passed verify_trace_direct!"
        );
    }

    #[test]
    #[ignore]
    fn bench_l0b_lb6_sha256_prod_pow() {
        let (_elf, exec, stmt, trace) = load_guest_instance("sha256", Some(InnerProfile::L0B_M20_LB6));
        assert_eq!(exec.steps.len(), 4810);
        let cfg = InnerWhirConfig::prod_l0b_lb6();
        let tp = Instant::now();
        let proof = prove_inner_rv32(&trace, &stmt, 0xCAFE_BABE_1234_5678, &cfg, ProofDefect::None);
        let prove_s = tp.elapsed().as_secs_f64();

        let raw = proof.to_bytes();
        let dec = InnerRv32Proof::from_bytes(&raw).expect("prod from_bytes failed");
        assert_eq!(proof, dec);

        let tv = Instant::now();
        let vt = verify_inner_rv32(&dec, &stmt, &cfg).expect("prod L0b-lb6 verify failed");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

        eprintln!(
            "[L0b-M20-lb6 sha256 PROD 136.53b] cycles={} | proof={} B | prove={:.2} s | verify={:.2} ms | witness_perms={} elf_perms={} total_perms={}",
            exec.steps.len(),
            raw.len(),
            prove_s,
            verify_ms,
            vt.witness_dm_gl16_perms,
            vt.elf_dm_gl16_perms,
            vt.total_dm_gl16_perms,
        );
    }

    #[test]
    fn test_l0b_1tree_p2_overlap_degree_and_tamper() {
        use crate::dm_gl16::compress16_u32;
        use crate::elf::ElfImage;
        use crate::emu::emulate_elf_with_ctx;
        use crate::rv32im_air::{build_rv32im_trace, C_NEW_RD, C_X0, P2_START_ROW};
        use std::collections::BTreeMap;

        // Helper RV32I encoders
        let addi = |rd: u32, rs1: u32, imm: i32| -> u32 {
            (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x13
        };
        let lui = |rd: u32, imm20: u32| -> u32 { (imm20 << 12) | (rd << 7) | 0x37 };
        let sw = |rs1: u32, rs2: u32, imm: i32| -> u32 {
            let u = (imm as u32) & 0xfff;
            (((u >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((u & 0x1f) << 7) | 0x23
        };
        let lw = |rd: u32, rs1: u32, imm: i32| -> u32 {
            (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (2 << 12) | (rd << 7) | 0x03
        };
        let ecall: u32 = 0x0000_0073;

        // Build a synthetic ELF exercising:
        //   1. Disjoint compress16_u32(0x20000 -> 0x20100)
        //   2. Exact in-place overlap compress16_u32(0x20100 -> 0x20100) right after SW
        //   3. Partial overlap compress16_u32(0x20100 -> 0x20110)
        //   4. WRITE_OUT of final 8 output words + HALT(0)
        let mut code_words = BTreeMap::new();
        let mut pc = 0x10000u32;
        let mut emit = |ins: u32| {
            code_words.insert(pc, ins);
            pc += 4;
        };

        // x10 (a0) = 0x20000, x11 (a1) = 0x20100, x17 (a7) = 4
        emit(lui(10, 0x20));
        emit(lui(11, 0x20));
        emit(addi(11, 11, 0x100));
        // Store 16 deterministic words at 0x20000..0x2003c
        for i in 0..16u32 {
            emit(addi(5, 0, (100 + i * 7) as i32));
            emit(sw(10, 5, (4 * i) as i32));
        }
        // Call 1 (disjoint): compress(0x20000 -> 0x20100)
        emit(addi(17, 0, 4));
        emit(ecall);

        // Store a word at 0x20120 immediately before in-place Call 2 (tests SW on cycle r-1 -> P2 on cycle r!)
        emit(addi(5, 0, 0x555));
        emit(sw(11, 5, 32));
        // Call 2 (exact overlap in_ptr == out_ptr == 0x20100!)
        emit(addi(10, 11, 0));
        emit(ecall);

        // Call 3 (partial overlap in_ptr = 0x20100, out_ptr = 0x20110!)
        emit(addi(11, 10, 16));
        emit(ecall);

        // Write 8 output words from 0x20110..0x2012c via WRITE_OUT (a7 = 3)
        emit(addi(17, 0, 3));
        emit(addi(6, 11, 0)); // x6 = 0x20110
        for j in 0..8u32 {
            emit(addi(10, 0, j as i32));
            emit(lw(11, 6, (4 * j) as i32));
            emit(ecall);
        }
        // HALT(0)
        emit(addi(10, 0, 0));
        emit(addi(17, 0, 0));
        emit(ecall);

        let mut init_words = BTreeMap::new();
        init_words.insert(0x18000u32, 0x1234_5678u32); // anchor word < 0x20000
        let elf = ElfImage {
            pc_init: 0x10000,
            segments: Vec::new(),
            code_words,
            init_words,
            prog_hash: [0x42u8; 32],
        };

        let ctx = [F(1), F(2), F(3), F(4)];
        let exec = emulate_elf_with_ctx(&elf, &[], &[], &[1, 2, 3, 4], 4095)
            .expect("synthetic P2 emulation failed");
        assert_eq!(exec.exit_code, 0);
        assert_eq!(exec.p2_calls.len(), 3);

        // Verify reference compress16_u32 outputs bit-for-bit!
        let mut in1 = [0u32; 16];
        for i in 0..16 {
            in1[i] = 100 + (i as u32) * 7;
        }
        let out1 = compress16_u32(&in1);
        let mut in2 = [0u32; 16];
        in2[0..8].copy_from_slice(&out1);
        in2[8] = 0x555;
        let out2 = compress16_u32(&in2);
        let mut in3 = in2;
        in3[0..8].copy_from_slice(&out2);
        let out3 = compress16_u32(&in3);
        for j in 0..8 {
            assert_eq!(exec.pub_outputs.get(&(j as u32)), Some(&out3[j]));
        }

        let stmt = PublicStatement::from_elf_and_io(
            &elf,
            InnerProfile::L0B_1TREE_P2,
            &[],
            &exec.pub_outputs,
            exec.exit_code,
            ctx,
        )
        .unwrap();
        let trace = build_rv32im_trace(&elf, &exec, &stmt);

        // 1. Direct row-by-row AIR + GKR-LogUp grand sum check
        verify_trace_direct(&trace, &stmt).expect("L0B_1TREE_P2 direct trace verify failed");

        // 2. FIRST CRITICAL TEST: Zerocheck degree audit (Δ^{10} == 0 on ALL 13 variables x[0..12]!)
        verify_zerocheck_degree(&trace, &stmt).expect("L0B_1TREE_P2 zerocheck degree audit failed!");

        // 3. Full inner prove + verify + roundtrip
        let cfg = InnerWhirConfig::dev_pow8_l0b_1tree_p2();
        let proof = prove_inner_rv32(&trace, &stmt, 0x5032_0001, &cfg, ProofDefect::None);
        let raw = proof.to_bytes();
        let dec = InnerRv32Proof::from_bytes(&raw).expect("L0B_1TREE_P2 from_bytes failed");
        assert_eq!(proof, dec);
        verify_inner_rv32(&dec, &stmt, &cfg).expect("L0B_1TREE_P2 verify_inner_rv32 failed");

        // 4. Trace-level soundness tamper checks on P2 constraints
        // (a) Tamper S_out[0] on sub 4
        let mut t = trace.clone();
        t[P2_START_ROW + 4][4] = t[P2_START_ROW + 4][4].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered S_out passed!");

        // (b) Tamper S_in[0] on p2_s0
        let mut t = trace.clone();
        t[P2_START_ROW][0] = t[P2_START_ROW][0].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered S_in passed!");

        // (c) Tamper new_rd != old_rd on ECALL a7 = 4
        let p2_exec_row = (exec.p2_calls[0].clk - 1) as usize;
        let mut t = trace.clone();
        t[p2_exec_row][C_NEW_RD] = t[p2_exec_row][C_NEW_RD].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered new_rd != old_rd passed!");

        // (d) Tamper alignment witness x0 on ECALL a7 = 4
        let mut t = trace.clone();
        t[p2_exec_row][C_X0] = t[p2_exec_row][C_X0].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered alignment x0 passed!");

        // (e) Tamper is_hi_max on sub 4
        let mut t = trace.clone();
        t[P2_START_ROW + 4][24] = F::ONE;
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered is_hi_max passed!");

        // (f) Tamper TAG_P2_CALL ts_call on sub 4
        let mut t = trace.clone();
        for g in 0..4 {
            t[P2_START_ROW + 4 + g][10] = t[P2_START_ROW + 4 + g][10].add(F::ONE);
        }
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered TAG_P2_CALL passed!");

        // (g) Tamper overlap w_prev_ts on Call 2 (in_ptr == out_ptr)
        let mut t = trace.clone();
        t[P2_START_ROW + 8 + 4][20] = t[P2_START_ROW + 8 + 4][20].sub(F::ONE);
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered overlap w_prev_ts passed!");

        // (h) Tamper TAG_P2_IN active flag mismatch (p2_s0 col[46] = 0 while is_p2_io col[11] = 1)
        let mut t = trace.clone();
        t[P2_START_ROW][46] = F::ZERO;
        assert!(verify_trace_direct(&t, &stmt).is_err(), "tampered p2_s0 active flag passed!");

        eprintln!(
            "[L0B_1TREE_P2 synthetic PASS] cycles={} p2_calls=3 (disjoint+exact_overlap+partial_overlap) | deg_audit=PASS (Δ^10==0 all 13 vars) | proof={} B | 8/8 trace tampers rejected!",
            exec.steps.len(),
            raw.len(),
        );
    }

    #[test]
    fn test_l0b_1tree_p2_rust_guests_cycles_and_degree() {
        for prog in ["rust_rollup_p2", "rust_rollup_pq_signed"] {
            let (_elf, exec, stmt, trace) =
                load_guest_instance(prog, Some(InnerProfile::L0B_1TREE_P2));
            verify_trace_direct(&trace, &stmt)
                .unwrap_or_else(|e| panic!("{prog} direct trace failed: {e}"));
            verify_zerocheck_degree(&trace, &stmt)
                .unwrap_or_else(|e| panic!("{prog} zerocheck degree failed: {e}"));
            eprintln!(
                "[L0B_1TREE_P2 {}] cycles={}/4095 | rom={}/1024 | init={}/1024 | p2_calls={}/256 | direct+deg_audit=PASS",
                prog,
                exec.steps.len(),
                stmt.rom.len(),
                stmt.elf_init.len(),
                exec.p2_calls.len(),
            );
        }
    }

    #[test]
    fn test_l0b_m19_zk_p2_degree_eval_w0_blinding_and_guests() {
        let profile = InnerProfile::L0B_M19_ZK_P2;
        assert_eq!(profile.m0_in(), 19);
        assert_eq!(profile.log_rows, 12);
        assert_eq!(profile.n_rows(), 4096);
        assert_eq!(profile.n_exec(), 2048);
        assert_eq!(profile.p2_start_row(), 2048);
        assert_eq!(profile.n_p2(), 512);
        assert_eq!(profile.blind_start_row(), 2560);
        assert_eq!(profile.n_blind(), 512);
        assert_eq!(profile.boot_start_row(), 3072);
        assert_eq!(profile.n_boot(), 1024);
        assert_eq!(profile.boot_n_perms(), 256);
        assert_eq!(profile.max_rom(), 512);
        assert_eq!(profile.max_init(), 512);
        assert_eq!(profile.p2_n_blocks(), 64);
        assert!(profile.is_zk());
        assert!(profile.use_factored_libra());
        assert!(profile.gkr4_root_is_4());
        assert_eq!(profile.gkr4_layers(), 7);

        // 1. Exact parity of `4+4+4` + `blk=9` (Libra §4.3) factored `eval_w0_rv32im_full` vs brute-force 2^19 MLE!
        {
            let mut s = 0x5741_4745_3500_0001u64;
            let mut nf = || {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                F::new(s >> 1)
            };
            let mut nef = || EF([nf(), nf(), nf()]);
            let z: Vec<EF> = (0..19).map(|_| nef()).collect();
            let r_zc: Vec<EF> = (0..12).map(|_| nef()).collect();
            let r_sh: Vec<EF> = (0..12).map(|_| nef()).collect();
            let gkr_r_scs: Vec<Vec<EF>> = (1..=7)
                .map(|k| (0..(2 * k)).map(|_| nef()).collect())
                .collect();
            let gkr_s_pairs: Vec<(EF, EF)> = (0..7).map(|_| (nef(), nef())).collect();
            let gkr_lambdas: Vec<EF> = (0..7).map(|_| nef()).collect();
            let gamma_col = nef();
            let beta_sh = nef();
            let eta = nef();

            let eq_rzc = build_eq_table(&r_zc);
            let eq_rsh = build_eq_table(&r_sh);
            let mut col_g = [EF::ONE; N_COLS];
            for c in 1..N_COLS {
                col_g[c] = col_g[c - 1].mul(gamma_col);
            }
            let mut col_b = [EF::ZERO; N_COLS];
            let mut bp = EF::ONE;
            for j in 0..N_NEXT_BOOT {
                col_b[NEXT_COLS_BOOT[j]] = bp;
                bp = bp.mul(beta_sh);
            }
            let mut w_cur = vec![EF::ZERO; 1usize << 19];
            for r in 0..4096 {
                let er = eq_rzc[r];
                let es = eq_rsh[r].mul(eta);
                for c in 0..N_COLS {
                    w_cur[(r << (LOG_COLS + 1)) | (c << 1)] = er.mul(col_g[c]).add(es.mul(col_b[c]));
                }
            }
            let mut set_444 = |blk: usize, loc: usize, d: usize, w_ef: EF| {
                let base = 1 | (d << 7) | (loc << 11) | (blk << 15);
                w_cur[base] = w_ef;
                w_cur[base | 2] = w_ef.mul(EF::U);
                w_cur[base | 4] = w_ef.mul(EF::U2);
            };
            let mut w_h = eta.square();
            let mut w_v = w_h.mul(eta);
            set_444(0, 0, 0, w_h.scale(F(4096)).add(w_v));
            for (loc, &ri) in r_zc.iter().enumerate() {
                let mut rp = ri;
                for d in 1..=DEG_ZC_BOOT {
                    set_444(0, loc, d, w_h.scale(F(2048)).add(w_v.mul(rp)));
                    rp = rp.mul(ri);
                }
            }
            w_h = w_v.mul(eta);
            w_v = w_h.mul(eta);
            set_444(1, 0, 0, w_h.scale(F(4096)).add(w_v));
            for (loc, &ri) in r_sh.iter().enumerate() {
                set_444(1, loc, 1, w_h.scale(F(2048)).add(w_v.mul(ri)));
                set_444(1, loc, 2, w_h.scale(F(2048)).add(w_v.mul(ri.square())));
            }
            for k in 1..=7 {
                let layer_idx = k - 1;
                let nv = 2 * k;
                let blk = 2 + layer_idx;
                let mask_r0 = k < 7;
                w_h = w_v.mul(eta);
                w_v = w_h.mul(eta);
                set_444(blk, 0, 0, w_h.scale(F(1u64 << nv)).add(w_v));
                for (loc, &ri) in gkr_r_scs[layer_idx].iter().enumerate() {
                    let deg_loc = if loc == 0 && mask_r0 { GKR4_DEG_MASKED_R0 } else { GKR4_DEG };
                    let mut rp = ri;
                    for d in 1..=deg_loc {
                        set_444(blk, loc, d, w_h.scale(F(1u64 << (nv - 1))).add(w_v.mul(rp)));
                        rp = rp.mul(ri);
                    }
                }
                if layer_idx >= 1 {
                    let prev = layer_idx - 1;
                    let r0_prev = gkr_r_scs[prev][0];
                    let delta_prev = r0_prev.mul(EF::ONE.sub(r0_prev));
                    let (s0, s1) = gkr_s_pairs[prev];
                    let om0 = EF::ONE.sub(s0);
                    let om1 = EF::ONE.sub(s1);
                    let wj = [om0.mul(om1), s0.mul(om1), om0.mul(s1), s0.mul(s1)];
                    let lam_cur = gkr_lambdas[layer_idx];
                    let neg_wh_delta = w_h.mul(delta_prev).neg();
                    for j in 0..4 {
                        set_444(9, prev, 2 * j, neg_wh_delta.mul(wj[j]));
                        set_444(9, prev, 2 * j + 1, neg_wh_delta.mul(wj[j]).mul(lam_cur));
                    }
                }
            }
            let eq_z = build_eq_table(&z);
            let mut brute = EF::ZERO;
            for i in 0..w_cur.len() {
                brute = brute.add(eq_z[i].mul(w_cur[i]));
            }
            let factored = eval_w0_rv32im_full(
                profile,
                &z,
                &r_zc,
                &r_sh,
                &gkr_r_scs,
                Some(&gkr_s_pairs),
                Some(&gkr_lambdas),
                gamma_col,
                beta_sh,
                eta,
            );
            assert_eq!(factored, brute, "4+4+4 + blk=9 factored eval_w0_rv32im_full != brute-force MLE!");
        }

        // 1b. Fix 3 (OS CSPRNG) & Fix 4 (Coset shift g = 7 eliminates B2 X_0 annihilation on leaf_idx = 0!)
        {
            let s_a = os_random_seed32().expect("os_random_seed32 failed");
            let s_b = os_random_seed32().expect("os_random_seed32 failed");
            assert_ne!(s_a, [0u8; 32]);
            assert_ne!(s_a, s_b);
            let g0 = whir_coset_shift(profile, 0);
            assert_eq!(g0, F(7));
            assert_eq!(whir_coset_shift(profile, 1), F(7).pow(64));
            let y_pow = g0.pow(1u64 << 17);
            assert_ne!(y_pow, F::ONE);
            assert_ne!(y_pow, F::ONE.neg());
            // Verify non-zero B2 contribution at leaf_idx = 0 under coset shift g = 7:
            let mut f_only_b1 = vec![F::ZERO; 1 << 19];
            f_only_b1[1] = F(42);
            evals_to_monomials_base(&mut f_only_b1, 19);
            let tw = precompute_twiddles(19);
            let (vals0, _) = open_tree0_leaf(&f_only_b1, 19, 10, 6, &[0u8; 32], 0, &tw, g0);
            assert!(vals0.iter().any(|&v| v != F::ZERO), "coset g=7 leaf_idx=0 annihilated B1!");
        }

        // 2. Both Safe Rust Full-ZK Guests: ROM/init/cycle/P2 bounds, Δ^{10} == 0, Fix 1 AIR guards,
        //    Fix 2 Libra §4.3 masked children on ALL 7 layers, Fix 4 coset shift, roundtrip!
        let cfg = InnerWhirConfig::dev_pow8_l0b_m19_zk_p2();
        for prog in ["private_pool", "private_rollup"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog, Some(profile));
            assert!(stmt.rom.len() <= 512, "{prog} ROM {} > 512", stmt.rom.len());
            assert!(stmt.elf_init.len() <= 512, "{prog} init {} > 512", stmt.elf_init.len());
            assert!(exec.steps.len() < 2048, "{prog} cycles {} >= 2048", exec.steps.len());
            assert!(exec.p2_calls.len() <= 64, "{prog} p2_calls {} > 64", exec.p2_calls.len());

            verify_trace_direct(&trace, &stmt)
                .unwrap_or_else(|e| panic!("{prog} unblinded trace verify failed: {e}"));
            let mut blinded = trace.clone();
            let mut b2_rand = vec![F::ZERO; profile.n_blind() * N_COLS];
            fill_randomizer(&expand_zk_seed_u64(0x5555_AAAA_1111_2222), b"B2RN", &mut b2_rand);
            apply_b2_blinding(&mut blinded, profile, &b2_rand);
            verify_trace_direct(&blinded, &stmt)
                .unwrap_or_else(|e| panic!("{prog} 4-quadrant blinded trace verify failed: {e}"));
            verify_zerocheck_degree(&blinded, &stmt)
                .unwrap_or_else(|e| panic!("{prog} Δ^10 == 0 degree audit failed: {e}"));

            // Fix 1 Direct-AIR regression checks on is_blind_gkr row 2,560:
            if prog == "private_pool" {
                let row = profile.blind_start_row();
                for (label, col_idx) in [
                    ("PairA_ROM_col33", 33usize),
                    ("PairB_RAM_col44", 44usize),
                    ("PairC_RAM_col23", 23usize),
                ] {
                    let mut bad = blinded.clone();
                    bad[row][col_idx] = bad[row][col_idx].add(F::ONE);
                    assert!(
                        verify_trace_direct(&bad, &stmt).is_err(),
                        "Fix 1 failed: forged {label} on is_blind_gkr row {row} passed direct AIR!"
                    );
                }
            }

            let tp = Instant::now();
            let p1 = prove_inner_rv32(&trace, &stmt, 0x5741_4745_3500_0001, &cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;
            let raw = p1.to_bytes();
            let dec = InnerRv32Proof::from_bytes(&raw).expect("Stage 5 from_bytes failed");
            assert_eq!(p1, dec);
            let tv = Instant::now();
            let vt1 = verify_inner_rv32(&dec, &stmt, &cfg)
                .unwrap_or_else(|e| panic!("{prog} Stage 5 native verify failed: {e}"));
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            let p2 = prove_inner_rv32(&trace, &stmt, 0x5741_4745_3500_0002, &cfg, ProofDefect::None);
            let vt2 = verify_inner_rv32(&p2, &stmt, &cfg).expect("Stage 5 seed2 verify failed");
            assert_ne!(p1.rt0_in, p2.rt0_in);
            assert_ne!(p1.cap0, p2.cap0);
            assert_ne!(p1.gkr4.pl0, p2.gkr4.pl0);
            assert_ne!(p1.gkr4.ql0, p2.gkr4.ql0);
            assert_ne!(p1.gkr4.pr0, p2.gkr4.pr0);
            assert_ne!(p1.gkr4.qr0, p2.gkr4.qr0);
            assert_ne!(p1.gkr4.root4, p2.gkr4.root4);
            // Fix 2: EVERY SINGLE `children'[0..8]` on ALL 7 layers MUST be completely randomized!
            for layer_idx in 0..7 {
                for c in 0..8 {
                    assert_ne!(
                        p1.gkr4.layers[layer_idx].children[c],
                        p2.gkr4.layers[layer_idx].children[c],
                        "GKR4 layer {layer_idx} child {c} was NOT randomized across ZK seeds!"
                    );
                }
            }
            assert_ne!(p1.h_zc, p2.h_zc);
            assert_ne!(p1.v_g_zc, p2.v_g_zc);
            assert_ne!(p1.h_sh, p2.h_sh);
            assert_ne!(p1.tree0_openings[0].salt, p2.tree0_openings[0].salt);
            assert_ne!(p1.tree0_openings[0].salt, [F::ZERO; SALT_ELEMS]);
            assert_ne!(p1.tree_ef_openings[0][0].salt, p2.tree_ef_openings[0][0].salt);
            assert_ne!(p1.tree_ef_openings[0][0].salt, [F::ZERO; SALT_ELEMS]);
            assert_eq!(vt1.total_dm_gl16_perms, vt2.total_dm_gl16_perms);

            eprintln!(
                "[Stage 5 L0b-m19-zk-p2 {} dev8] rom={}/512 init={}/512 cyc={}/2048 p2={}/64 | proof={} B | prove={:.0} ms | verify={:.2} ms | perms={}",
                prog, stmt.rom.len(), stmt.elf_init.len(), exec.steps.len(), exec.p2_calls.len(),
                raw.len(), prove_ms, verify_ms, vt1.total_dm_gl16_perms,
            );
        }
    }
}
