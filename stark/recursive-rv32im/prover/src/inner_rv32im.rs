#![allow(dead_code)]
//! Stage 3 (`REC3-RV32IM-v1`) Inner Full-ZK 2-Round `3-ary DM-GL16` WHIR + 4-ary 1-Phase GKR-LogUp
//! + Batched Deg-8 Zerocheck Prover, Independent Native Verifier, Canonical `INNER_CHAL_RV32` (`5,069 B`),
//! Canonical `PubStmtBytes` (`180 B`), and `InnerVerificationTrace` Recorder for `RV32IM` ELF32.
//!
//! Parameters (`SPEC.md` §1.3, `131.48`-bit conservative `[BCIKS20]` Johnson soundness):
//!   - `M0_IN = 16`, `LB0_IN = 10` (`LOG_N0_IN = 26`), `K_IN = [6, 5]`, `domainShrink = [1]`
//!   - `M1_IN = 10`, `LOG_N1_IN = 25`, `M_FINAL_IN = 5` (`FINAL_LEN_IN = 32` EFs = 768 B)
//!   - `TREE0_H = 20`, `TREE1_H = 20` -> 3-ary depth `13` (`3^13 = 1,594,323 >= 2^20`)
//!   - `LEAF0 = 64 F + 2 salt F = 66 F` (6 perms exact); `LEAF1 = 32 EF + 2 salt F = 98 F` (9 perms)
//!   - `Q_IN = [23, 16]` (39 raw non-deduped queries in exact transcript order)
//!   - `oodSamples = [1]`, `foldPow = [24, 26]`, `queryPow = [22, 20]` (`--pow 8` sets all to 8)
//!   - 4-ary 1-Phase GKR-LogUp on `8,192 = 2 × 4^6` leaves (`36` deg-5 SC rounds + Layer 0 `inv_den0` guard)
//!   - Full B1-B3 ZK: X_0 selector at LSB, 64 B2 blinding rows, 73+19 Libra EFs, 2-F leaf salts.

use crate::dm_gl16::{
    compute_prog_hash_gl16_traced, hash_leaf, hash_leaf_traced, Digest5, Gl16Transcript,
    Merkle3Tree, PermRecord, MERKLE3_DEPTH_20,
};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_logup::{
    build_eq_table, eval_eq, prove_gkr4_logup, verify_gkr4_logup, Gkr4ClaimOut, Gkr4Defect,
    Gkr4Proof, GKR4_CHAL_EFS, GKR4_LAYERS,
};
use crate::rv32im_air::{
    apply_b2_blinding, build_gkr_leaves, build_shift_t_table, eval_pub_elf_at_point,
    eval_row_coords, eval_rv32im_air, eval_rv32im_leaf_combined, eval_shift_t,
    pub_row_eval_from_elf_and_io, shift_row, PubRowEval, PublicRowTables, PublicStatement,
    Rv32Profile, DEG_ZC, LOG_GROUPS, N_COLS, N_NEXT, NEXT_COLS,
};
use crate::sha256::sha256;

pub const LOG_ROWS: usize = 9;
pub const N_ROWS: usize = 1 << LOG_ROWS; // 512
pub const N_BLIND: usize = N_ROWS / 8;   // 64
pub const N_EXEC: usize = N_ROWS - N_BLIND; // 448

pub const M0_IN: usize = 16;
pub const LB0_IN: usize = 10;
pub const LOG_N0_IN: usize = M0_IN + LB0_IN; // 26
pub const K0_IN: usize = 6;
pub const K1_IN: usize = 5;
pub const M1_IN: usize = M0_IN - K0_IN;      // 10
pub const M_FINAL_IN: usize = M1_IN - K1_IN; // 5
pub const FINAL_LEN_IN: usize = 1 << M_FINAL_IN; // 32

pub const LOG_N1_IN: usize = LOG_N0_IN - 1;  // 25 (domainShrink = [1])
pub const LB1_IN: usize = LOG_N1_IN - M1_IN; // 15

pub const TREE0_H: usize = LOG_N0_IN - K0_IN; // 20
pub const TREE1_H: usize = LOG_N1_IN - K1_IN; // 20
pub const MERKLE3_DEPTH: usize = MERKLE3_DEPTH_20; // 13 (3^13 = 1,594,323 >= 2^20)

pub const LEAF0_ELEMS: usize = 1 << K0_IN; // 64 base F
pub const LEAF1_ELEMS: usize = 1 << K1_IN; // 32 EF (= 96 base F)
pub const SALT_ELEMS: usize = 2;           // 2 base F (16 B)

pub const Q0_IN: usize = 23;
pub const Q1_IN: usize = 16;

pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 73 EFs
pub const N_LIBRA_SH: usize = 1 + LOG_ROWS * 2;      // 19 EFs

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

/// Fixed-format canonical public statement (`180 B`, carried on `IN 0` with ZERO ELF bytes on L1).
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
            assert_eq!(self.pub_in[i], 0, "non-zero padding in pub_in[{}]", i);
        }
        for k in (self.n_pub_out as usize)..MAX_PUB_OUT {
            assert_eq!(self.pub_out[k], (0, 0), "non-zero padding in pub_out[{}]", k);
        }
        for (i, &c) in self.ctx.iter().enumerate() {
            assert!(c.0 < (1u64 << 56), "ctx[{}] >= 2^56", i);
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
        out[PUB_OFF_RESERVED] = 0;
        out[PUB_OFF_RESERVED + 1] = 0;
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
        if (n_pub_in as usize) > MAX_PUB_IN {
            return Err(format!("n_pub_in {} > {}", n_pub_in, MAX_PUB_IN));
        }
        if (n_pub_out as usize) > MAX_PUB_OUT {
            return Err(format!("n_pub_out {} > {}", n_pub_out, MAX_PUB_OUT));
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

    /// Fixed-length `37`-F transcript encoding absorbed into `Gl16Transcript` (100% program-independent schedule!).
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

// ===================================================================== Canonical `INNER_CHAL_RV32` (`5,069 B`)

pub const INNER_CHAL_F_ELEMS: usize = 619;
pub const INNER_CHAL_Q_BYTES: usize = (Q0_IN + Q1_IN) * 3; // 39 * 3 = 117 B
pub const INNER_CHAL_BYTES: usize = INNER_CHAL_F_ELEMS * 8 + INNER_CHAL_Q_BYTES; // 5,069 B exact!

// Exact byte offsets (`SPEC.md` §2)
pub const CHAL_BOFF_RT0: usize = 0;            // 5 F = 40 B
pub const CHAL_BOFF_RT1: usize = 40;           // 5 F = 40 B
pub const CHAL_BOFF_A_FINAL: usize = 80;       // 32 EF = 768 B
pub const CHAL_BOFF_ALPHAS0: usize = 848;      // 6 EF = 144 B
pub const CHAL_BOFF_ALPHAS1: usize = 992;      // 5 EF = 120 B
pub const CHAL_BOFF_ALPHAS_FIN: usize = 1112;  // 5 EF = 120 B
pub const CHAL_BOFF_OOD_Z1: usize = 1232;      // 1 EF = 24 B
pub const CHAL_BOFF_OOD_Y1: usize = 1256;      // 1 EF = 24 B
pub const CHAL_BOFF_GAMMA0: usize = 1280;      // 1 EF = 24 B
pub const CHAL_BOFF_SUM_S0: usize = 1304;      // 1 EF = 24 B
pub const CHAL_BOFF_GKR_R: usize = 1328;       // 49 EF = 1,176 B
pub const CHAL_BOFF_SCALARS: usize = 2504;     // 10 EF = 240 B
pub const CHAL_BOFF_R_ZC: usize = 2744;        // 9 EF = 216 B
pub const CHAL_BOFF_R_SH: usize = 2960;        // 9 EF = 216 B
pub const CHAL_BOFF_COL_EVAL: usize = 3176;    // 64 EF = 1,536 B
pub const CHAL_BOFF_NEXT_EVAL: usize = 4712;   // 4 EF = 96 B
pub const CHAL_BOFF_PUB_ELF: usize = 4808;     // 6 EF = 144 B
pub const CHAL_BOFF_Q0_IDX: usize = 4952;      // 23 × u24le = 69 B
pub const CHAL_BOFF_Q1_IDX: usize = 5021;      // 16 × u24le = 48 B

/// Canonical `INNER_CHAL_RV32` (`5,069 B` exact, matching `SPEC.md` §2 byte-for-byte).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerChalRv32 {
    pub rt0_in: Digest5,
    pub rt1_in: Digest5,
    pub a_final_in: [EF; FINAL_LEN_IN],
    pub alphas_0: [EF; K0_IN],
    pub alphas_1: [EF; K1_IN],
    pub alphas_fin: [EF; M_FINAL_IN],
    pub ood_z1: EF,
    pub ood_y1: EF,
    pub gamma_0: EF,
    pub sum_s0: EF,
    /// `r_0[1] || r_1[3] || r_2[5] || r_3[7] || r_4[9] || r_5[11] || r_6[13]` (`49` EFs).
    /// `r_group = gkr_r[36..40]`, `r_row_lu = gkr_r[40..49]`.
    pub gkr_r: [EF; GKR4_CHAL_EFS],
    // 10 scalar challenges in exact SPEC.md §2 order:
    pub gamma_lu: EF,
    pub beta_lu: EF,
    pub alpha_air: EF,
    pub lambda_lu: EF,
    pub kappa: EF,
    pub rho_zc: EF,
    pub beta_sh: EF,
    pub rho_sh: EF,
    pub gamma_col: EF,
    pub eta: EF,
    pub r_zc: [EF; LOG_ROWS],
    pub r_sh: [EF; LOG_ROWS],
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    /// `[rom_act, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init]`
    pub pub_elf: [EF; 6],
    pub q0_idx: [usize; Q0_IN],
    pub q1_idx: [usize; Q1_IN],
}

impl InnerChalRv32 {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(INNER_CHAL_BYTES);
        let push_f = |o: &mut Vec<u8>, v: F| o.extend_from_slice(&v.to_le_bytes());
        let push_ef = |o: &mut Vec<u8>, v: EF| o.extend_from_slice(&v.to_le_bytes());
        let push_u24 = |o: &mut Vec<u8>, v: usize| {
            assert!(v < (1usize << TREE0_H), "query index {} >= 2^20", v);
            let b = (v as u32).to_le_bytes();
            o.extend_from_slice(&b[0..3]);
        };

        assert_eq!(out.len(), CHAL_BOFF_RT0);
        for &v in &self.rt0_in { push_f(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_RT1);
        for &v in &self.rt1_in { push_f(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_A_FINAL);
        for &v in &self.a_final_in { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_ALPHAS0);
        for &v in &self.alphas_0 { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_ALPHAS1);
        for &v in &self.alphas_1 { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_ALPHAS_FIN);
        for &v in &self.alphas_fin { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_OOD_Z1);
        push_ef(&mut out, self.ood_z1);
        assert_eq!(out.len(), CHAL_BOFF_OOD_Y1);
        push_ef(&mut out, self.ood_y1);
        assert_eq!(out.len(), CHAL_BOFF_GAMMA0);
        push_ef(&mut out, self.gamma_0);
        assert_eq!(out.len(), CHAL_BOFF_SUM_S0);
        push_ef(&mut out, self.sum_s0);
        assert_eq!(out.len(), CHAL_BOFF_GKR_R);
        for &v in &self.gkr_r { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_SCALARS);
        for v in [
            self.gamma_lu, self.beta_lu, self.alpha_air, self.lambda_lu, self.kappa,
            self.rho_zc, self.beta_sh, self.rho_sh, self.gamma_col, self.eta,
        ] {
            push_ef(&mut out, v);
        }
        assert_eq!(out.len(), CHAL_BOFF_R_ZC);
        for &v in &self.r_zc { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_R_SH);
        for &v in &self.r_sh { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_COL_EVAL);
        for &v in &self.col_eval { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_NEXT_EVAL);
        for &v in &self.next_eval { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_PUB_ELF);
        for &v in &self.pub_elf { push_ef(&mut out, v); }
        assert_eq!(out.len(), CHAL_BOFF_Q0_IDX);
        for &idx in &self.q0_idx { push_u24(&mut out, idx); }
        assert_eq!(out.len(), CHAL_BOFF_Q1_IDX);
        for &idx in &self.q1_idx { push_u24(&mut out, idx); }
        assert_eq!(out.len(), INNER_CHAL_BYTES);
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, String> {
        if raw.len() != INNER_CHAL_BYTES {
            return Err(format!("INNER_CHAL_RV32 len {} != {}", raw.len(), INNER_CHAL_BYTES));
        }
        let mut pos = 0usize;
        let read_f = |pos: &mut usize| -> Result<F, String> {
            let v = F::from_le_bytes_checked(&raw[*pos..*pos + 8])
                .ok_or_else(|| format!("non-canonical F in INNER_CHAL_RV32 at byte {}", *pos))?;
            *pos += 8;
            Ok(v)
        };
        let read_ef = |pos: &mut usize| -> Result<EF, String> {
            let v = EF::from_le_bytes_checked(&raw[*pos..*pos + 24])
                .ok_or_else(|| format!("non-canonical EF in INNER_CHAL_RV32 at byte {}", *pos))?;
            *pos += 24;
            Ok(v)
        };
        let read_u24_lt_20 = |pos: &mut usize| -> Result<usize, String> {
            let v = (raw[*pos] as usize)
                | ((raw[*pos + 1] as usize) << 8)
                | ((raw[*pos + 2] as usize) << 16);
            *pos += 3;
            if v >= (1usize << TREE0_H) {
                return Err(format!("query index {} >= 2^20 in INNER_CHAL_RV32", v));
            }
            Ok(v)
        };

        let rt0_in = [
            read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?,
        ];
        let rt1_in = [
            read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?, read_f(&mut pos)?,
        ];
        let mut a_final_in = [EF::ZERO; FINAL_LEN_IN];
        for v in &mut a_final_in { *v = read_ef(&mut pos)?; }
        let mut alphas_0 = [EF::ZERO; K0_IN];
        for v in &mut alphas_0 { *v = read_ef(&mut pos)?; }
        let mut alphas_1 = [EF::ZERO; K1_IN];
        for v in &mut alphas_1 { *v = read_ef(&mut pos)?; }
        let mut alphas_fin = [EF::ZERO; M_FINAL_IN];
        for v in &mut alphas_fin { *v = read_ef(&mut pos)?; }
        let ood_z1 = read_ef(&mut pos)?;
        let ood_y1 = read_ef(&mut pos)?;
        let gamma_0 = read_ef(&mut pos)?;
        let sum_s0 = read_ef(&mut pos)?;
        let mut gkr_r = [EF::ZERO; GKR4_CHAL_EFS];
        for v in &mut gkr_r { *v = read_ef(&mut pos)?; }
        let gamma_lu = read_ef(&mut pos)?;
        let beta_lu = read_ef(&mut pos)?;
        let alpha_air = read_ef(&mut pos)?;
        let lambda_lu = read_ef(&mut pos)?;
        let kappa = read_ef(&mut pos)?;
        let rho_zc = read_ef(&mut pos)?;
        let beta_sh = read_ef(&mut pos)?;
        let rho_sh = read_ef(&mut pos)?;
        let gamma_col = read_ef(&mut pos)?;
        let eta = read_ef(&mut pos)?;
        let mut r_zc = [EF::ZERO; LOG_ROWS];
        for v in &mut r_zc { *v = read_ef(&mut pos)?; }
        let mut r_sh = [EF::ZERO; LOG_ROWS];
        for v in &mut r_sh { *v = read_ef(&mut pos)?; }
        let mut col_eval = [EF::ZERO; N_COLS];
        for v in &mut col_eval { *v = read_ef(&mut pos)?; }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for v in &mut next_eval { *v = read_ef(&mut pos)?; }
        let mut pub_elf = [EF::ZERO; 6];
        for v in &mut pub_elf { *v = read_ef(&mut pos)?; }
        let mut q0_idx = [0usize; Q0_IN];
        for q in &mut q0_idx { *q = read_u24_lt_20(&mut pos)?; }
        let mut q1_idx = [0usize; Q1_IN];
        for q in &mut q1_idx { *q = read_u24_lt_20(&mut pos)?; }
        assert_eq!(pos, INNER_CHAL_BYTES);

        Ok(Self {
            rt0_in, rt1_in, a_final_in, alphas_0, alphas_1, alphas_fin,
            ood_z1, ood_y1, gamma_0, sum_s0, gkr_r,
            gamma_lu, beta_lu, alpha_air, lambda_lu, kappa,
            rho_zc, beta_sh, rho_sh, gamma_col, eta,
            r_zc, r_sh, col_eval, next_eval, pub_elf, q0_idx, q1_idx,
        })
    }
}

// ===================================================================== Config & Defect Types

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct InnerWhirConfig {
    pub fold_pow: [u32; 2],
    pub query_pow: [u32; 2],
}

impl InnerWhirConfig {
    /// Production 131.48-bit conservative `[BCIKS20]` Johnson soundness (`SPEC.md` §1.3).
    pub const PROD_128: Self = Self { fold_pow: [24, 26], query_pow: [22, 20] };
    /// Fast development / test config (`--pow 8`).
    pub const DEV_POW8: Self = Self { fold_pow: [8, 8], query_pow: [8, 8] };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { fold_pow: [bits, bits], query_pow: [bits, bits] }
    }

    /// 12 canonical Goldilocks header elements absorbed at start of `Gl16Transcript`.
    pub fn header_elems(&self) -> [F; 12] {
        [
            F(0x5245_4333_5256_3332), // "REC3RV32"
            F(M0_IN as u64),
            F(LB0_IN as u64),
            F(K0_IN as u64),
            F(K1_IN as u64),
            F(Q0_IN as u64),
            F(Q1_IN as u64),
            F(GKR4_LAYERS as u64),
            F(self.fold_pow[0] as u64),
            F(self.fold_pow[1] as u64),
            F(self.query_pow[0] as u64),
            F(self.query_pow[1] as u64),
        ]
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ProofDefect {
    None,
    GkrSumcheck,
    GkrLayer0ZeroDenom,
    GkrChildBoundary,
    ZcRound,
    AirCol,
    ShRound,
    PowFold,
    PowQuery,
    OodVal,
    MerkleLeaf0,
    MerkleSibling0,
    MerkleSibling1,
}

// ===================================================================== ZK Seed & Randomizers

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"rec3-rv32-zkseed");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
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

/// Fold a 64-element base-field leaf (`K0_IN = 6`) at `leaf_idx` in domain `LOG_N0_IN = 26`.
pub fn fold_leaf_base_k6_traced(
    leaf: &[F; LEAF0_ELEMS],
    leaf_idx: usize,
    alphas: &[EF; K0_IN],
) -> (EF, Vec<Vec<EF>>) {
    let w_n0_inv = F::two_adic_generator(LOG_N0_IN).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);
    let mut layers = Vec::with_capacity(K0_IN);

    let w6_inv = F::two_adic_generator(K0_IN).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = vec![EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w6_inv.pow(bitrev(m, K0_IN - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    layers.push(cur.clone());
    y_base_inv = y_base_inv.square();

    for s in 1..K0_IN {
        let pairs = 1 << (K0_IN - 1 - s);
        let w_inv = F::two_adic_generator(K0_IN - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K0_IN - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

/// Fold a 32-element EF leaf (`K1_IN = 5`) at `leaf_idx` in domain `LOG_N1_IN = 25`.
pub fn fold_leaf_ef_k5_traced(
    leaf: &[EF; LEAF1_ELEMS],
    leaf_idx: usize,
    alphas: &[EF; K1_IN],
) -> (EF, Vec<Vec<EF>>) {
    let w_n1_inv = F::two_adic_generator(LOG_N1_IN).inv();
    let mut y_base_inv = w_n1_inv.pow(leaf_idx as u64);
    let mut layers = Vec::with_capacity(K1_IN);
    let mut cur = leaf.to_vec();

    for s in 0..K1_IN {
        let pairs = 1 << (K1_IN - 1 - s);
        let w_inv = F::two_adic_generator(K1_IN - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        let mut next = vec![EF::ZERO; pairs];
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K1_IN - 1 - s) as u64);
            next[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        cur = next;
        layers.push(cur.clone());
        y_base_inv = y_base_inv.square();
    }
    (cur[0], layers)
}

/// Evaluate analytic combined weight `w0(z)` at `z in EF^{16}` for `REC3-RV32IM-v1`.
pub fn eval_w0_rv32im(
    z: &[EF; M0_IN],
    r_zc: &[EF; LOG_ROWS],
    r_sh: &[EF; LOG_ROWS],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let one = EF::ONE;
    let z_row = &z[1..1 + LOG_ROWS]; // 9 bits
    let z_col = &z[1 + LOG_ROWS..M0_IN]; // 6 bits

    let mut col_w_gamma = one;
    let mut gp = gamma_col;
    for b in 0..6 {
        let zb = z_col[b];
        col_w_gamma = col_w_gamma.mul(one.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    // NEXT_COLS = [0, 1, 60, 61]
    let p0 = one.sub(z_col[0]).add(beta_sh.mul(z_col[0]));
    let n1 = one.sub(z_col[1]);
    let lo_hi4 = one
        .sub(z_col[2])
        .mul(one.sub(z_col[3]))
        .mul(one.sub(z_col[4]))
        .mul(one.sub(z_col[5]));
    let hi_hi4 = z_col[2].mul(z_col[3]).mul(z_col[4]).mul(z_col[5]);
    let col_w_beta = n1.mul(p0).mul(lo_hi4.add(beta_sh.square().mul(hi_hi4)));

    let eq_r_z = eval_eq(r_zc, z_row);
    let eq_rp_z = eval_eq(r_sh, z_row);
    let wit_part = one
        .sub(z[0])
        .mul(eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))));

    // Mask part on z[0] = 1:
    //   bits 1..3: EF lane (0, 1, 2)
    //   bits 3..8: all 0
    //   bits 8..15: 7-bit Libra index k in 0..127
    //   bit 15: 0 = ZC, 1 = SH
    let mut mid_zero = one;
    for b in 3..(M0_IN - 8) {
        mid_zero = mid_zero.mul(one.sub(z[b]));
    }
    let lane_w = one
        .sub(z[1])
        .mul(one.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(one.sub(z[2])))
        .add(EF::U2.mul(one.sub(z[1])).mul(z[2]));
    let eq7 = build_eq_table(&z[(M0_IN - 8)..(M0_IN - 1)]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    let n_rows_f = F(N_ROWS as u64);
    let half_rows_f = F((N_ROWS / 2) as u64);

    let mut zc_acc = eq7[0].mul(eta2.scale(n_rows_f).add(eta3));
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let coeff = eta2.scale(half_rows_f).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq7[k].mul(coeff));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }

    let mut sh_acc = eq7[0].mul(eta4.scale(n_rows_f).add(eta5));
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq7[ks].mul(eta4.scale(half_rows_f).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq7[ks + 1].mul(eta4.scale(half_rows_f).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = z[0]
        .mul(mid_zero)
        .mul(lane_w)
        .mul(one.sub(z[M0_IN - 1]).mul(zc_acc).add(z[M0_IN - 1].mul(sh_acc)));

    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF; N_LIBRA_ZC], r: &[EF; LOG_ROWS]) -> EF {
    let mut acc = a[0];
    let mut k = 1usize;
    for &ri in r {
        let mut pw = ri;
        for _d in 1..=DEG_ZC {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(ri);
            k += 1;
        }
    }
    acc
}

fn eval_libra_sh(b: &[EF; N_LIBRA_SH], rp: &[EF; LOG_ROWS]) -> EF {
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
    pub leaf: [F; LEAF0_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub sibs: [[Digest5; 2]; MERKLE3_DEPTH],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree1Opening {
    pub leaf: [EF; LEAF1_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub sibs: [[Digest5; 2]; MERKLE3_DEPTH],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerProofRv32 {
    pub rt0_in: Digest5,
    pub gkr4: Gkr4Proof,
    pub h_zc: EF,
    pub zc_sc: [[EF; DEG_ZC]; LOG_ROWS],
    pub col_eval: [EF; N_COLS],
    pub next_eval: [EF; N_NEXT],
    pub v_g_zc: EF,
    pub h_sh: EF,
    pub sh_sc: [[EF; 2]; LOG_ROWS],
    pub sigma_shift: EF,
    pub v_g_sh: EF,
    pub r0_sc: [[EF; 2]; K0_IN],
    pub r0_pow: [u64; K0_IN],
    pub rt1_in: Digest5,
    pub ood_y1: EF,
    pub q0_pow: u64,
    pub r1_sc: [[EF; 2]; K1_IN],
    pub r1_pow: [u64; K1_IN],
    pub a_final_in: [EF; FINAL_LEN_IN],
    pub fin_sc: [[EF; 2]; M_FINAL_IN],
    pub q1_pow: u64,
    pub tree0_openings: Vec<Tree0Opening>,
    pub tree1_openings: Vec<Tree1Opening>,
}

impl InnerProofRv32 {
    pub fn to_bytes(&self, cfg: InnerWhirConfig) -> Vec<u8> {
        let mut out = Vec::with_capacity(110_000);
        let push_f = |o: &mut Vec<u8>, v: F| o.extend_from_slice(&v.to_le_bytes());
        let push_d = |o: &mut Vec<u8>, d: &Digest5| {
            for &x in d { push_f(o, x); }
        };
        let push_ef = |o: &mut Vec<u8>, v: EF| o.extend_from_slice(&v.to_le_bytes());

        push_d(&mut out, &self.rt0_in);
        out.extend_from_slice(&self.gkr4.to_bytes());
        push_ef(&mut out, self.h_zc);
        for r in 0..LOG_ROWS {
            for k in 0..DEG_ZC { push_ef(&mut out, self.zc_sc[r][k]); }
        }
        for c in 0..N_COLS { push_ef(&mut out, self.col_eval[c]); }
        for j in 0..N_NEXT { push_ef(&mut out, self.next_eval[j]); }
        push_ef(&mut out, self.v_g_zc);
        push_ef(&mut out, self.h_sh);
        for r in 0..LOG_ROWS {
            push_ef(&mut out, self.sh_sc[r][0]);
            push_ef(&mut out, self.sh_sc[r][1]);
        }
        push_ef(&mut out, self.sigma_shift);
        push_ef(&mut out, self.v_g_sh);

        for s in 0..K0_IN {
            push_ef(&mut out, self.r0_sc[s][0]);
            push_ef(&mut out, self.r0_sc[s][1]);
            if cfg.fold_pow[0] > 0 {
                out.extend_from_slice(&self.r0_pow[s].to_le_bytes());
            }
        }
        push_d(&mut out, &self.rt1_in);
        push_ef(&mut out, self.ood_y1);
        if cfg.query_pow[0] > 0 {
            out.extend_from_slice(&self.q0_pow.to_le_bytes());
        }
        for s in 0..K1_IN {
            push_ef(&mut out, self.r1_sc[s][0]);
            push_ef(&mut out, self.r1_sc[s][1]);
            if cfg.fold_pow[1] > 0 {
                out.extend_from_slice(&self.r1_pow[s].to_le_bytes());
            }
        }
        for i in 0..FINAL_LEN_IN { push_ef(&mut out, self.a_final_in[i]); }
        for s in 0..M_FINAL_IN {
            push_ef(&mut out, self.fin_sc[s][0]);
            push_ef(&mut out, self.fin_sc[s][1]);
        }
        if cfg.query_pow[1] > 0 {
            out.extend_from_slice(&self.q1_pow.to_le_bytes());
        }
        for op in &self.tree0_openings {
            for &v in &op.leaf { push_f(&mut out, v); }
            for &v in &op.salt { push_f(&mut out, v); }
            for lvl in 0..MERKLE3_DEPTH {
                push_d(&mut out, &op.sibs[lvl][0]);
                push_d(&mut out, &op.sibs[lvl][1]);
            }
        }
        for op in &self.tree1_openings {
            for &v in &op.leaf { push_ef(&mut out, v); }
            for &v in &op.salt { push_f(&mut out, v); }
            for lvl in 0..MERKLE3_DEPTH {
                push_d(&mut out, &op.sibs[lvl][0]);
                push_d(&mut out, &op.sibs[lvl][1]);
            }
        }
        out
    }

    pub fn from_bytes(raw: &[u8], cfg: InnerWhirConfig) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            if *pos + n > raw.len() {
                return Err("InnerProofRv32 truncated".into());
            }
            let s = &raw[*pos..*pos + n];
            *pos += n;
            Ok(s)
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
        let read_u64 = |pos: &mut usize| -> Result<u64, String> {
            Ok(u64::from_le_bytes(take(pos, 8)?.try_into().unwrap()))
        };

        let rt0_in = read_d(&mut pos)?;
        let gkr4_slice = take(&mut pos, crate::gkr4_logup::GKR4_PROOF_BYTES)?;
        let gkr4 = Gkr4Proof::from_bytes(gkr4_slice)?;
        let h_zc = read_ef(&mut pos)?;
        let mut zc_sc = [[EF::ZERO; DEG_ZC]; LOG_ROWS];
        for r in 0..LOG_ROWS {
            for k in 0..DEG_ZC { zc_sc[r][k] = read_ef(&mut pos)?; }
        }
        let mut col_eval = [EF::ZERO; N_COLS];
        for c in 0..N_COLS { col_eval[c] = read_ef(&mut pos)?; }
        let mut next_eval = [EF::ZERO; N_NEXT];
        for j in 0..N_NEXT { next_eval[j] = read_ef(&mut pos)?; }
        let v_g_zc = read_ef(&mut pos)?;
        let h_sh = read_ef(&mut pos)?;
        let mut sh_sc = [[EF::ZERO; 2]; LOG_ROWS];
        for r in 0..LOG_ROWS {
            sh_sc[r] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
        }
        let sigma_shift = read_ef(&mut pos)?;
        let v_g_sh = read_ef(&mut pos)?;

        let mut r0_sc = [[EF::ZERO; 2]; K0_IN];
        let mut r0_pow = [0u64; K0_IN];
        for s in 0..K0_IN {
            r0_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
            if cfg.fold_pow[0] > 0 { r0_pow[s] = read_u64(&mut pos)?; }
        }
        let rt1_in = read_d(&mut pos)?;
        let ood_y1 = read_ef(&mut pos)?;
        let q0_pow = if cfg.query_pow[0] > 0 { read_u64(&mut pos)? } else { 0 };
        let mut r1_sc = [[EF::ZERO; 2]; K1_IN];
        let mut r1_pow = [0u64; K1_IN];
        for s in 0..K1_IN {
            r1_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
            if cfg.fold_pow[1] > 0 { r1_pow[s] = read_u64(&mut pos)?; }
        }
        let mut a_final_in = [EF::ZERO; FINAL_LEN_IN];
        for i in 0..FINAL_LEN_IN { a_final_in[i] = read_ef(&mut pos)?; }
        let mut fin_sc = [[EF::ZERO; 2]; M_FINAL_IN];
        for s in 0..M_FINAL_IN {
            fin_sc[s] = [read_ef(&mut pos)?, read_ef(&mut pos)?];
        }
        let q1_pow = if cfg.query_pow[1] > 0 { read_u64(&mut pos)? } else { 0 };

        let mut tree0_openings = Vec::with_capacity(Q0_IN);
        for _ in 0..Q0_IN {
            let mut leaf = [F::ZERO; LEAF0_ELEMS];
            for i in 0..LEAF0_ELEMS { leaf[i] = read_f(&mut pos)?; }
            let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
            let mut sibs = [[[F::ZERO; 5]; 2]; MERKLE3_DEPTH];
            for lvl in 0..MERKLE3_DEPTH {
                sibs[lvl] = [read_d(&mut pos)?, read_d(&mut pos)?];
            }
            tree0_openings.push(Tree0Opening { leaf, salt, sibs });
        }
        let mut tree1_openings = Vec::with_capacity(Q1_IN);
        for _ in 0..Q1_IN {
            let mut leaf = [EF::ZERO; LEAF1_ELEMS];
            for i in 0..LEAF1_ELEMS { leaf[i] = read_ef(&mut pos)?; }
            let salt = [read_f(&mut pos)?, read_f(&mut pos)?];
            let mut sibs = [[[F::ZERO; 5]; 2]; MERKLE3_DEPTH];
            for lvl in 0..MERKLE3_DEPTH {
                sibs[lvl] = [read_d(&mut pos)?, read_d(&mut pos)?];
            }
            tree1_openings.push(Tree1Opening { leaf, salt, sibs });
        }
        if pos != raw.len() {
            return Err(format!("trailing bytes in InnerProofRv32: {}", raw.len() - pos));
        }

        Ok(Self {
            rt0_in, gkr4, h_zc, zc_sc, col_eval, next_eval, v_g_zc,
            h_sh, sh_sc, sigma_shift, v_g_sh,
            r0_sc, r0_pow, rt1_in, ood_y1, q0_pow, r1_sc, r1_pow,
            a_final_in, fin_sc, q1_pow, tree0_openings, tree1_openings,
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
    pub bits: u32,
    pub nonce: u64,
    pub state0_out: F,
}

#[derive(Clone, Debug)]
pub struct Tree0QueryTrace {
    pub query_pos: usize,
    pub leaf_idx: usize,
    pub leaf: [F; LEAF0_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub leaf_digest: Digest5,
    pub leaf_perms: Vec<PermRecord>,
    pub merkle_trits: Vec<u8>,
    pub merkle_perms: Vec<PermRecord>,
    pub fold_layers: Vec<Vec<EF>>,
    pub folded_val: EF,
    pub u_j: F,
    pub eq_u_z1: EF,
    pub gamma_pow: EF,
    pub acc_s0: EF,
    pub acc_w0: EF,
}

#[derive(Clone, Debug)]
pub struct Tree1QueryTrace {
    pub query_pos: usize,
    pub leaf_idx: usize,
    pub leaf: [EF; LEAF1_ELEMS],
    pub salt: [F; SALT_ELEMS],
    pub leaf_digest: Digest5,
    pub leaf_perms: Vec<PermRecord>,
    pub merkle_trits: Vec<u8>,
    pub merkle_perms: Vec<PermRecord>,
    pub fold_layers: Vec<Vec<EF>>,
    pub folded_val: EF,
    pub u_j: F,
    pub a_final_eval: EF,
}

/// Complete verification trace emitted by `verify_inner_rv32im`, containing EVERY `DM-GL16`
/// permutation, 4-ary GKR layer, ZC/SH/WHIR sumcheck step, PoW check, 3-ary Merkle path,
/// and ELF stream values for Agent 3B's `8,192 × 64` outer recursive AIR.
#[derive(Clone, Debug)]
pub struct InnerVerificationTrace {
    pub pub_stmt: PubStmtBytes,
    pub pub_stmt_bytes: [u8; PUB_STMT_BYTES],
    pub inner_chal: InnerChalRv32,
    pub inner_chal_bytes: Vec<u8>,
    pub tau: [EF; LOG_ROWS],
    pub elf_stream_elems: Vec<F>,
    pub elf_stream_perms: Vec<PermRecord>,
    pub transcript_perms: Vec<PermRecord>,
    pub gkr4: Gkr4ClaimOut,
    pub pow_checks: Vec<PowCheckTrace>,
    pub zc_steps: Vec<SumcheckStepTrace>,
    pub sh_steps: Vec<SumcheckStepTrace>,
    pub r0_steps: Vec<SumcheckStepTrace>,
    pub r1_steps: Vec<SumcheckStepTrace>,
    pub fin_steps: Vec<SumcheckStepTrace>,
    pub pub_row_eval: PubRowEval,
    pub eq_tau_val: EF,
    pub eq_lu_val: EF,
    pub air_eval: EF,
    pub leaf_eval: EF,
    pub t_shift_val: EF,
    pub sigma_loc: EF,
    pub sigma_next: EF,
    pub whir_claim_init: EF,
    pub whir_claim_post_r0: EF,
    pub whir_claim_post_combine: EF,
    pub whir_claim_final: EF,
    pub w0_val: EF,
    pub w_ood_val: EF,
    pub sum_w0: EF,
    pub w_final_val: EF,
    pub f_fin_val: EF,
    pub tree0_queries: Vec<Tree0QueryTrace>,
    pub tree1_queries: Vec<Tree1QueryTrace>,
    pub total_dm_gl16_perms: usize,
}

// ===================================================================== Streaming 3-ary Merkle Builders

fn build_tree0_3ary(f0_mono: &[F], seed32: &[u8; 32]) -> Merkle3Tree {
    let n_cosets = 1usize << LB0_IN;           // 1,024
    let coset_len = 1usize << M0_IN;           // 65,536
    let q_per_coset = 1usize << (M0_IN - K0_IN); // 1,024
    let tw = precompute_twiddles(M0_IN);
    let w_n0 = F::two_adic_generator(LOG_N0_IN);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << TREE0_H];

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<(usize, usize, Vec<Digest5>)> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let mut leaf_f = [F::ZERO; LEAF0_ELEMS + SALT_ELEMS];
                let mut local = vec![[F::ZERO; 5]; (end - start) * q_per_coset];
                let mut shift = w_n0.pow(start as u64);
                for (ci, k) in (start..end).enumerate() {
                    eval_coset_base(f0_mono, M0_IN, shift, tw_ref, &mut buf);
                    let row_off = ci * q_per_coset;
                    for q in 0..q_per_coset {
                        let leaf_idx = (q << LB0_IN) | k;
                        for pos in 0..LEAF0_ELEMS {
                            let j = bitrev(pos, K0_IN);
                            leaf_f[pos] = buf[q + (j << (M0_IN - K0_IN))];
                        }
                        let salt = leaf_salt_f2(seed32, 0, leaf_idx);
                        leaf_f[LEAF0_ELEMS] = salt[0];
                        leaf_f[LEAF0_ELEMS + 1] = salt[1];
                        local[row_off + q] = hash_leaf(&leaf_f);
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
                leaf_digests[(q << LB0_IN) | k] = local[row_off + q];
            }
        }
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, MERKLE3_DEPTH)
}

fn open_tree0_leaf(
    f0_mono: &[F],
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> ([F; LEAF0_ELEMS], [F; SALT_ELEMS]) {
    let k = leaf_idx & ((1 << LB0_IN) - 1);
    let q = leaf_idx >> LB0_IN;
    let w_n0 = F::two_adic_generator(LOG_N0_IN);
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0_IN];
    eval_coset_base(f0_mono, M0_IN, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0_IN);
        vals[pos] = buf[q + (j << (M0_IN - K0_IN))];
    }
    (vals, leaf_salt_f2(seed32, 0, leaf_idx))
}

fn build_tree1_3ary(f1_mono: &[EF], seed32: &[u8; 32]) -> Merkle3Tree {
    let n_cosets = 1usize << LB1_IN;           // 32,768
    let coset_len = 1usize << M1_IN;           // 1,024
    let q_per_coset = 1usize << (M1_IN - K1_IN); // 32
    let tw = precompute_twiddles(M1_IN);
    let w_n1 = F::two_adic_generator(LOG_N1_IN);

    let mut leaf_digests = vec![[F::ZERO; 5]; 1usize << TREE1_H];

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let per_t = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<(usize, usize, Vec<Digest5>)> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * per_t;
            let end = (start + per_t).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![EF::ZERO; coset_len];
                let mut leaf_f = [F::ZERO; LEAF1_ELEMS * 3 + SALT_ELEMS];
                let mut local = vec![[F::ZERO; 5]; (end - start) * q_per_coset];
                let mut shift = w_n1.pow(start as u64);
                for (ci, c) in (start..end).enumerate() {
                    eval_coset_ef(f1_mono, M1_IN, shift, tw_ref, &mut buf);
                    let row_off = ci * q_per_coset;
                    for q in 0..q_per_coset {
                        let leaf_idx = (q << LB1_IN) | c;
                        for pos in 0..LEAF1_ELEMS {
                            let j = bitrev(pos, K1_IN);
                            let v = buf[q + (j << (M1_IN - K1_IN))];
                            leaf_f[3 * pos] = v.0[0];
                            leaf_f[3 * pos + 1] = v.0[1];
                            leaf_f[3 * pos + 2] = v.0[2];
                        }
                        let salt = leaf_salt_f2(seed32, 1, leaf_idx);
                        leaf_f[LEAF1_ELEMS * 3] = salt[0];
                        leaf_f[LEAF1_ELEMS * 3 + 1] = salt[1];
                        local[row_off + q] = hash_leaf(&leaf_f);
                    }
                    shift = shift.mul(w_n1);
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
                leaf_digests[(q << LB1_IN) | c] = local[row_off + q];
            }
        }
    }
    Merkle3Tree::from_leaves_with_depth(leaf_digests, MERKLE3_DEPTH)
}

fn open_tree1_leaf(
    f1_mono: &[EF],
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> ([EF; LEAF1_ELEMS], [F; SALT_ELEMS]) {
    let c = leaf_idx & ((1 << LB1_IN) - 1);
    let q = leaf_idx >> LB1_IN;
    let w_n1 = F::two_adic_generator(LOG_N1_IN);
    let shift = w_n1.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << M1_IN];
    eval_coset_ef(f1_mono, M1_IN, shift, tw, &mut buf);
    let mut vals = [EF::ZERO; LEAF1_ELEMS];
    for pos in 0..LEAF1_ELEMS {
        let j = bitrev(pos, K1_IN);
        vals[pos] = buf[q + (j << (M1_IN - K1_IN))];
    }
    (vals, leaf_salt_f2(seed32, 1, leaf_idx))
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

// ===================================================================== Prover

pub fn prove_inner_rv32im(
    trace_raw: &[[F; N_COLS]],
    stmt: &PublicStatement,
    zk_seed: u64,
    cfg: InnerWhirConfig,
    defect: ProofDefect,
) -> InnerProofRv32 {
    assert_eq!(stmt.profile.log_rows, LOG_ROWS);
    assert_eq!(trace_raw.len(), N_ROWS);
    let seed32 = expand_zk_seed_u64(zk_seed);
    let pub_stmt = PubStmtBytes::from_statement(stmt);

    // 1. Apply B2 row blinding
    let mut trace = trace_raw.to_vec();
    let mut b2_rand = vec![F::ZERO; N_BLIND * N_COLS];
    fill_randomizer(&seed32, b"B2RN", &mut b2_rand);
    apply_b2_blinding(&mut trace, Rv32Profile::REC3_M16, &b2_rand);

    // 2. Build B1 full hypercube f0_evals (length 2^16 = 65,536)
    let mut f0_evals = vec![F::ZERO; 1usize << M0_IN];
    let mut b1_rand = vec![F::ZERO; 1usize << (M0_IN - 1)];
    fill_randomizer(&seed32, b"B1RN", &mut b1_rand);
    for i in 0..(1usize << (M0_IN - 1)) {
        f0_evals[2 * i + 1] = b1_rand[i];
    }
    for r in 0..N_ROWS {
        for c in 0..N_COLS {
            let idx = (c << (LOG_ROWS + 1)) | (r << 1);
            f0_evals[idx] = trace[r][c];
        }
    }

    // Extract Libra ZC & SH masks from B1 slots
    let mut libra_zc = [EF::ZERO; N_LIBRA_ZC];
    for k in 0..N_LIBRA_ZC {
        let base = 1 | (k << (M0_IN - 8));
        libra_zc[k] = EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]]);
    }
    let mut libra_sh = [EF::ZERO; N_LIBRA_SH];
    for k in 0..N_LIBRA_SH {
        let base = 1 | (k << (M0_IN - 8)) | (1usize << (M0_IN - 1));
        libra_sh[k] = EF([f0_evals[base], f0_evals[base | 2], f0_evals[base | 4]]);
    }

    let mut h_zc = libra_zc[0].scale(F(N_ROWS as u64));
    for k in 1..N_LIBRA_ZC {
        h_zc = h_zc.add(libra_zc[k].scale(F((N_ROWS / 2) as u64)));
    }
    let mut h_sh = libra_sh[0].scale(F(N_ROWS as u64));
    for k in 1..N_LIBRA_SH {
        h_sh = h_sh.add(libra_sh[k].scale(F((N_ROWS / 2) as u64)));
    }

    // 3. Commit f0 via 3-ary DM-GL16 Merkle tree (Tree 0, depth 13)
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0_IN);
    let tree0 = build_tree0_3ary(&f0_mono, &seed32);
    let rt0_in = tree0.root();

    let mut tr = Gl16Transcript::init();
    tr.absorb(&cfg.header_elems());
    tr.absorb(&pub_stmt.to_transcript_elems());
    tr.absorb_digest(&rt0_in);

    // 4. 4-ary 1-Phase GKR-LogUp (8,192 = 2 × 4^6 leaves)
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let pub_tabs = PublicRowTables::build(stmt, gamma_lu);
    let (p_leaves, q_leaves) =
        build_gkr_leaves(&trace, &pub_tabs, Rv32Profile::REC3_M16, gamma_lu, beta_lu);

    let gkr_def = match defect {
        ProofDefect::GkrSumcheck => Gkr4Defect::SumcheckRound,
        ProofDefect::GkrLayer0ZeroDenom => Gkr4Defect::ZeroDenomLayer0,
        ProofDefect::GkrChildBoundary => Gkr4Defect::ChildBoundary,
        _ => Gkr4Defect::None,
    };
    let (gkr4, gkr_out) = prove_gkr4_logup(&p_leaves, &q_leaves, &mut tr, gkr_def);
    let r_group: [EF; LOG_GROUPS] = gkr_out.r_leaf[0..LOG_GROUPS].try_into().unwrap();
    let r_row_lu = &gkr_out.r_leaf[LOG_GROUPS..];

    // 5. Batched Deg-8 Outer Zerocheck (AIR + GKR Leaf + Libra ZC)
    tr.absorb_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        tau[i] = tr.squeeze_ef();
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(h_zc));

    let mut eq_tau_cur = build_eq_table(&tau);
    let mut eq_lu_cur = build_eq_table(r_row_lu);
    let mut cols_cur: Vec<[EF; N_COLS]> = (0..N_ROWS)
        .map(|r| {
            let mut arr = [EF::ZERO; N_COLS];
            for c in 0..N_COLS { arr[c] = EF::from_base(trace[r][c]); }
            arr
        })
        .collect();
    let mut next_cur: Vec<[EF; N_NEXT]> = (0..N_ROWS)
        .map(|r| {
            let nr = shift_row(r, N_ROWS);
            [
                EF::from_base(trace[nr][NEXT_COLS[0]]),
                EF::from_base(trace[nr][NEXT_COLS[1]]),
                EF::from_base(trace[nr][NEXT_COLS[2]]),
                EF::from_base(trace[nr][NEXT_COLS[3]]),
            ]
        })
        .collect();
    let mut pub_cur: Vec<PubRowEval> = (0..N_ROWS).map(|r| pub_tabs.at_row(r)).collect();

    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_sc = [[EF::ZERO; DEG_ZC]; LOG_ROWS];
    let mut libra_prefix = libra_zc[0];
    let mut libra_rem_sums = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        let mut s = EF::ZERO;
        for d in 1..=DEG_ZC {
            s = s.add(libra_zc[1 + i * DEG_ZC + (d - 1)]);
        }
        libra_rem_sums[i] = s;
    }

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);

    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let rem_bits = LOG_ROWS - 1 - round;
        let mut suffix_libra = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            suffix_libra = suffix_libra.add(libra_rem_sums[j].scale(F(1u64 << (rem_bits - 1))));
        }
        let mult_rem = F(1u64 << rem_bits);

        let eval_range = |b_start: usize, b_end: usize| -> [EF; 9] {
            let mut ys = [EF::ZERO; 9];
            let mut x_pt = [EF::ZERO; LOG_ROWS];
            for k in 0..round { x_pt[k] = r_zc[k]; }
            for b in b_start..b_end {
                for bit in 0..rem_bits {
                    x_pt[round + 1 + bit] = if (b >> bit) & 1 == 1 { EF::ONE } else { EF::ZERO };
                }
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let et0 = eq_tau_cur[i0]; let det = eq_tau_cur[i1].sub(et0);
                let el0 = eq_lu_cur[i0]; let del = eq_lu_cur[i1].sub(el0);
                let c0 = &cols_cur[i0]; let c1 = &cols_cur[i1];
                let n0 = &next_cur[i0]; let n1 = &next_cur[i1];
                let p0 = &pub_cur[i0]; let p1 = &pub_cur[i1];

                let mut dc = [EF::ZERO; N_COLS];
                for j in 0..N_COLS { dc[j] = c1[j].sub(c0[j]); }
                let mut dn = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT { dn[j] = n1[j].sub(n0[j]); }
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

                for t in 0..9 {
                    x_pt[round] = EF::from_base(F(t as u64));
                    let rc = eval_row_coords(&x_pt);
                    let air_v = eval_rv32im_air(
                        &rc, &cur_c, &cur_n, &cur_p, stmt.pc_init, stmt.exit_code, alpha_air,
                    );
                    let leaf_v = eval_rv32im_leaf_combined(
                        &rc, &cur_c, &cur_n, &cur_p, gamma_lu, beta_lu, &r_group, lambda_lu,
                    );
                    ys[t] = ys[t].add(cur_et.mul(air_v).add(kappa.mul(cur_el.mul(leaf_v))));
                    if t < 8 {
                        cur_et = cur_et.add(det);
                        cur_el = cur_el.add(del);
                        for j in 0..N_COLS { cur_c[j] = cur_c[j].add(dc[j]); }
                        for j in 0..N_NEXT { cur_n[j] = cur_n[j].add(dn[j]); }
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
            let parts: Vec<[EF; 9]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let st = t * chunk;
                    let en = (st + chunk).min(half);
                    if st >= en { continue; }
                    let er = &eval_range;
                    hs.push(s.spawn(move || er(st, en)));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut acc = [EF::ZERO; 9];
            for p in parts {
                for t in 0..9 { acc[t] = acc[t].add(p[t]); }
            }
            acc
        } else {
            eval_range(0, half)
        };

        for t in 0..9 {
            let tf = EF::from_base(F(t as u64));
            let mut g_cur = libra_prefix;
            let mut pw = tf;
            for d in 1..=DEG_ZC {
                g_cur = g_cur.add(libra_zc[1 + round * DEG_ZC + (d - 1)].mul(pw));
                pw = pw.mul(tf);
            }
            let libra_tot = g_cur.scale(mult_rem).add(suffix_libra);
            ys[t] = ys[t].add(rho_zc.mul(libra_tot));
        }

        let mut coeffs = interp_deg8(&ys);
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
        for i in 1..8 { c1 = c1.sub(send[i]); }
        let full_c = [send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);

        let mut pw = ri;
        for d in 1..=DEG_ZC {
            libra_prefix = libra_prefix.add(libra_zc[1 + round * DEG_ZC + (d - 1)].mul(pw));
            pw = pw.mul(ri);
        }

        let mut net = Vec::with_capacity(half);
        let mut nel = Vec::with_capacity(half);
        let mut nc = Vec::with_capacity(half);
        let mut nn = Vec::with_capacity(half);
        let mut np = Vec::with_capacity(half);
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            net.push(eq_tau_cur[i0].add(ri.mul(eq_tau_cur[i1].sub(eq_tau_cur[i0]))));
            nel.push(eq_lu_cur[i0].add(ri.mul(eq_lu_cur[i1].sub(eq_lu_cur[i0]))));
            let mut fc = [EF::ZERO; N_COLS];
            for j in 0..N_COLS {
                fc[j] = cols_cur[i0][j].add(ri.mul(cols_cur[i1][j].sub(cols_cur[i0][j])));
            }
            nc.push(fc);
            let mut fnx = [EF::ZERO; N_NEXT];
            for j in 0..N_NEXT {
                fnx[j] = next_cur[i0][j].add(ri.mul(next_cur[i1][j].sub(next_cur[i0][j])));
            }
            nn.push(fnx);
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
    }

    let mut col_eval = cols_cur[0];
    if defect == ProofDefect::AirCol {
        col_eval[0] = col_eval[0].add(EF::ONE);
    }
    let next_eval = next_cur[0];
    let v_g_zc = eval_libra_zc(&libra_zc, &r_zc);
    let mut all_out = Vec::with_capacity(N_COLS + N_NEXT + 1);
    all_out.extend_from_slice(&col_eval);
    all_out.extend_from_slice(&next_eval);
    all_out.push(v_g_zc);
    tr.absorb_efs(&all_out);

    // 6. Deg-2 Outer Shift Sumcheck
    tr.absorb_ef(h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));

    let mut shift_t = build_shift_t_table(&r_zc);
    let mut sigma_cur: Vec<EF> = (0..N_ROWS)
        .map(|r| {
            let mut acc = EF::ZERO;
            let mut bpow = EF::ONE;
            for j in 0..N_NEXT {
                acc = acc.add(bpow.scale(trace[r][NEXT_COLS[j]]));
                bpow = bpow.mul(beta_sh);
            }
            acc
        })
        .collect();

    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_sc = [[EF::ZERO; 2]; LOG_ROWS];
    let mut lsh_pref = libra_sh[0];
    let mut lsh_rem = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        lsh_rem[i] = libra_sh[1 + 2 * i].add(libra_sh[1 + 2 * i + 1]);
    }
    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let rem_bits = LOG_ROWS - 1 - round;
        let mut suf = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            suf = suf.add(lsh_rem[j].scale(F(1u64 << (rem_bits - 1))));
        }
        let mult_rem = F(1u64 << rem_bits);

        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            let t0 = shift_t[i0]; let t1 = shift_t[i1];
            let s0 = sigma_cur[i0]; let s1 = sigma_cur[i1];
            y0 = y0.add(t0.mul(s0));
            y1 = y1.add(t1.mul(s1));
            y2 = y2.add(t1.add(t1).sub(t0).mul(s1.add(s1).sub(s0)));
        }
        let b1 = libra_sh[1 + 2 * round];
        let b2 = libra_sh[1 + 2 * round + 1];
        for (t, y_slot) in [&mut y0, &mut y1, &mut y2].into_iter().enumerate() {
            let tf = EF::from_base(F(t as u64));
            let g_v = lsh_pref.add(b1.mul(tf)).add(b2.mul(tf.square()));
            *y_slot = y_slot.add(rho_sh.mul(g_v.scale(mult_rem).add(suf)));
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
        lsh_pref = lsh_pref.add(b1.mul(ri)).add(b2.mul(ri.square()));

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
    let v_g_sh = eval_libra_sh(&libra_sh, &r_sh);
    tr.absorb_efs(&[sigma_shift, v_g_sh]);

    // 7. Initial WHIR claim + full weight table w_cur[0..2^16]
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let mut whir_claim = sigma_loc
        .add(eta.mul(sigma_shift))
        .add(eta2.mul(h_zc))
        .add(eta3.mul(v_g_zc))
        .add(eta4.mul(h_sh))
        .add(eta5.mul(v_g_sh));

    let eq_rzc = build_eq_table(&r_zc);
    let eq_rsh = build_eq_table(&r_sh);
    let mut col_g = [EF::ONE; N_COLS];
    for c in 1..N_COLS { col_g[c] = col_g[c - 1].mul(gamma_col); }
    let mut col_b = [EF::ZERO; N_COLS];
    let mut bpow = EF::ONE;
    for j in 0..N_NEXT {
        col_b[NEXT_COLS[j]] = bpow;
        bpow = bpow.mul(beta_sh);
    }

    let mut w_cur = vec![EF::ZERO; 1usize << M0_IN];
    for r in 0..N_ROWS {
        let er = eq_rzc[r];
        let es = eq_rsh[r].mul(eta);
        for c in 0..N_COLS {
            let idx = (c << (LOG_ROWS + 1)) | (r << 1);
            w_cur[idx] = er.mul(col_g[c]).add(es.mul(col_b[c]));
        }
    }
    let mut set_libra_w = |idx_base: usize, w_ef: EF| {
        w_cur[idx_base] = w_ef;
        w_cur[idx_base | 2] = w_ef.mul(EF::U);
        w_cur[idx_base | 4] = w_ef.mul(EF::U2);
    };
    set_libra_w(1, eta2.scale(F(N_ROWS as u64)).add(eta3));
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            set_libra_w(1 | (k << (M0_IN - 8)), eta2.scale(F((N_ROWS / 2) as u64)).add(eta3.mul(rp)));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }
    let sh_bit = 1usize << (M0_IN - 1);
    set_libra_w(1 | sh_bit, eta4.scale(F(N_ROWS as u64)).add(eta5));
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        set_libra_w(1 | (ks << (M0_IN - 8)) | sh_bit, eta4.scale(F((N_ROWS / 2) as u64)).add(eta5.mul(r1)));
        set_libra_w(1 | ((ks + 1) << (M0_IN - 8)) | sh_bit, eta4.scale(F((N_ROWS / 2) as u64)).add(eta5.mul(r2)));
        ks += 2;
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();

    // 8. WHIR Round 0: K0 = 6 fold steps -> commit f1 (Tree 1) -> OOD -> Q0 = 23 queries
    let mut r0_sc = [[EF::ZERO; 2]; K0_IN];
    let mut r0_pow = [0u64; K0_IN];
    let mut alphas_0 = [EF::ZERO; K0_IN];
    for s in 0..K0_IN {
        let (send, nonce, a) = run_fold_sc_step(
            &mut f_cur,
            &mut w_cur,
            &mut whir_claim,
            &mut tr,
            cfg.fold_pow[0],
            defect == ProofDefect::PowFold && s == 0,
        );
        r0_sc[s] = send;
        r0_pow[s] = nonce;
        alphas_0[s] = a;
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1_IN);
    let tree1 = build_tree1_3ary(&f1_mono, &seed32);
    let rt1_in = tree1.root();
    tr.absorb_digest(&rt1_in);

    let ood_z1 = tr.squeeze_ef();
    let ood_pt1 = pow_vec_ef(ood_z1, M1_IN);
    let mut ood_y1 = eval_mono_mle(&f1_mono, &ood_pt1);
    if defect == ProofDefect::OodVal {
        ood_y1 = ood_y1.add(EF::ONE);
    }
    tr.absorb_ef(ood_y1);

    let q0_pow = if cfg.query_pow[0] > 0 {
        if defect == ProofDefect::PowQuery {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.check_pow(cfg.query_pow[0], bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(cfg.query_pow[0])
        }
    } else {
        0
    };
    let q0_idx = tr.squeeze_indices_raw(Q0_IN, TREE0_H);
    let gamma_0 = tr.squeeze_ef();

    let tw0 = precompute_twiddles(M0_IN);
    let w_t20 = F::two_adic_generator(TREE0_H);
    let mut tree0_openings = Vec::with_capacity(Q0_IN);
    let mut folded0 = Vec::with_capacity(Q0_IN);
    for (qi, &leaf_idx) in q0_idx.iter().enumerate() {
        let (mut vals, salt) = open_tree0_leaf(&f0_mono, &seed32, leaf_idx, &tw0);
        let sibs_vec = tree0.open(leaf_idx);
        let mut sibs: [[Digest5; 2]; MERKLE3_DEPTH] = sibs_vec.try_into().unwrap();
        let (fv, _) = fold_leaf_base_k6_traced(&vals, leaf_idx, &alphas_0);
        if defect == ProofDefect::MerkleLeaf0 && qi == 0 {
            vals[0] = vals[0].add(F::ONE);
        }
        if defect == ProofDefect::MerkleSibling0 && qi == 0 {
            sibs[5][1][0] = sibs[5][1][0].add(F::ONE);
        }
        folded0.push(fv);
        tree0_openings.push(Tree0Opening { leaf: vals, salt, sibs });
    }

    // Add OOD + Q0 queries to w_cur and whir_claim
    let eq_ood = build_eq_table(&ood_pt1);
    let mut gpow = gamma_0;
    for i in 0..(1 << M1_IN) {
        w_cur[i] = w_cur[i].add(gpow.mul(eq_ood[i]));
    }
    whir_claim = whir_claim.add(gpow.mul(ood_y1));
    gpow = gpow.mul(gamma_0);
    for (j, &leaf_idx) in q0_idx.iter().enumerate() {
        let u_j = w_t20.pow(leaf_idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u_j, M1_IN));
        for i in 0..(1 << M1_IN) {
            w_cur[i] = w_cur[i].add(gpow.mul(eq_u[i]));
        }
        whir_claim = whir_claim.add(gpow.mul(folded0[j]));
        gpow = gpow.mul(gamma_0);
    }

    // 9. WHIR Round 1: K1 = 5 fold steps -> a_final[32] -> M_FINAL = 5 SC -> Q1 = 16 queries
    let mut r1_sc = [[EF::ZERO; 2]; K1_IN];
    let mut r1_pow = [0u64; K1_IN];
    for s in 0..K1_IN {
        let (send, nonce, _) = run_fold_sc_step(
            &mut f_cur,
            &mut w_cur,
            &mut whir_claim,
            &mut tr,
            cfg.fold_pow[1],
            false,
        );
        r1_sc[s] = send;
        r1_pow[s] = nonce;
    }

    let mut a_final_vec = f_cur.clone();
    evals_to_monomials_ef(&mut a_final_vec, M_FINAL_IN);
    let a_final_in: [EF; FINAL_LEN_IN] = a_final_vec.try_into().unwrap();
    tr.absorb_efs(&a_final_in);

    let mut fin_sc = [[EF::ZERO; 2]; M_FINAL_IN];
    for s in 0..M_FINAL_IN {
        let (send, _, _) = run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, 0, false);
        fin_sc[s] = send;
    }

    let q1_pow = if cfg.query_pow[1] > 0 { tr.grind_pow(cfg.query_pow[1]) } else { 0 };
    let q1_idx = tr.squeeze_indices_raw(Q1_IN, TREE1_H);

    let tw1 = precompute_twiddles(M1_IN);
    let mut tree1_openings = Vec::with_capacity(Q1_IN);
    for (qi, &leaf_idx) in q1_idx.iter().enumerate() {
        let (vals, salt) = open_tree1_leaf(&f1_mono, &seed32, leaf_idx, &tw1);
        let sibs_vec = tree1.open(leaf_idx);
        let mut sibs: [[Digest5; 2]; MERKLE3_DEPTH] = sibs_vec.try_into().unwrap();
        if defect == ProofDefect::MerkleSibling1 && qi == 0 {
            sibs[7][0][2] = sibs[7][0][2].add(F::ONE);
        }
        tree1_openings.push(Tree1Opening { leaf: vals, salt, sibs });
    }

    InnerProofRv32 {
        rt0_in, gkr4, h_zc, zc_sc, col_eval, next_eval, v_g_zc,
        h_sh, sh_sc, sigma_shift, v_g_sh,
        r0_sc, r0_pow, rt1_in, ood_y1, q0_pow, r1_sc, r1_pow,
        a_final_in, fin_sc, q1_pow, tree0_openings, tree1_openings,
    }
}

// ===================================================================== Independent Native Verifier + Trace Recorder

/// Independent native verifier for `REC3-RV32IM-v1` inner proofs, recording the complete
/// `InnerVerificationTrace` (every `DM-GL16` perm, 4-ary GKR layer, ZC/SH/WHIR SC, PoW,
/// 3-ary Merkle path, and ELF stream values) for Agent 3B's outer recursive AIR.
pub fn verify_inner_rv32im(
    proof: &InnerProofRv32,
    stmt: &PublicStatement,
    cfg: InnerWhirConfig,
) -> Result<InnerVerificationTrace, String> {
    if stmt.profile.log_rows != LOG_ROWS {
        return Err(format!("expected LOG_ROWS {}, got {}", LOG_ROWS, stmt.profile.log_rows));
    }
    if proof.tree0_openings.len() != Q0_IN {
        return Err(format!("expected {} Tree 0 openings, got {}", Q0_IN, proof.tree0_openings.len()));
    }
    if proof.tree1_openings.len() != Q1_IN {
        return Err(format!("expected {} Tree 1 openings, got {}", Q1_IN, proof.tree1_openings.len()));
    }

    // 0. Recompute & verify PROG_HASH_GL16 from ELF stream (recording 292 perms for Agent 3B)
    let (computed_prog_hash, elf_stream_elems, elf_stream_perms) =
        compute_prog_hash_gl16_traced(stmt.pc_init, &stmt.rom, &stmt.elf_init);
    if computed_prog_hash != stmt.prog_hash_gl16 {
        return Err("PROG_HASH_GL16 mismatch against ELF ROM/init".into());
    }

    let pub_stmt = PubStmtBytes::from_statement(stmt);
    let pub_stmt_bytes = pub_stmt.to_bytes();
    // Validate canonical round-trip
    let _ = PubStmtBytes::from_bytes(&pub_stmt_bytes)?;

    let mut tr = Gl16Transcript::init_with_trace(true);
    tr.absorb(&cfg.header_elems());
    tr.absorb(&pub_stmt.to_transcript_elems());
    tr.absorb_digest(&proof.rt0_in);

    let mut pow_checks = Vec::with_capacity(K0_IN + K1_IN + 2);

    // 1. Verify 4-ary 1-Phase GKR-LogUp
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let gkr4_out = verify_gkr4_logup(&proof.gkr4, &mut tr)?;
    let r_group: [EF; LOG_GROUPS] = gkr4_out.r_leaf[0..LOG_GROUPS].try_into().unwrap();
    let r_row_lu: [EF; LOG_ROWS] = gkr4_out.r_leaf[LOG_GROUPS..].try_into().unwrap();

    // 2. Verify Batched Deg-8 Outer Zerocheck
    tr.absorb_ef(proof.h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        tau[i] = tr.squeeze_ef();
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let leaf_target = gkr4_out.p_leaf.add(lambda_lu.mul(gkr4_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(proof.h_zc));
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_steps = Vec::with_capacity(LOG_ROWS);
    for round in 0..LOG_ROWS {
        let claim_in = zc_claim;
        let send = proof.zc_sc[round];
        tr.absorb_efs(&send);
        let mut c1 = zc_claim.sub(send[0].add(send[0]));
        for i in 1..DEG_ZC { c1 = c1.sub(send[i]); }
        let full_c = vec![
            send[0], c1, send[1], send[2], send[3], send[4], send[5], send[6], send[7],
        ];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);
        zc_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: full_c,
            challenge: ri,
            claim_out: zc_claim,
        });
    }

    let mut all_out = Vec::with_capacity(N_COLS + N_NEXT + 1);
    all_out.extend_from_slice(&proof.col_eval);
    all_out.extend_from_slice(&proof.next_eval);
    all_out.push(proof.v_g_zc);
    tr.absorb_efs(&all_out);

    let rc = eval_row_coords(&r_zc);
    let pub_elf = eval_pub_elf_at_point(stmt, &r_zc, gamma_lu);
    let pub_row_eval = pub_row_eval_from_elf_and_io(
        &rc,
        &pub_elf,
        pub_stmt.active_pub_in(),
        pub_stmt.active_pub_out(),
        &r_zc,
        gamma_lu,
    );
    let eq_tau_val = eval_eq(&tau, &r_zc);
    let eq_lu_val = eval_eq(&r_row_lu, &r_zc);
    let air_eval = eval_rv32im_air(
        &rc,
        &proof.col_eval,
        &proof.next_eval,
        &pub_row_eval,
        stmt.pc_init,
        stmt.exit_code,
        alpha_air,
    );
    let leaf_eval = eval_rv32im_leaf_combined(
        &rc,
        &proof.col_eval,
        &proof.next_eval,
        &pub_row_eval,
        gamma_lu,
        beta_lu,
        &r_group,
        lambda_lu,
    );
    let expected_zc = eq_tau_val
        .mul(air_eval)
        .add(kappa.mul(eq_lu_val.mul(leaf_eval)))
        .add(rho_zc.mul(proof.v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer batched zerocheck terminal check failed".into());
    }

    // 3. Verify Deg-2 Outer Shift Sumcheck
    tr.absorb_ef(proof.h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sigma_next = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sigma_next = sigma_next.add(bp.mul(proof.next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sigma_next.add(rho_sh.mul(proof.h_sh));
    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_steps = Vec::with_capacity(LOG_ROWS);
    for round in 0..LOG_ROWS {
        let claim_in = sh_claim;
        let [c0, c2] = proof.sh_sc[round];
        tr.absorb_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
        sh_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: ri,
            claim_out: sh_claim,
        });
    }
    tr.absorb_efs(&[proof.sigma_shift, proof.v_g_sh]);
    let t_shift_val = eval_shift_t(&r_zc, &r_sh);
    let expected_sh = t_shift_val.mul(proof.sigma_shift).add(rho_sh.mul(proof.v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 4. Initial WHIR claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(proof.col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let whir_claim_init = sigma_loc
        .add(eta.mul(proof.sigma_shift))
        .add(eta2.mul(proof.h_zc))
        .add(eta3.mul(proof.v_g_zc))
        .add(eta4.mul(proof.h_sh))
        .add(eta5.mul(proof.v_g_sh));

    // 5. WHIR Round 0 Sumcheck (K0 = 6)
    let mut whir_claim = whir_claim_init;
    let mut alphas_0 = [EF::ZERO; K0_IN];
    let mut r0_steps = Vec::with_capacity(K0_IN);
    for s in 0..K0_IN {
        let claim_in = whir_claim;
        let [c0, c2] = proof.r0_sc[s];
        tr.absorb_efs(&[c0, c2]);
        if cfg.fold_pow[0] > 0 {
            if !tr.check_pow(cfg.fold_pow[0], proof.r0_pow[s]) {
                return Err(format!("WHIR R0 fold PoW {} failed", s));
            }
            pow_checks.push(PowCheckTrace {
                label: "r0_fold",
                bits: cfg.fold_pow[0],
                nonce: proof.r0_pow[s],
                state0_out: tr.state[0],
            });
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas_0[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        r0_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }
    let whir_claim_post_r0 = whir_claim;

    // rt1 + OOD + Q0 PoW + Q0 raw indices + gamma_0
    tr.absorb_digest(&proof.rt1_in);
    let ood_z1 = tr.squeeze_ef();
    tr.absorb_ef(proof.ood_y1);
    if cfg.query_pow[0] > 0 {
        if !tr.check_pow(cfg.query_pow[0], proof.q0_pow) {
            return Err("WHIR R0 query PoW failed".into());
        }
        pow_checks.push(PowCheckTrace {
            label: "q0_query",
            bits: cfg.query_pow[0],
            nonce: proof.q0_pow,
            state0_out: tr.state[0],
        });
    }
    let q0_idx: [usize; Q0_IN] = tr.squeeze_indices_raw(Q0_IN, TREE0_H).try_into().unwrap();
    let gamma_0 = tr.squeeze_ef();

    // Advance R1 & Final transcript to get alphas_1, alphas_fin, q1_idx
    let mut alphas_1 = [EF::ZERO; K1_IN];
    for s in 0..K1_IN {
        tr.absorb_efs(&proof.r1_sc[s]);
        if cfg.fold_pow[1] > 0 {
            if !tr.check_pow(cfg.fold_pow[1], proof.r1_pow[s]) {
                return Err(format!("WHIR R1 fold PoW {} failed", s));
            }
            pow_checks.push(PowCheckTrace {
                label: "r1_fold",
                bits: cfg.fold_pow[1],
                nonce: proof.r1_pow[s],
                state0_out: tr.state[0],
            });
        }
        alphas_1[s] = tr.squeeze_ef();
    }

    tr.absorb_efs(&proof.a_final_in);

    let mut alphas_fin = [EF::ZERO; M_FINAL_IN];
    for s in 0..M_FINAL_IN {
        tr.absorb_efs(&proof.fin_sc[s]);
        alphas_fin[s] = tr.squeeze_ef();
    }

    if cfg.query_pow[1] > 0 {
        if !tr.check_pow(cfg.query_pow[1], proof.q1_pow) {
            return Err("WHIR R1 query PoW failed".into());
        }
        pow_checks.push(PowCheckTrace {
            label: "q1_query",
            bits: cfg.query_pow[1],
            nonce: proof.q1_pow,
            state0_out: tr.state[0],
        });
    }
    let q1_idx: [usize; Q1_IN] = tr.squeeze_indices_raw(Q1_IN, TREE1_H).try_into().unwrap();
    let transcript_perms = tr.take_trace();

    // z_full = [alphas_0(6), alphas_1(5), alphas_fin(5)] (len 16); z_1 = z_full[6..16] (len 10)
    let mut z_full = [EF::ZERO; M0_IN];
    z_full[0..K0_IN].copy_from_slice(&alphas_0);
    z_full[K0_IN..K0_IN + K1_IN].copy_from_slice(&alphas_1);
    z_full[K0_IN + K1_IN..M0_IN].copy_from_slice(&alphas_fin);
    let z_1 = &z_full[K0_IN..M0_IN];

    // 6. Verify Tree 0 openings (23 raw queries: 6-perm leaf + 13-perm 3-ary Merkle + K0=6 fold)
    let w_t20 = F::two_adic_generator(TREE0_H);
    let mut sum_s0 = EF::ZERO;
    let mut sum_w0 = EF::ZERO;
    let mut g0_pow = gamma_0.square();
    let mut tree0_queries = Vec::with_capacity(Q0_IN);
    let mut leaf0_buf = [F::ZERO; LEAF0_ELEMS + SALT_ELEMS];

    for j in 0..Q0_IN {
        let idx = q0_idx[j];
        let op = &proof.tree0_openings[j];
        leaf0_buf[0..LEAF0_ELEMS].copy_from_slice(&op.leaf);
        leaf0_buf[LEAF0_ELEMS..LEAF0_ELEMS + SALT_ELEMS].copy_from_slice(&op.salt);
        let (leaf_digest, leaf_perms) = hash_leaf_traced(&leaf0_buf);
        let (ok, _, merkle_trits, merkle_perms) =
            Merkle3Tree::verify_path_traced(proof.rt0_in, idx, leaf_digest, &op.sibs);
        if !ok {
            return Err(format!("Tree 0 3-ary Merkle path failed at query {} (idx {})", j, idx));
        }
        let (folded_val, fold_layers) = fold_leaf_base_k6_traced(&op.leaf, idx, &alphas_0);
        let u_j = w_t20.pow(idx as u64);
        let eq_u_z1 = eval_eq(&pow_vec_base(u_j, M1_IN), z_1);
        sum_s0 = sum_s0.add(g0_pow.mul(folded_val));
        sum_w0 = sum_w0.add(g0_pow.mul(eq_u_z1));
        let used_gp = g0_pow;
        g0_pow = g0_pow.mul(gamma_0);

        tree0_queries.push(Tree0QueryTrace {
            query_pos: j,
            leaf_idx: idx,
            leaf: op.leaf,
            salt: op.salt,
            leaf_digest,
            leaf_perms,
            merkle_trits,
            merkle_perms,
            fold_layers,
            folded_val,
            u_j,
            eq_u_z1,
            gamma_pow: used_gp,
            acc_s0: sum_s0,
            acc_w0: sum_w0,
        });
    }

    // Combine R0 OOD + Tree 0 sum_s0, then replay R1 & Fin SC
    whir_claim = whir_claim.add(gamma_0.mul(proof.ood_y1)).add(sum_s0);
    let whir_claim_post_combine = whir_claim;

    let mut r1_steps = Vec::with_capacity(K1_IN);
    for s in 0..K1_IN {
        let claim_in = whir_claim;
        let [c0, c2] = proof.r1_sc[s];
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = alphas_1[s];
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
        r1_steps.push(SumcheckStepTrace {
            claim_in,
            full_coeffs: vec![c0, c1, c2],
            challenge: a,
            claim_out: whir_claim,
        });
    }

    let mut fin_steps = Vec::with_capacity(M_FINAL_IN);
    for s in 0..M_FINAL_IN {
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
    let whir_claim_final = whir_claim;

    // 7. Verify Tree 1 openings (16 raw queries: 9-perm leaf + 13-perm 3-ary Merkle + K1=5 fold == a_final(u_j))
    let mut tree1_queries = Vec::with_capacity(Q1_IN);
    let mut leaf1_buf = [F::ZERO; LEAF1_ELEMS * 3 + SALT_ELEMS];
    for j in 0..Q1_IN {
        let idx = q1_idx[j];
        let op = &proof.tree1_openings[j];
        for pos in 0..LEAF1_ELEMS {
            leaf1_buf[3 * pos] = op.leaf[pos].0[0];
            leaf1_buf[3 * pos + 1] = op.leaf[pos].0[1];
            leaf1_buf[3 * pos + 2] = op.leaf[pos].0[2];
        }
        leaf1_buf[LEAF1_ELEMS * 3] = op.salt[0];
        leaf1_buf[LEAF1_ELEMS * 3 + 1] = op.salt[1];
        let (leaf_digest, leaf_perms) = hash_leaf_traced(&leaf1_buf);
        let (ok, _, merkle_trits, merkle_perms) =
            Merkle3Tree::verify_path_traced(proof.rt1_in, idx, leaf_digest, &op.sibs);
        if !ok {
            return Err(format!("Tree 1 3-ary Merkle path failed at query {} (idx {})", j, idx));
        }
        let (folded_val, fold_layers) = fold_leaf_ef_k5_traced(&op.leaf, idx, &alphas_1);
        let u_j = w_t20.pow(idx as u64);
        let a_final_eval = eval_poly_at_base(&proof.a_final_in, u_j);
        if folded_val != a_final_eval {
            return Err(format!("Tree 1 fold != a_final(u_j) at query {} (idx {})", j, idx));
        }
        tree1_queries.push(Tree1QueryTrace {
            query_pos: j,
            leaf_idx: idx,
            leaf: op.leaf,
            salt: op.salt,
            leaf_digest,
            leaf_perms,
            merkle_trits,
            merkle_perms,
            fold_layers,
            folded_val,
            u_j,
            a_final_eval,
        });
    }

    // 8. Terminal WHIR equation
    let w0_val = eval_w0_rv32im(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    let w_ood_val = gamma_0.mul(eval_eq(&pow_vec_ef(ood_z1, M1_IN), z_1));
    let w_final_val = w0_val.add(w_ood_val).add(sum_w0);
    let f_fin_val = eval_mono_mle(&proof.a_final_in, &alphas_fin);

    if whir_claim_final != w_final_val.mul(f_fin_val) {
        return Err("WHIR terminal equation whir_claim != w_final * f_fin failed".into());
    }

    let inner_chal = InnerChalRv32 {
        rt0_in: proof.rt0_in,
        rt1_in: proof.rt1_in,
        a_final_in: proof.a_final_in,
        alphas_0,
        alphas_1,
        alphas_fin,
        ood_z1,
        ood_y1: proof.ood_y1,
        gamma_0,
        sum_s0,
        gkr_r: gkr4_out.gkr_r,
        gamma_lu,
        beta_lu,
        alpha_air,
        lambda_lu,
        kappa,
        rho_zc,
        beta_sh,
        rho_sh,
        gamma_col,
        eta,
        r_zc,
        r_sh,
        col_eval: proof.col_eval,
        next_eval: proof.next_eval,
        pub_elf,
        q0_idx,
        q1_idx,
    };
    let inner_chal_bytes = inner_chal.to_bytes();

    let total_dm_gl16_perms = elf_stream_perms.len()
        + transcript_perms.len()
        + tree0_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>()
        + tree1_queries.iter().map(|q| q.leaf_perms.len() + q.merkle_perms.len()).sum::<usize>();

    Ok(InnerVerificationTrace {
        pub_stmt,
        pub_stmt_bytes,
        inner_chal,
        inner_chal_bytes,
        tau,
        elf_stream_elems,
        elf_stream_perms,
        transcript_perms,
        gkr4: gkr4_out,
        pow_checks,
        zc_steps,
        sh_steps,
        r0_steps,
        r1_steps,
        fin_steps,
        pub_row_eval,
        eq_tau_val,
        eq_lu_val,
        air_eval,
        leaf_eval,
        t_shift_val,
        sigma_loc,
        sigma_next,
        whir_claim_init,
        whir_claim_post_r0,
        whir_claim_post_combine,
        whir_claim_final,
        w0_val,
        w_ood_val,
        sum_w0,
        w_final_val,
        f_fin_val,
        tree0_queries,
        tree1_queries,
        total_dm_gl16_perms,
    })
}

// ===================================================================== Guest Loader & JSON Fixture Exporter

pub fn default_guests_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../rv32im/guests/build")
}

pub fn load_guest_instance(
    which: &str,
) -> (crate::elf::ElfImage, crate::emu::ExecutionTrace, PublicStatement, Vec<[F; N_COLS]>) {
    use crate::elf::ElfImage;
    use crate::emu::emulate_elf;
    use crate::rv32im_air::build_rv32im_trace;

    let (elf_name, pub_in, priv_wit): (&str, Vec<u32>, Vec<u32>) = match which {
        "fib" | "fibonacci" => ("fibonacci.elf", vec![10], vec![]),
        "rollup" | "rollup_transfer" => (
            "rollup_transfer.elf",
            vec![100_000, 50_000, 25_000, 10_000, 50, 10_000],
            vec![3, 0, 1, 10_000, 1, 2, 20_000, 2, 3, 5_000],
        ),
        other => panic!("unknown guest '{}': expected 'fib' or 'rollup'", other),
    };

    let path = default_guests_dir().join(elf_name);
    let elf = ElfImage::from_file(&path).unwrap_or_else(|e| panic!("load {}: {}", path.display(), e));
    let exec = emulate_elf(&elf, &pub_in, &priv_wit, 100_000)
        .unwrap_or_else(|e| panic!("emulate {}: {}", elf_name, e));
    assert_eq!(exec.exit_code, 0, "{} exited with {}", elf_name, exec.exit_code);

    let ctx = [F(0x1111_2222_3333), F(0x4444_5555_6666), F(0x7777_8888_9999), F(0xaaaa_bbbb_cccc)];
    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        Rv32Profile::REC3_M16,
        &pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        ctx,
    )
    .unwrap();
    let trace = build_rv32im_trace(&elf, &exec, &stmt);
    (elf, exec, stmt, trace)
}

fn fmt_f_hex(v: F) -> String {
    format!("\"0x{:016x}\"", v.0)
}

fn fmt_ef_json(v: EF) -> String {
    format!("[{}, {}, {}]", fmt_f_hex(v.0[0]), fmt_f_hex(v.0[1]), fmt_f_hex(v.0[2]))
}

fn fmt_ef_slice_json(vs: &[EF]) -> String {
    let parts: Vec<String> = vs.iter().map(|&v| fmt_ef_json(v)).collect();
    format!("[{}]", parts.join(", "))
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

/// Format a deterministic JSON test fixture for Agent 3C CashVM bit-exact parity verification.
pub fn format_eval_fixture_json(program: &str, vt: &InnerVerificationTrace) -> String {
    let ch = &vt.inner_chal;
    let r_group = &ch.gkr_r[36..40];
    let r_row_lu = &ch.gkr_r[40..49];
    let pr = &vt.pub_row_eval;
    let pub_in_str: Vec<String> = vt.pub_stmt.active_pub_in().iter().map(|v| v.to_string()).collect();
    let pub_out_str: Vec<String> = vt
        .pub_stmt
        .active_pub_out()
        .iter()
        .map(|(i, v)| format!("[{}, {}]", i, v))
        .collect();
    let ph_str: Vec<String> = vt.pub_stmt.prog_hash_gl16.iter().map(|&v| fmt_f_hex(v)).collect();
    let ctx_str: Vec<String> = vt.pub_stmt.ctx.iter().map(|&v| fmt_f_hex(v)).collect();
    let q0_str: Vec<String> = ch.q0_idx.iter().map(|v| v.to_string()).collect();
    let q1_str: Vec<String> = ch.q1_idx.iter().map(|v| v.to_string()).collect();

    format!(
        concat!(
            "{{\n",
            "  \"program\": \"{}\",\n",
            "  \"prog_hash_gl16\": [{}],\n",
            "  \"pc_init\": {},\n",
            "  \"exit_code\": {},\n",
            "  \"pub_inputs\": [{}],\n",
            "  \"pub_outputs\": [{}],\n",
            "  \"ctx\": [{}],\n",
            "  \"r_zc\": {},\n",
            "  \"r_sh\": {},\n",
            "  \"r_group\": {},\n",
            "  \"r_row_lu\": {},\n",
            "  \"gkr_r\": {},\n",
            "  \"eq_gkr\": {},\n",
            "  \"eq_lu\": {},\n",
            "  \"eq_tau\": {},\n",
            "  \"col_eval\": {},\n",
            "  \"next_eval\": {},\n",
            "  \"pub_elf\": {},\n",
            "  \"pub_row_eval\": {{\n",
            "    \"rom_active\": {},\n",
            "    \"rom_fp\": {},\n",
            "    \"is_elf_init\": {},\n",
            "    \"elf_init_addr\": {},\n",
            "    \"ram_init_val\": {},\n",
            "    \"is_extra_ram\": {},\n",
            "    \"is_ram_step\": {},\n",
            "    \"pub_in_active\": {},\n",
            "    \"pub_in_fp\": {},\n",
            "    \"pub_out_active\": {},\n",
            "    \"pub_out_fp\": {}\n",
            "  }},\n",
            "  \"alpha_air\": {},\n",
            "  \"gamma_lu\": {},\n",
            "  \"beta_lu\": {},\n",
            "  \"lambda_lu\": {},\n",
            "  \"kappa\": {},\n",
            "  \"rho_zc\": {},\n",
            "  \"beta_sh\": {},\n",
            "  \"rho_sh\": {},\n",
            "  \"gamma_col\": {},\n",
            "  \"eta\": {},\n",
            "  \"air_v\": {},\n",
            "  \"leaf_v\": {},\n",
            "  \"t_shift\": {},\n",
            "  \"sigma_col\": {},\n",
            "  \"sigma_next\": {},\n",
            "  \"w0_val\": {},\n",
            "  \"sum_s0\": {},\n",
            "  \"sum_w0\": {},\n",
            "  \"w_ood_val\": {},\n",
            "  \"w_final_val\": {},\n",
            "  \"f_fin_val\": {},\n",
            "  \"q0_idx\": [{}],\n",
            "  \"q1_idx\": [{}],\n",
            "  \"pub_stmt_bytes_len\": {},\n",
            "  \"pub_stmt_hex\": \"{}\",\n",
            "  \"inner_chal_bytes_len\": {},\n",
            "  \"inner_chal_hex\": \"{}\"\n",
            "}}\n"
        ),
        program,
        ph_str.join(", "),
        vt.pub_stmt.pc_init,
        vt.pub_stmt.exit_code,
        pub_in_str.join(", "),
        pub_out_str.join(", "),
        ctx_str.join(", "),
        fmt_ef_slice_json(&ch.r_zc),
        fmt_ef_slice_json(&ch.r_sh),
        fmt_ef_slice_json(r_group),
        fmt_ef_slice_json(r_row_lu),
        fmt_ef_slice_json(&ch.gkr_r),
        fmt_ef_slice_json(&vt.gkr4.eq_gkr),
        fmt_ef_json(vt.eq_lu_val),
        fmt_ef_json(vt.eq_tau_val),
        fmt_ef_slice_json(&ch.col_eval),
        fmt_ef_slice_json(&ch.next_eval),
        fmt_ef_slice_json(&ch.pub_elf),
        fmt_ef_json(pr.rom_active),
        fmt_ef_json(pr.rom_fp),
        fmt_ef_json(pr.is_elf_init),
        fmt_ef_json(pr.elf_init_addr),
        fmt_ef_json(pr.ram_init_val),
        fmt_ef_json(pr.is_extra_ram),
        fmt_ef_json(pr.is_ram_step),
        fmt_ef_json(pr.pub_in_active),
        fmt_ef_json(pr.pub_in_fp),
        fmt_ef_json(pr.pub_out_active),
        fmt_ef_json(pr.pub_out_fp),
        fmt_ef_json(ch.alpha_air),
        fmt_ef_json(ch.gamma_lu),
        fmt_ef_json(ch.beta_lu),
        fmt_ef_json(ch.lambda_lu),
        fmt_ef_json(ch.kappa),
        fmt_ef_json(ch.rho_zc),
        fmt_ef_json(ch.beta_sh),
        fmt_ef_json(ch.rho_sh),
        fmt_ef_json(ch.gamma_col),
        fmt_ef_json(ch.eta),
        fmt_ef_json(vt.air_eval),
        fmt_ef_json(vt.leaf_eval),
        fmt_ef_json(vt.t_shift_val),
        fmt_ef_json(vt.sigma_loc),
        fmt_ef_json(vt.sigma_next),
        fmt_ef_json(vt.w0_val),
        fmt_ef_json(ch.sum_s0),
        fmt_ef_json(vt.sum_w0),
        fmt_ef_json(vt.w_ood_val),
        fmt_ef_json(vt.w_final_val),
        fmt_ef_json(vt.f_fin_val),
        q0_str.join(", "),
        q1_str.join(", "),
        vt.pub_stmt_bytes.len(),
        hex_encode(&vt.pub_stmt_bytes),
        vt.inner_chal_bytes.len(),
        hex_encode(&vt.inner_chal_bytes),
    )
}

// ===================================================================== Tests

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rv32im_air::{eval_pub_row_at_point, verify_trace_direct};
    use std::time::Instant;

    #[test]
    fn test_pub_elf_reconstruction_exact_parity() {
        for prog in ["fib", "rollup"] {
            let (_elf, _exec, stmt, _trace) = load_guest_instance(prog);
            let r_zc: [EF; LOG_ROWS] = std::array::from_fn(|i| {
                EF([F(100 + i as u64 * 17), F(200 + i as u64 * 31), F(300 + i as u64 * 43)])
            });
            let gamma = EF([F(1234567), F(7654321), F(9999991)]);
            let direct = eval_pub_row_at_point(&stmt, &r_zc, gamma);
            let rc = eval_row_coords(&r_zc);
            let pub_elf = eval_pub_elf_at_point(&stmt, &r_zc, gamma);
            let recon = pub_row_eval_from_elf_and_io(
                &rc,
                &pub_elf,
                &stmt.pub_inputs,
                &stmt.pub_outputs,
                &r_zc,
                gamma,
            );
            assert_eq!(direct.rom_active, recon.rom_active);
            assert_eq!(direct.rom_fp, recon.rom_fp);
            assert_eq!(direct.is_elf_init, recon.is_elf_init);
            assert_eq!(direct.elf_init_addr, recon.elf_init_addr);
            assert_eq!(direct.ram_init_val, recon.ram_init_val);
            assert_eq!(direct.is_extra_ram, recon.is_extra_ram);
            assert_eq!(direct.is_ram_step, recon.is_ram_step);
            assert_eq!(direct.pub_in_active, recon.pub_in_active);
            assert_eq!(direct.pub_in_fp, recon.pub_in_fp);
            assert_eq!(direct.pub_out_active, recon.pub_out_active);
            assert_eq!(direct.pub_out_fp, recon.pub_out_fp);
        }
    }

    #[test]
    fn test_inner_rv32im_fib_and_rollup_pow8_and_15_defects() {
        let cfg = InnerWhirConfig::DEV_POW8;

        for prog in ["fib", "rollup"] {
            let (_elf, exec, stmt, trace) = load_guest_instance(prog);
            verify_trace_direct(&trace, &stmt).expect("direct trace verify failed");

            let tp = Instant::now();
            let proof = prove_inner_rv32im(&trace, &stmt, 146965675547963, cfg, ProofDefect::None);
            let prove_ms = tp.elapsed().as_secs_f64() * 1000.0;

            // Round-trip proof serialization
            let raw_proof = proof.to_bytes(cfg);
            let proof_dec =
                InnerProofRv32::from_bytes(&raw_proof, cfg).expect("InnerProofRv32::from_bytes failed");
            assert_eq!(proof, proof_dec);

            let tv = Instant::now();
            let vt = verify_inner_rv32im(&proof_dec, &stmt, cfg)
                .expect("honest inner RV32IM proof failed verification!");
            let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;

            // Exact INNER_CHAL_RV32 (5,069 B) & PubStmtBytes (180 B) round-trip
            assert_eq!(vt.inner_chal_bytes.len(), INNER_CHAL_BYTES);
            assert_eq!(INNER_CHAL_BYTES, 5069);
            let chal_dec = InnerChalRv32::from_bytes(&vt.inner_chal_bytes)
                .expect("InnerChalRv32::from_bytes failed");
            assert_eq!(vt.inner_chal, chal_dec);

            assert_eq!(vt.pub_stmt_bytes.len(), PUB_STMT_BYTES);
            let stmt_dec = PubStmtBytes::from_bytes(&vt.pub_stmt_bytes)
                .expect("PubStmtBytes::from_bytes failed");
            assert_eq!(vt.pub_stmt, stmt_dec);

            // Check exact perm counts
            let t0_perms: usize = vt
                .tree0_queries
                .iter()
                .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
                .sum();
            let t1_perms: usize = vt
                .tree1_queries
                .iter()
                .map(|q| q.leaf_perms.len() + q.merkle_perms.len())
                .sum();
            assert_eq!(t0_perms, Q0_IN * (6 + MERKLE3_DEPTH));
            assert_eq!(t1_perms, Q1_IN * (9 + MERKLE3_DEPTH));
            assert_eq!(vt.elf_stream_perms.len(), 292);

            eprintln!(
                "[REC3-POW8 {}] cycles={} rom={} init={} | proof={} B | INNER_CHAL={} B | PUB={} B | prove={:.1} ms | verify={:.2} ms | DM-GL16 perms={} (elf={} tr={} t0={} t1={})",
                prog,
                exec.steps.len(),
                stmt.rom.len(),
                stmt.elf_init.len(),
                raw_proof.len(),
                vt.inner_chal_bytes.len(),
                vt.pub_stmt_bytes.len(),
                prove_ms,
                verify_ms,
                vt.total_dm_gl16_perms,
                vt.elf_stream_perms.len(),
                vt.transcript_perms.len(),
                t0_perms,
                t1_perms,
            );

            // B1/B2/B3 ZK check across two seeds (on fib to keep test fast)
            if prog == "fib" {
                let proof2 =
                    prove_inner_rv32im(&trace, &stmt, 999999999999999, cfg, ProofDefect::None);
                let vt2 = verify_inner_rv32im(&proof2, &stmt, cfg).expect("seed2 verify failed");
                assert_ne!(proof.rt0_in, proof2.rt0_in);
                assert_ne!(proof.rt1_in, proof2.rt1_in);
                assert_ne!(proof.col_eval, proof2.col_eval);
                assert_ne!(proof.next_eval, proof2.next_eval);
                assert_ne!(proof.a_final_in, proof2.a_final_in);
                assert_eq!(vt.total_dm_gl16_perms, vt2.total_dm_gl16_perms);
            }

            // 15 Defect rejections on rollup_transfer (and key defects on fib)
            // 1. Tampered PROG_HASH_GL16
            {
                let mut bad_stmt = stmt.clone();
                bad_stmt.prog_hash_gl16[0] = bad_stmt.prog_hash_gl16[0].add(F::ONE);
                assert!(verify_inner_rv32im(&proof, &bad_stmt, cfg).is_err(), "[{}] tampered PROG_HASH_GL16 accepted!", prog);
            }
            // 2. Tampered pc_init
            {
                let mut bad_stmt = stmt.clone();
                bad_stmt.pc_init = bad_stmt.pc_init.wrapping_add(4);
                assert!(verify_inner_rv32im(&proof, &bad_stmt, cfg).is_err(), "[{}] tampered pc_init accepted!", prog);
            }
            // 3. Tampered exit_code
            {
                let mut bad_stmt = stmt.clone();
                bad_stmt.exit_code = 1;
                assert!(verify_inner_rv32im(&proof, &bad_stmt, cfg).is_err(), "[{}] tampered exit_code accepted!", prog);
            }
            // 4. Tampered pub_out
            {
                let mut bad_stmt = stmt.clone();
                bad_stmt.pub_outputs[0].1 = bad_stmt.pub_outputs[0].1.wrapping_add(1);
                assert!(verify_inner_rv32im(&proof, &bad_stmt, cfg).is_err(), "[{}] tampered pub_out accepted!", prog);
            }
            // 5. Tampered ctx
            {
                let mut bad_stmt = stmt.clone();
                bad_stmt.ctx[0] = bad_stmt.ctx[0].add(F::ONE);
                assert!(verify_inner_rv32im(&proof, &bad_stmt, cfg).is_err(), "[{}] tampered ctx accepted!", prog);
            }
            // 6. Tampered GKR round
            {
                let mut p = proof.clone();
                p.gkr4.layers[2].sc_polys[0][0] = p.gkr4.layers[2].sc_polys[0][0].add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered GKR round accepted!", prog);
            }
            // 7. Tampered GKR Layer 0 zero denominator (and bad inv_den0)
            {
                let mut p = proof.clone();
                p.gkr4.ql0 = EF::ZERO;
                p.gkr4.pl0 = EF::ZERO;
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] GKR Layer 0 zero denom accepted!", prog);
            }
            {
                let mut p = proof.clone();
                p.gkr4.inv_den0 = p.gkr4.inv_den0.add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] GKR Layer 0 bad inv_den0 accepted!", prog);
            }
            // 8. Tampered ZC round
            {
                let mut p = proof.clone();
                p.zc_sc[0][0] = p.zc_sc[0][0].add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered ZC round accepted!", prog);
            }
            // 9. Tampered SH round
            {
                let mut p = proof.clone();
                p.sh_sc[0][0] = p.sh_sc[0][0].add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered SH round accepted!", prog);
            }
            // 10. Tampered WHIR fold PoW (R0 & R1)
            {
                let mut p = proof.clone();
                loop {
                    p.r0_pow[0] = p.r0_pow[0].wrapping_add(1);
                    if verify_inner_rv32im(&p, &stmt, cfg).is_err() {
                        break;
                    }
                }
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered R0 fold PoW accepted!", prog);
            }
            // 11. Tampered WHIR query PoW (Q0)
            {
                let mut p = proof.clone();
                loop {
                    p.q0_pow = p.q0_pow.wrapping_add(1);
                    if verify_inner_rv32im(&p, &stmt, cfg).is_err() {
                        break;
                    }
                }
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered Q0 query PoW accepted!", prog);
            }
            // 12. Tampered OOD
            {
                let mut p = proof.clone();
                p.ood_y1 = p.ood_y1.add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered OOD accepted!", prog);
            }
            // 13. Tampered 3-ary Merkle sibling (Tree 0)
            {
                let mut p = proof.clone();
                p.tree0_openings[0].sibs[6][1][0] = p.tree0_openings[0].sibs[6][1][0].add(F::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered Tree 0 3-ary sibling accepted!", prog);
            }
            // 14. Tampered 3-ary Merkle sibling (Tree 1)
            {
                let mut p = proof.clone();
                p.tree1_openings[0].sibs[9][0][3] = p.tree1_openings[0].sibs[9][0][3].add(F::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered Tree 1 3-ary sibling accepted!", prog);
            }
            // 15. Tampered a_final
            {
                let mut p = proof.clone();
                p.a_final_in[0] = p.a_final_in[0].add(EF::ONE);
                assert!(verify_inner_rv32im(&p, &stmt, cfg).is_err(), "[{}] tampered a_final accepted!", prog);
            }
        }
    }
}
