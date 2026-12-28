#![allow(dead_code)]
//! Sound `Goldilocks³` `RV32IM` Execution AIR + 1-Phase GKR-LogUp Bus Specification.
//!
//! Geometry:
//!   - `N_COLS = 64` (`LOG_COLS = 6`), `N_NEXT = 4` (`NEXT_COLS = [0, 1, 60, 61]`), `DEG_ZC = 8`.
//!   - Configurable `Rv32Profile`:
//!       * `Compact`: `LOG_ROWS = 9`  (`N_ROWS = 512`,   `N_EXEC = 448`,   `M_in = 16`, `LB_in = 9`, `TREE_H = [20, 20]`, 129.61-bit Johnson)
//!       * `Medium`:  `LOG_ROWS = 10` (`N_ROWS = 1,024`, `N_EXEC = 896`,   `M_in = 17`, `LB_in = 8`, `TREE_H = [20, 20]`, >=130-bit Johnson)
//!       * `Large`:   `LOG_ROWS = 13` (`N_ROWS = 8,192`, `N_EXEC = 7,168`, `M_in = 20`, `LB_in = 7`, `TREE_H = [22, 22]`, >=133-bit Johnson)
//!   - GKR-LogUp: 64 atomic fractions per row in 16 groups of 4 (`GKR_DEPTH = LOG_ROWS + 4`):
//!       * `TAG_ROM`:     Read-only program instruction fetch (bound to public ELF `PROG_HASH`)
//!       * `TAG_REG`:     Offline memory checking for `x0..x31` with 4× sub-cycle timestamps
//!       * `TAG_RAM`:     Offline memory checking for 32-bit word RAM (ELF `PT_LOAD` init + zero-init extra RAM)
//!       * `TAG_PUB_IN`:  `ECALL READ_PUB` boundary bus
//!       * `TAG_PUB_OUT`: `ECALL WRITE_OUT` boundary bus
//!       * `TAG_U8`:      8-bit byte range table (`0..255`)
//!       * `TAG_XOR4`:    4-bit nibble XOR table (`0..15 x 0..15`), proving `XOR`, `AND`, `OR` via exact algebraic identities
//!       * `TAG_SHAMT`:   Shift amount table `(b0, 2^{b0 & 31})` for exact Goldilocks `SLL`, `SRL`, `SRA`
//!       * `TAG_BLIND`:   Cancelling B2 ZK blinding pairs on rows `N_EXEC .. N_EXEC + N_BLIND/2 - 1`

use std::collections::BTreeMap;

use crate::dm_gl16::{
    apply_me, apply_me_ef, apply_mi, apply_mi_ef, compress3, compress3_traced,
    compute_prog_hash_gl16, hash_leaf, hash_leaf_8x, merkle3_depth_for_log2, permute, sbox7,
    sbox7_ef, Digest5, Merkle3Tree, PermRecord, DOMAIN_GUEST_P2, MAX_INIT, MAX_ROM, RC_FINAL,
    RC_INIT, RC_INT, T,
};
use crate::elf::ElfImage;
use crate::emu::{
    ctx_limbs_to_u32_words, decode_rv32im, ChunkExecTrace, DecodedInstr, ExecutionTrace, MemKind,
    Op, CHUNK_PC_INIT, CHUNK_RW_BASE, CHUNK_RW_WORDS, CTX_U32_WORDS, SYSCALL_POSEIDON2_COMPRESS,
    SYSCALL_READ_CTX_BASE, SYSCALL_READ_PUB, SYSCALL_READ_WIT, SYSCALL_WRITE_OUT,
};
use crate::fft::{bitrev, eval_coset_base, evals_to_monomials_base, precompute_twiddles};
use crate::field::{EF, F, INV_2};
use crate::gkr4_logup::build_eq_table;

pub const LOG_COLS: usize = 6;
pub const N_COLS: usize = 1 << LOG_COLS; // 64
pub const LOG_ELF_COLS: usize = 3;
pub const N_ELF_COLS: usize = 1 << LOG_ELF_COLS; // 8 preprocessed ELF columns for rt_elf mode
/// Witness column indices (`0..64`) aligned with the 8 preprocessed `f_elf` columns in 2-tree Round-0 WHIR:
/// `f_elf_pad` puts `c_elf[0]` at `z_1 = col[0]`, `c_elf[1..3]` at `z_5..z_7 = col[4..6]`, `z_0 = z_2 = z_3 = z_4 = 0`.
pub const ELF_COL_MAP: [usize; N_ELF_COLS] = [0, 1, 16, 17, 32, 33, 48, 49];
/// Domain separator for `PROG_HASH_GL16` in preprocessed `rt_elf` mode:
/// `PROG_HASH_GL16 = compress3([rt_elf, [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0], [0; 5]])`.
pub const DOMAIN_ELF_META: F = F(0x5245_4333_454c_464d); // "REC3ELFM"

// Preprocessed ELF table column indices (`f_elf`, 8,192 × 8)
pub const ELF_C_ROM_ACTIVE: usize = 0;
pub const ELF_C_ROM_PC: usize = 1;
pub const ELF_C_ROM_CTL_REG: usize = 2;
pub const ELF_C_ROM_IMM: usize = 3;
pub const ELF_C_IS_ELF_INIT: usize = 4;
pub const ELF_C_ELF_INIT_ADDR: usize = 5;
pub const ELF_C_ELF_INIT_VAL: usize = 6;
pub const ELF_C_EQ_LAST_ELF_INIT: usize = 7;
pub const N_NEXT: usize = 4;
pub const NEXT_COLS: [usize; N_NEXT] = [0, 1, 60, 61]; // pc, halted, ram_active, ram_addr
pub const N_NEXT_BOOT: usize = 18;
pub const NEXT_COLS_BOOT: [usize; N_NEXT_BOOT] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 60, 61,
];
pub const BOOT_START_ROW: usize = 6144;
pub const BOOT_N_PERMS: usize = 512;
pub const BOOT_N_ROWS: usize = BOOT_N_PERMS * 4; // 2,048 rows (6,144 .. 8,191)
pub const BOOT_MAX_ROM: usize = BOOT_N_PERMS * 2; // 1,024 ROM entries
pub const BOOT_MAX_INIT: usize = BOOT_N_PERMS * 2; // 1,024 ELF RAM init entries
pub const BOOT_BLIND_ROWS: usize = 0; // Non-ZK (`zk = false`): all 6,144 rows 0..6,143 are RV32IM exec cycles!
pub const BOOT_N_EXEC: usize = BOOT_START_ROW; // 6,144 RV32IM cycles
pub const P2_START_ROW: usize = 4096;
pub const P2_N_BLOCKS: usize = 256;
pub const P2_N_ROWS: usize = P2_N_BLOCKS * 8; // 2,048 rows (4,096 .. 6,143)
pub const P2_N_EXEC: usize = P2_START_ROW; // 4,096 RV32IM cycles
pub const CHUNK_P2_N_BLOCKS: usize = 128; // 128 × 8 = 1,024 rows (4,096 .. 5,119)
pub const STATE_IN_START_ROW: usize = 5120; // 128 × 4 = 512 rows (5,120 .. 5,631)
pub const STATE_OUT_START_ROW: usize = 5632; // 128 × 4 = 512 rows (5,632 .. 6,143)
pub const STATE_N_PERMS: usize = 128;
/// Rate columns on `state_s0` holding the 8 absorbed state words (zero changes to `FR_A` `s0_in`!).
pub const STATE_VAL_COLS: [usize; 8] = [32, 33, 34, 35, 37, 38, 39, 41];
/// Domain separator for `STATE_IN` / `STATE_OUT` continuation hash capacity lane 11.
pub const DOMAIN_CONT_STATE: F = F(0x434f_4e54_5354_4154); // "CONTSTAT"
/// `C_PAUSED` reuses `C_RAM_ADDR` (`61`, already `NEXT_COLS_BOOT[17]`), 100% free in chunk mode!
pub const C_PAUSED: usize = C_RAM_ADDR;
pub const DEG_ZC_BOOT: usize = 9;
pub const N_GROUPS: usize = 16; // 16 GKR leaf groups per row (4 atomic fracs/group = 64 fracs/row)
pub const LOG_GROUPS: usize = 4;
pub const DEG_ZC: usize = 8;

pub const INV_4: u64 = 0xBFFF_FFFF_4000_0001;  // 4^{-1} mod P
pub const INV_16: u64 = 0xEFFF_FFFF_1000_0001; // 16^{-1} mod P
pub const POW2_32: u64 = 1u64 << 32;
pub const POW2_31: u64 = 1u64 << 31;

// GKR-LogUp Bus Tags (disjoint non-zero constants)
pub const TAG_ROM: u64 = 1;
pub const TAG_REG: u64 = 2;
pub const TAG_RAM: u64 = 3;
pub const TAG_PUB_IN: u64 = 4;
pub const TAG_PUB_OUT: u64 = 5;
pub const TAG_U8: u64 = 6;
pub const TAG_XOR4: u64 = 7;
pub const TAG_SHAMT: u64 = 8;
pub const TAG_BLIND: u64 = 9;
pub const TAG_P2_CALL: u64 = 10;
pub const TAG_P2_IN: u64 = 11;

// Column indices (0..63)
pub const C_PC: usize = 0;
pub const C_HALTED: usize = 1;
pub const C_F_ARITH: usize = 2;
pub const C_F_CTRL: usize = 3;
pub const C_F_BIT: usize = 4;
pub const C_F_SHIFT: usize = 5;
pub const C_F_MUL: usize = 6;
pub const C_F_DIV: usize = 7;
pub const C_F_MEM: usize = 8;
pub const C_S0: usize = 9;
pub const C_S1: usize = 10;
pub const C_S2: usize = 11;
pub const C_USE_IMM: usize = 12;
pub const C_RD: usize = 13;
pub const C_RS1: usize = 14;
pub const C_RS2: usize = 15;
pub const C_IMM: usize = 16;
pub const C_RS1_VAL: usize = 17;
pub const C_RD_NZ: usize = 18;
pub const C_OLD_RD: usize = 19;
pub const C_NEW_RD: usize = 20;
pub const C_TS1: usize = 21;
pub const C_TS2: usize = 22;
pub const C_TSD: usize = 23;
pub const C_DT1_HI: usize = 24;
pub const C_DT2_HI: usize = 25;
pub const C_DTD_HI: usize = 26;
pub const C_A0: usize = 27;
pub const C_B0: usize = 31;
pub const C_R0: usize = 35;
pub const C_X0: usize = 39;
pub const C_U0: usize = 43;
pub const C_V0: usize = 47;
pub const C_W0: usize = 51;
pub const C_RAM_STEP_HI: usize = 55;
pub const C_M_U8: usize = 56;
pub const C_M_XOR4: usize = 57;
pub const C_M_SHAMT: usize = 58;
pub const C_M_ROM: usize = 59;
pub const C_RAM_ACTIVE: usize = 60; // on row < 32: m_pub_in
pub const C_RAM_ADDR: usize = 61;
pub const C_FIN_VAL: usize = 62;
pub const C_FIN_TS: usize = 63;

// ===================================================================== Parametric Inner Profiles (`L0a M16` & `L0b M20`)

pub const MAX_WHIR_ROUNDS: usize = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WhirRoundGeom {
    pub round: usize,
    pub m: usize,
    pub ell: usize,
    pub log_n: usize,
    pub k: usize,
    pub leaf_elems: usize,
    pub tree_h: usize,
    pub merkle3_depth: usize,
    pub m_next: usize,
    pub is_final: bool,
    pub q: usize,
    pub prod_fold_pow: u32,
    pub prod_query_pow: u32,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct InnerProfile {
    pub name: &'static str,
    pub log_rows: usize,
    pub lb0: usize,
    pub n_rounds: usize,
    pub k: [usize; MAX_WHIR_ROUNDS],
    pub ds: [usize; MAX_WHIR_ROUNDS - 1],
    pub q: [usize; MAX_WHIR_ROUNDS],
    pub prod_fold_pow: [u32; MAX_WHIR_ROUNDS],
    pub prod_query_pow: [u32; MAX_WHIR_ROUNDS],
    pub use_rt_elf: bool,
    pub use_boot_hash: bool,
    pub use_p2: bool,
    pub use_chunk: bool,
    pub zk: bool,
    pub cap_d3: usize,
    pub n_ood: usize,
}

pub type Rv32Profile = InnerProfile;

impl InnerProfile {
    /// **`L0a` (`RV32IM M16`, `512 × 64`, `<= 448` cycles):**
    /// `LB = 12, K = [6, 4], ds = [2], Q = [18, 14], fp = [28, 28], qp = [28, 28], mf = 6`
    /// → **`130.96 b`** conservative `[BCIKS20]` Johnson (`whir_bits.py`, `multifold_conservative = True`)
    /// → **`128.21 b` E2E** combined with outer `L1_PLONK` (`128.44 b`)!
    /// `TREE_H = [22, 20]` → 3-ary `DM-GL16` depths `[14, 13]`, `GKR4` layers `6` (`8,192 = 2 × 4^6` leaves).
    pub const L0A_M16: Self = Self {
        name: "L0a-M16",
        log_rows: 9,
        lb0: 12,
        n_rounds: 2,
        k: [6, 4, 0],
        ds: [2, 0],
        q: [18, 14, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 0,
        n_ood: 1,
    };

    /// **`L0b` (`RV32IM M20`, `8,192 × 64`, `<= 7,168` cycles, legacy `ELF_STREAM`):**
    /// `LB = 8, K = [5, 4, 4], ds = [1, 1], Q = [28, 19, 15], fp = [27, 26, 28], qp = [24, 23, 23], mf = 7`
    /// → **`132.15 b`** conservative `[BCIKS20]` Johnson (`whir_bits.py`, `multifold_conservative = True`).
    /// `TREE_H = [23, 23, 22]` → 3-ary `DM-GL16` depths `[15, 15, 14]`, `GKR4` layers `8` (`131,072 = 2 × 4^8` leaves).
    pub const L0B_M20: Self = Self {
        name: "L0b-M20",
        log_rows: 13,
        lb0: 8,
        n_rounds: 3,
        k: [5, 4, 4],
        ds: [1, 1],
        q: [28, 19, 15],
        prod_fold_pow: [27, 26, 28],
        prod_query_pow: [24, 23, 23],
        use_rt_elf: false,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 0,
        n_ood: 1,
    };

    /// **`L0b` Stage 3B Production (`RV32IM M20`, `lb = 6`, `cap_d3 = 3`, Aligned 2-Tree `rt_elf`, `SYSCALL_READ_CTX`):**
    /// `m_w = 20, m_elf = 16, LB = 6, K_w = [5, 4, 4], K_elf = 1, ds = [1, 1], Q = [41, 26, 19],`
    /// `fp = [25, 25, 25], qp = [25, 24, 24], mf = 7, cap_d3 = 3` (`27` cap digests/tree)
    /// → **`136.53 b`** conservative `[BCIKS20]` Johnson (`whir_bits.py`, `multifold_conservative = True`, `mus = [3, 3, 3]`)!
    /// `TREE_H = [21, 21, 20]` → 3-ary `DM-GL16` depths `[14, 14, 13]` (`[11, 11, 10]` Merkle steps below `cap_d3 = 3`).
    pub const L0B_M20_LB6: Self = Self {
        name: "L0b-M20-lb6",
        log_rows: 13,
        lb0: 6,
        n_rounds: 3,
        k: [5, 4, 4],
        ds: [1, 1],
        q: [41, 26, 19],
        prod_fold_pow: [25, 25, 25],
        prod_query_pow: [25, 24, 24],
        use_rt_elf: true,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 3,
        n_ood: 1,
    };

    /// **`L0b` Stage 3B Tier-0 (`RV32IM M20`, `lb = 7`, `cap_d3 = 0`, Aligned 2-Tree `rt_elf`, `SYSCALL_READ_CTX`):**
    pub const L0B_M20_LB7: Self = Self {
        name: "L0b-M20-lb7",
        log_rows: 13,
        lb0: 7,
        n_rounds: 3,
        k: [5, 4, 4],
        ds: [1, 1],
        q: [34, 22, 17],
        prod_fold_pow: [26, 26, 26],
        prod_query_pow: [26, 25, 25],
        use_rt_elf: true,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 0,
        n_ood: 1,
    };

    /// **`L0b` Stage 3B Tier-0 (`RV32IM M20`, `lb = 9`, `3`-round, Aligned 2-Tree `rt_elf`, `SYSCALL_READ_CTX`):**
    pub const L0B_M20_LB9: Self = Self {
        name: "L0b-M20-lb9",
        log_rows: 13,
        lb0: 9,
        n_rounds: 3,
        k: [5, 4, 4],
        ds: [2, 2],
        q: [25, 19, 16],
        prod_fold_pow: [28, 28, 28],
        prod_query_pow: [27, 26, 25],
        use_rt_elf: true,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 0,
        n_ood: 1,
    };

    /// **`L0b` Stage 3B Direct 1-Hop (`RV32IM M20`, `lb = 9`, `2`-round, `ood = [2]`, Aligned 2-Tree `rt_elf`):**
    pub const L0B_M20_LB9_2R: Self = Self {
        name: "L0b-M20-lb9-2r",
        log_rows: 13,
        lb0: 9,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [2, 0],
        q: [24, 17, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: true,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 2,
        n_ood: 2,
    };

    /// **`L0b` Stage 3B Direct 1-Hop (`RV32IM M20`, `lb = 10`, `2`-round, `ood = [2]`, Aligned 2-Tree `rt_elf`):**
    pub const L0B_M20_LB10_2R: Self = Self {
        name: "L0b-M20-lb10-2r",
        log_rows: 13,
        lb0: 10,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [3, 0],
        q: [22, 17, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: true,
        use_boot_hash: false,
        use_p2: false,
        use_chunk: false,
        zk: true,
        cap_d3: 2,
        n_ood: 2,
    };

    /// **`L0b` Stage 3B PRODUCTION Direct 1-Hop (`1-Tree` In-Trace `DM-GL16` Boot-Hash, `m0 = 19`, Non-ZK Verifiable Compute `zk = false`, `MAX_ROM = 1,024`, `MAX_INIT = 1,024`, `N_EXEC = 6,144`):**
    /// `m0 = 19, LB = 10, K = [6, 5], ds = [2], ood = [1], Q = [22, 16], fp = [28, 28], qp = [28, 28], mf = 8 (a_final[256]), cap_d3 = 2, zk = false`
    /// → **`130.98 b`** conservative `[BCIKS20]` Johnson (`whir_bits.py`, `multifold_conservative = True`, `zk = False`)
    /// → **`128.212 b >= 128.00 b` E2E** directly into 100%-unchanged On-Chain `L1_PLONK_32K` (`128.441 b`, `95,986 B`)!
    pub const L0B_1TREE_LB9_2R: Self = Self {
        name: "L0b-1tree-m19-lb10-2r",
        log_rows: 13,
        lb0: 10,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [2, 0],
        q: [22, 16, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: true,
        use_p2: false,
        use_chunk: false,
        zk: false,
        cap_d3: 2,
        n_ood: 1,
    };

    /// **`L0b` Stage 3B Direct 1-Hop FALLBACK (`1-Tree` In-Trace `DM-GL16` Boot-Hash, `m0 = 19`, Non-ZK `zk = false`):**
    /// `m0 = 19, LB = 10, K = [6, 5], ds = [3], ood = [2], Q = [22, 17], fp = [28, 28], qp = [28, 28], mf = 8, cap_d3 = 2, zk = false`.
    pub const L0B_1TREE_LB10_2R: Self = Self {
        name: "L0b-1tree-lb10-2r",
        log_rows: 13,
        lb0: 10,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [3, 0],
        q: [22, 17, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: true,
        use_p2: false,
        use_chunk: false,
        zk: false,
        cap_d3: 2,
        n_ood: 2,
    };

    /// **`L0b` Stage 3B-P2 Companion Profile (`1-Tree` Boot-Hash + Native `SYSCALL_POSEIDON2_COMPRESS` Precompile, `m0 = 19`, Non-ZK Verifiable Compute):**
    /// Rows `0..4,095`: `EXEC` (`4,096` RV32IM cycles), rows `4,096..6,143`: `P2` (`256 × 8` `DM-GL16` precompile blocks),
    /// rows `6,144..8,191`: `BOOT` (`512 × 4` boot-hash perms).
    /// Exact same `130.98 b -> 128.212 b >= 128.00 b` E2E soundness directly into 100%-unchanged On-Chain `L1_PLONK_32K` (`95,985 B`)!
    pub const L0B_1TREE_P2: Self = Self {
        name: "L0b-1tree-p2-m19-lb10-2r",
        log_rows: 13,
        lb0: 10,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [2, 0],
        q: [22, 16, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: true,
        use_p2: true,
        use_chunk: false,
        zk: false,
        cap_d3: 2,
        n_ood: 1,
    };

    /// **Stage 5 Full B1–B3 Zero-Knowledge Private Rust + Native Poseidon2 Precompile (`L0B_M19_ZK_P2`, `m0 = 19`, `LOG_ROWS = 12`):**
    /// - `4,096 × 64` trace (`X_0 = 0`) + `2^{18}` B1 companion blinding & `4+4+4` factored Libra half (`X_0 = 1`) -> `m0 = 19`.
    /// - Binary-aligned `4,096`-row partition: `0..2,047` `EXEC` (`2,048` cyc), `2,048..2,559` `P2` (`64 × 8` hashes),
    ///   `2,560..3,071` `B2 BLIND` (`256` 4-quadrant GKR blinding + `256` independent scale blinding),
    ///   `3,072..4,095` `BOOT` (`256 × 4` perms = `512` ROM + `512` init).
    /// - `7`-layer 4-ary-root GKR-LogUp (`LOG_LEAVES = 16`, `root_is_4 = true`, `56` deg-5 SC rounds, Libra-masked).
    /// - `130.98 b` WHIR (`zk_ok = true`) -> **`128.212 b >= 128.00 b` E2E** directly into 100%-unchanged `95,985 B` `L1_PLONK_32K`!
    pub const L0B_M19_ZK_P2: Self = Self {
        name: "L0b-m19-zk-p2",
        log_rows: 12,
        lb0: 10,
        n_rounds: 2,
        k: [6, 5, 0],
        ds: [2, 0],
        q: [22, 16, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: true,
        use_p2: true,
        use_chunk: false,
        zk: true,
        cap_d3: 2,
        n_ood: 1,
    };

    /// **Multi-Chunk IVC Tier-0 Leaf Profile (`L0B_CHUNK_P2`, `8,192 × 64`, `m0 = 19`, Non-ZK):**
    /// - Row partition: `0..4,095` `EXEC` (`<= 4,095` active cyc + frozen row `4,095`),
    ///   `4,096..5,119` `P2` (`128 × 8`), `5,120..5,631` `STATE_IN` (`128 × 4`),
    ///   `5,632..6,143` `STATE_OUT` (`128 × 4`), `6,144..8,191` `BOOT` (`512 × 4` ROM + RO `.rodata`).
    /// - WHIR (`whir_bits.py` verified): `m0 = 19, lb0 = 7, K = [5, 5], ds = [2], Q = [36, 24], mf = 9, cap_d3 = 2, pow = 28`
    ///   → **`142.6600 b`** conservative `[BCIKS20]` Johnson (`1,044` verifier perms)!
    pub const L0B_CHUNK_P2: Self = Self {
        name: "L0b-chunk-p2-m19-lb7-2r",
        log_rows: 13,
        lb0: 7,
        n_rounds: 2,
        k: [5, 5, 0],
        ds: [2, 0],
        q: [36, 24, 0],
        prod_fold_pow: [28, 28, 0],
        prod_query_pow: [28, 28, 0],
        use_rt_elf: false,
        use_boot_hash: true,
        use_p2: true,
        use_chunk: true,
        zk: false,
        cap_d3: 2,
        n_ood: 1,
    };

    #[inline] pub const fn is_zk(&self) -> bool { self.zk }
    #[inline] pub const fn use_factored_libra(&self) -> bool { self.use_boot_hash && self.zk }
    #[inline] pub const fn n_rows(&self) -> usize { 1 << self.log_rows }
    #[inline] pub const fn boot_n_perms(&self) -> usize {
        if !self.use_boot_hash {
            0
        } else if self.log_rows == 12 {
            256
        } else {
            BOOT_N_PERMS
        }
    }
    #[inline] pub const fn n_boot(&self) -> usize { self.boot_n_perms() * 4 }
    #[inline] pub const fn boot_start_row(&self) -> usize { self.n_rows() - self.n_boot() }
    #[inline] pub const fn p2_n_blocks(&self) -> usize {
        if !self.use_p2 {
            0
        } else if self.use_chunk {
            CHUNK_P2_N_BLOCKS
        } else if self.log_rows == 12 {
            64
        } else {
            P2_N_BLOCKS
        }
    }
    #[inline] pub const fn n_p2(&self) -> usize { self.p2_n_blocks() * 8 }
    #[inline] pub const fn n_state(&self) -> usize { if self.use_chunk { STATE_N_PERMS * 8 } else { 0 } }
    #[inline] pub const fn n_blind(&self) -> usize { if self.is_zk() { self.n_rows() / 8 } else { 0 } }
    #[inline] pub const fn n_exec(&self) -> usize { self.n_rows() - self.n_boot() - self.n_p2() - self.n_state() - self.n_blind() }
    #[inline] pub const fn p2_start_row(&self) -> usize { self.n_exec() }
    #[inline] pub const fn blind_start_row(&self) -> usize { self.n_exec() + self.n_p2() }
    #[inline] pub const fn deg_zc(&self) -> usize { if self.use_boot_hash { DEG_ZC_BOOT } else { DEG_ZC } }
    #[inline] pub const fn n_next(&self) -> usize { if self.use_boot_hash { N_NEXT_BOOT } else { N_NEXT } }
    #[inline] pub const fn col_lsb_layout(&self) -> bool { self.use_rt_elf || self.use_boot_hash }
    #[inline] pub const fn m0_in(&self) -> usize {
        if self.is_zk() {
            1 + self.log_rows + LOG_COLS
        } else {
            self.log_rows + LOG_COLS
        }
    }
    #[inline] pub const fn m_elf(&self) -> usize { self.log_rows + LOG_ELF_COLS }
    #[inline] pub const fn k_elf(&self) -> usize { self.m_elf() - (self.m0_in() - self.k[0]) }
    #[inline] pub const fn log_n0(&self) -> usize { self.m0_in() + self.lb0 }
    #[inline] pub const fn log_n_elf(&self) -> usize { self.m_elf() + self.lb0 }
    #[inline] pub const fn enable_ctx_read(&self) -> bool { self.use_rt_elf || self.use_boot_hash }
    #[inline] pub const fn forbid_trap(&self) -> bool { self.use_rt_elf || self.use_boot_hash }
    #[inline] pub const fn max_rom(&self) -> usize {
        if self.use_boot_hash { self.boot_n_perms() * 2 } else if self.use_rt_elf { self.n_exec() } else { MAX_ROM }
    }
    #[inline] pub const fn max_init(&self) -> usize {
        if self.use_boot_hash { self.boot_n_perms() * 2 } else if self.use_rt_elf { self.n_exec() - 32 } else { MAX_INIT }
    }
    #[inline] pub const fn gkr_log_leaves(&self) -> usize { self.log_rows + LOG_GROUPS }
    #[inline] pub const fn gkr4_root_is_4(&self) -> bool { (self.gkr_log_leaves() & 1) == 0 }
    #[inline] pub const fn gkr4_layers(&self) -> usize {
        if self.gkr4_root_is_4() {
            (self.gkr_log_leaves() - 2) / 2
        } else {
            (self.gkr_log_leaves() - 1) / 2
        }
    }
    #[inline] pub const fn n_libra_zc(&self) -> usize { 1 + self.log_rows * self.deg_zc() }
    #[inline] pub const fn n_libra_sh(&self) -> usize { 1 + self.log_rows * 2 }
    #[inline] pub const fn n_libra_gkr(&self) -> usize {
        crate::gkr4_logup::gkr4_libra_total_efs_with_root(self.gkr4_layers(), self.gkr4_root_is_4())
    }
    #[inline] pub const fn n_libra_total(&self) -> usize {
        if self.is_zk() {
            self.n_libra_zc() + self.n_libra_sh() + self.n_libra_gkr()
        } else {
            0
        }
    }

    pub fn round_geoms(&self) -> Vec<WhirRoundGeom> {
        let mut out = Vec::with_capacity(self.n_rounds);
        let mut m = self.m0_in();
        let mut ell = self.lb0;
        for i in 0..self.n_rounds {
            let k = self.k[i];
            let log_n = m + ell;
            let tree_h = log_n - k;
            let d3 = crate::dm_gl16::merkle3_depth_for_log2(tree_h);
            let m_next = m - k;
            let is_final = i + 1 == self.n_rounds;
            let ell_next = if is_final { 0 } else { (log_n - self.ds[i]) - m_next };
            out.push(WhirRoundGeom {
                round: i,
                m,
                ell,
                log_n,
                k,
                leaf_elems: 1 << k,
                tree_h,
                merkle3_depth: d3,
                m_next,
                is_final,
                q: self.q[i],
                prod_fold_pow: self.prod_fold_pow[i],
                prod_query_pow: self.prod_query_pow[i],
            });
            m = m_next;
            ell = ell_next;
        }
        out
    }

    #[inline]
    pub fn m_final(&self) -> usize {
        let mut m = self.m0_in();
        for i in 0..self.n_rounds {
            m -= self.k[i];
        }
        m
    }

    #[inline]
    pub fn final_len(&self) -> usize {
        1 << self.m_final()
    }

    /// Pick the smallest profile (`L0A_M16` or `L0B_M20`) that fits `cycles`, `rom_len`, and `total_ram_slots`.
    pub fn select_for(cycles: usize, rom_len: usize, total_ram_slots: usize) -> Self {
        for p in [Self::L0A_M16, Self::L0B_M20] {
            if cycles < p.n_exec() && rom_len <= p.n_exec() && 32 + total_ram_slots <= p.n_exec() {
                return p;
            }
        }
        panic!(
            "Execution too large for L0b-M20 profile: cycles={}, rom={}, ram_slots={}",
            cycles, rom_len, total_ram_slots
        );
    }
}

// ===================================================================== ROM Encoding

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct RomEntry {
    pub pc: u32,
    pub class_idx: u8, // 0=arith, 1=ctrl, 2=bit, 3=shift, 4=mul, 5=div, 6=mem, 7=sys
    pub sub: u8,       // 0..7
    pub use_imm: u8,   // 0 or 1
    pub rd_nz: u8,     // 1 iff non-ECALL instruction writes to rd != 0
    pub rd: u8,        // 0..31 (10 on ECALL; 0 on branches/stores/FENCE)
    pub rs1: u8,       // 0..31 (17 on ECALL)
    pub rs2: u8,       // 0..31 (11 on ECALL; 0 when use_imm == 1)
    pub imm: u32,
}

impl RomEntry {
    /// Pack boolean class flags + sub bits + use_imm + rd_nz into a unique 13-bit control integer.
    #[inline]
    pub fn ctl_pack(&self) -> u64 {
        let cls_bit = 1u64 << (self.class_idx as u64);
        let s0 = (self.sub & 1) as u64;
        let s1 = ((self.sub >> 1) & 1) as u64;
        let s2 = ((self.sub >> 2) & 1) as u64;
        cls_bit
            + s0 * 256
            + s1 * 512
            + s2 * 1024
            + (self.use_imm as u64) * 2048
            + (self.rd_nz as u64) * 4096
    }

    /// Pack `ctl_pack()` (`13` bits) + `rd` (`5` bits) + `rs1` (`5` bits) + `rs2` (`5` bits)
    /// into a single injective `28`-bit integer (`< 2^28 << P`) for preprocessed `f_elf` (`8` cols).
    #[inline]
    pub fn ctl_reg_pack(&self) -> u64 {
        self.ctl_pack()
            + ((self.rd as u64) << 13)
            + ((self.rs1 as u64) << 18)
            + ((self.rs2 as u64) << 23)
    }

    pub fn from_decoded(pc: u32, dec: DecodedInstr) -> Self {
        let (class_idx, sub, writes_rd, force_use_imm_zero) = match dec.op {
            // Class 0: Arith
            Op::Add   => (0, 0, true,  false),
            Op::Sub   => (0, 1, true,  false),
            Op::Slt   => (0, 2, true,  false),
            Op::Sltu  => (0, 3, true,  false),
            Op::Lui   => (0, 4, true,  false),
            Op::Auipc => (0, 5, true,  false),
            // Class 1: Ctrl
            Op::Jal   => (1, 0, true,  false),
            Op::Jalr  => (1, 1, true,  false),
            Op::Beq   => (1, 2, false, false),
            Op::Bne   => (1, 3, false, false),
            Op::Blt   => (1, 4, false, false),
            Op::Bge   => (1, 5, false, false),
            Op::Bltu  => (1, 6, false, false),
            Op::Bgeu  => (1, 7, false, false),
            // Class 2: Bit
            Op::Xor   => (2, 0, true,  false),
            Op::And   => (2, 1, true,  false),
            Op::Or    => (2, 2, true,  false),
            // Class 3: Shift
            Op::Sll   => (3, 0, true,  false),
            Op::Srl   => (3, 1, true,  false),
            Op::Sra   => (3, 2, true,  false),
            // Class 4: Mul
            Op::Mul    => (4, 0, true, false),
            Op::Mulh   => (4, 1, true, false),
            Op::Mulhsu => (4, 2, true, false),
            Op::Mulhu  => (4, 3, true, false),
            // Class 5: Div
            Op::Div  => (5, 0, true, false),
            Op::Divu => (5, 1, true, false),
            Op::Rem  => (5, 2, true, false),
            Op::Remu => (5, 3, true, false),
            // Class 6: Mem (stores set use_imm=0 so b_word == rs2_val!)
            Op::Lb  => (6, 0, true,  false),
            Op::Lh  => (6, 1, true,  false),
            Op::Lw  => (6, 2, true,  false),
            Op::Lbu => (6, 3, true,  false),
            Op::Lhu => (6, 4, true,  false),
            Op::Sb  => (6, 5, false, true),
            Op::Sh  => (6, 6, false, true),
            Op::Sw  => (6, 7, false, true),
            // Class 7: Sys (sub=0: ECALL, sub=1: FENCE, sub=2: unreachable TRAP forbidden in AIR)
            Op::Ecall => (7, 0, false, true),
            Op::Fence => (7, 1, false, true),
            Op::Trap  => (7, 2, false, true),
        };

        if dec.op == Op::Ecall {
            return Self {
                pc,
                class_idx: 7,
                sub: 0,
                use_imm: 0,
                rd_nz: 0,
                rd: 10,  // a0
                rs1: 17, // a7
                rs2: 11, // a1
                imm: 0,
            };
        }

        let use_imm = if force_use_imm_zero { 0 } else if dec.use_imm { 1 } else { 0 };
        let rd = if writes_rd { dec.rd } else { 0 };
        let rd_nz = if rd != 0 { 1 } else { 0 };
        let rs2 = if use_imm == 1 { 0 } else { dec.rs2 };
        Self {
            pc,
            class_idx,
            sub,
            use_imm,
            rd_nz,
            rd,
            rs1: dec.rs1,
            rs2,
            imm: dec.imm,
        }
    }
}

// ===================================================================== Preprocessed ELF Table & `rt_elf` Commitment

/// Build the `N_ROWS × 8` preprocessed base-field ELF table `f_elf`:
/// `[rom_active, rom_pc, ctl_rd_rs1_rs2_packed, rom_imm, is_elf_init, elf_init_addr, elf_init_val, eq_last_elf_init]`.
pub fn build_elf_table(
    profile: InnerProfile,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> Vec<[F; N_ELF_COLS]> {
    let n_rows = profile.n_rows();
    assert!(rom.len() <= profile.n_exec(), "ROM {} > n_exec {}", rom.len(), profile.n_exec());
    assert!(!elf_init.is_empty(), "ELF must have at least 1 init word");
    assert!(
        32 + elf_init.len() <= profile.n_exec(),
        "elf_init {} + 32 > n_exec {}",
        elf_init.len(),
        profile.n_exec()
    );
    let mut rows = vec![[F::ZERO; N_ELF_COLS]; n_rows];
    for (i, e) in rom.iter().enumerate() {
        rows[i][ELF_C_ROM_ACTIVE] = F::ONE;
        rows[i][ELF_C_ROM_PC] = F(e.pc as u64);
        rows[i][ELF_C_ROM_CTL_REG] = F(e.ctl_reg_pack());
        rows[i][ELF_C_ROM_IMM] = F(e.imm as u64);
    }
    for (k, &(addr, val)) in elf_init.iter().enumerate() {
        let r = 32 + k;
        rows[r][ELF_C_IS_ELF_INIT] = F::ONE;
        rows[r][ELF_C_ELF_INIT_ADDR] = F(addr as u64);
        rows[r][ELF_C_ELF_INIT_VAL] = F(val as u64);
    }
    rows[32 + elf_init.len() - 1][ELF_C_EQ_LAST_ELF_INIT] = F::ONE;
    rows
}

/// Column-LSB encoding of `f_elf` (`N_ROWS × 8`) into `2^{m_elf}` base `F`: `out[(r << 3) | c] = rows[r][c]`.
pub fn elf_table_to_evals(rows: &[[F; N_ELF_COLS]]) -> Vec<F> {
    let mut out = vec![F::ZERO; rows.len() * N_ELF_COLS];
    for (r, row) in rows.iter().enumerate() {
        let base = r << LOG_ELF_COLS;
        out[base..base + N_ELF_COLS].copy_from_slice(row);
    }
    out
}

/// Critic 1 Fix B2: bind `rt_elf`, `pc_init`, `elf_max_addr`, and `n_elf_init` into `PROG_HASH_GL16`:
/// `PROG_HASH_GL16 = compress3([rt_elf, [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0], [0; 5]])`.
#[inline]
pub fn compute_prog_hash_gl16_rt_elf(
    rt_elf: Digest5,
    pc_init: u32,
    elf_max_addr: u32,
    n_elf_init: u32,
) -> Digest5 {
    let meta: Digest5 = [
        DOMAIN_ELF_META,
        F(pc_init as u64),
        F(elf_max_addr as u64),
        F(n_elf_init as u64),
        F::ZERO,
    ];
    compress3([rt_elf, meta, [F::ZERO; 5]])
}

/// 1-Tree In-Trace `DM-GL16` Boot-Hash (`L0B_1TREE_*`: `boot_n_perms = 512`; `L0B_M19_ZK_P2`: `boot_n_perms = 256`):
/// Absorbs `[DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]` in capacity lanes `st[11..16]`,
/// then absorbs `boot_n_perms` fixed `RATE = 11` blocks (each holding 2 ROM entries + 2 ELF init words + 4 boolean flags)
/// via `DM-GL16::permute` (proven directly inside the boot-hash rows of the `RV32IM` execution trace!).
pub fn compute_prog_hash_gl16_boot_n(
    pc_init: u32,
    elf_max_addr: u32,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
    boot_n_perms: usize,
) -> Digest5 {
    let max_rom = boot_n_perms * 2;
    let max_init = boot_n_perms * 2;
    assert!(rom.len() <= max_rom, "ROM {} > max_rom {}", rom.len(), max_rom);
    assert!(
        elf_init.len() <= max_init,
        "elf_init {} > max_init {}",
        elf_init.len(),
        max_init
    );
    // Critic 1 Fix #1: Load ELF metadata into CAPACITY lanes st[11..16] (disjoint from RATE = 11 payload st[0..11]!)
    let mut st = [F::ZERO; T];
    st[11] = DOMAIN_ELF_META;
    st[12] = F(pc_init as u64);
    st[13] = F(elf_max_addr as u64);
    st[14] = F(elf_init.len() as u64);
    st[15] = F::ZERO;

    for blk in 0..boot_n_perms {
        let i0 = 2 * blk;
        let i1 = i0 + 1;
        let (r0_act, r0_pc, r0_ctl, r0_imm) = if i0 < rom.len() {
            let e = rom[i0];
            (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64)
        } else {
            (0, 0, 0, 0)
        };
        let (r1_act, r1_pc, r1_ctl, r1_imm) = if i1 < rom.len() {
            let e = rom[i1];
            (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64)
        } else {
            (0, 0, 0, 0)
        };
        let (e0_act, e0_addr, e0_val) = if i0 < elf_init.len() {
            (1u64, elf_init[i0].0 as u64, elf_init[i0].1 as u64)
        } else {
            (0, 0, 0)
        };
        let (e1_act, e1_addr, e1_val) = if i1 < elf_init.len() {
            (1u64, elf_init[i1].0 as u64, elf_init[i1].1 as u64)
        } else {
            (0, 0, 0)
        };
        let flags = r0_act + 2 * r1_act + 4 * e0_act + 8 * e1_act;
        let abs = [
            F(flags),
            F(r0_pc),
            F(r0_ctl),
            F(r0_imm),
            F(r1_pc),
            F(r1_ctl),
            F(r1_imm),
            F(e0_addr),
            F(e0_val),
            F(e1_addr),
            F(e1_val),
        ];
        for j in 0..11 {
            st[j] = st[j].add(abs[j]);
        }
        permute(&mut st);
    }
    [st[0], st[1], st[2], st[3], st[4]]
}

pub fn compute_prog_hash_gl16_boot(
    pc_init: u32,
    elf_max_addr: u32,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> Digest5 {
    compute_prog_hash_gl16_boot_n(pc_init, elf_max_addr, rom, elf_init, BOOT_N_PERMS)
}

/// Multi-chunk IVC (`L0B_CHUNK_P2`) ELF Boot-Hash:
/// Fixed capacity `[DOMAIN_ELF_META, CHUNK_PC_INIT, 0, 0, 1]` (zero per-ELF metadata to pass in IVC!),
/// absorbing all 512 blocks of ROM (`<= 1,024`) + RO `.rodata` (`< 0x0002_0000`, `<= 1,024`).
pub fn compute_prog_hash_gl16_chunk(rom: &[RomEntry], ro_init: &[(u32, u32)]) -> Digest5 {
    let max_rom = BOOT_N_PERMS * 2;
    let max_init = BOOT_N_PERMS * 2;
    assert!(rom.len() <= max_rom, "ROM {} > max_rom {}", rom.len(), max_rom);
    assert!(ro_init.len() <= max_init, "ro_init {} > max_init {}", ro_init.len(), max_init);
    for &(addr, _) in ro_init {
        assert!(addr < CHUNK_RW_BASE, "RO init addr 0x{:08x} >= CHUNK_RW_BASE", addr);
    }
    let mut st = [F::ZERO; T];
    st[11] = DOMAIN_ELF_META;
    st[12] = F(CHUNK_PC_INIT as u64);
    st[13] = F::ZERO;
    st[14] = F::ZERO;
    st[15] = F::ONE;

    for blk in 0..BOOT_N_PERMS {
        let i0 = 2 * blk;
        let i1 = i0 + 1;
        let (r0_act, r0_pc, r0_ctl, r0_imm) = if i0 < rom.len() {
            let e = rom[i0];
            (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64)
        } else {
            (0, 0, 0, 0)
        };
        let (r1_act, r1_pc, r1_ctl, r1_imm) = if i1 < rom.len() {
            let e = rom[i1];
            (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64)
        } else {
            (0, 0, 0, 0)
        };
        let (e0_act, e0_addr, e0_val) = if i0 < ro_init.len() {
            (1u64, ro_init[i0].0 as u64, ro_init[i0].1 as u64)
        } else {
            (0, 0, 0)
        };
        let (e1_act, e1_addr, e1_val) = if i1 < ro_init.len() {
            (1u64, ro_init[i1].0 as u64, ro_init[i1].1 as u64)
        } else {
            (0, 0, 0)
        };
        let flags = r0_act + 2 * r1_act + 4 * e0_act + 8 * e1_act;
        let abs = [
            F(flags),
            F(r0_pc),
            F(r0_ctl),
            F(r0_imm),
            F(r1_pc),
            F(r1_ctl),
            F(r1_imm),
            F(e0_addr),
            F(e0_val),
            F(e1_addr),
            F(e1_val),
        ];
        for j in 0..11 {
            st[j] = st[j].add(abs[j]);
        }
        permute(&mut st);
    }
    [st[0], st[1], st[2], st[3], st[4]]
}

/// Exact `128`-perm `DM-GL16` continuation state hash for `L0B_CHUNK_P2` (`STATE_IN` / `STATE_OUT`):
/// Capacity init `[DOMAIN_CONT_STATE, pc, halted, exit_code, 0]`, absorbing `regs[0..32]` (`4` perms)
/// followed by `rw_mem[0..992]` (`124` perms) at `8` words/perm into rate lanes `0..8` (`st[8..11] += 0`).
pub fn compute_cont_state_hash(
    pc: u32,
    halted: u32,
    exit_code: u32,
    regs: &[u32; 32],
    rw_mem: &[u32],
) -> Digest5 {
    assert_eq!(regs[0], 0, "regs[0] must be 0");
    assert_eq!(rw_mem.len(), CHUNK_RW_WORDS, "rw_mem len must be {}", CHUNK_RW_WORDS);
    let mut st = [F::ZERO; T];
    st[11] = DOMAIN_CONT_STATE;
    st[12] = F(pc as u64);
    st[13] = F(halted as u64);
    st[14] = F(exit_code as u64);
    st[15] = F::ZERO;
    for blk in 0..STATE_N_PERMS {
        if blk < 4 {
            for j in 0..8 {
                st[j] = st[j].add(F(regs[8 * blk + j] as u64));
            }
        } else {
            let base = 8 * (blk - 4);
            for j in 0..8 {
                st[j] = st[j].add(F(rw_mem[base + j] as u64));
            }
        }
        permute(&mut st);
    }
    [st[0], st[1], st[2], st[3], st[4]]
}

/// Canonical initial continuation state hash at `pc = CHUNK_PC_INIT (0x0001_0000)`, `halted = 0`,
/// `exit_code = 0`, `regs = [0; 32]`, `rw_mem = [0; 992]`.
pub fn init_chunk_state_hash() -> Digest5 {
    compute_cont_state_hash(CHUNK_PC_INIT, 0, 0, &[0u32; 32], &[0u32; CHUNK_RW_WORDS])
}

/// Public continuation boundary attached to every `L0B_CHUNK_P2` chunk statement.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ChunkBoundary {
    pub pc_in: u32,
    pub pc_out: u32,
    pub halted_in: u32,
    pub halted_out: u32,
    pub exit_code_in: u32,
    pub exit_code_out: u32,
    pub state_in_hash: Digest5,
    pub state_out_hash: Digest5,
}

impl ChunkBoundary {
    pub const TRANSCRIPT_ELEMS: usize = 16;

    pub fn to_transcript_elems(&self) -> [F; Self::TRANSCRIPT_ELEMS] {
        [
            F(self.pc_in as u64),
            F(self.pc_out as u64),
            F(self.halted_in as u64),
            F(self.halted_out as u64),
            F(self.exit_code_in as u64),
            F(self.exit_code_out as u64),
            self.state_in_hash[0],
            self.state_in_hash[1],
            self.state_in_hash[2],
            self.state_in_hash[3],
            self.state_in_hash[4],
            self.state_out_hash[0],
            self.state_out_hash[1],
            self.state_out_hash[2],
            self.state_out_hash[3],
            self.state_out_hash[4],
        ]
    }
}

/// Traced version of `compute_prog_hash_gl16_rt_elf` recording its single `DM-GL16` `PermRecord`.
pub fn compute_prog_hash_gl16_rt_elf_traced(
    rt_elf: Digest5,
    pc_init: u32,
    elf_max_addr: u32,
    n_elf_init: u32,
) -> (Digest5, PermRecord) {
    let meta: Digest5 = [
        DOMAIN_ELF_META,
        F(pc_init as u64),
        F(elf_max_addr as u64),
        F(n_elf_init as u64),
        F::ZERO,
    ];
    compress3_traced([rt_elf, meta, [F::ZERO; 5]])
}

/// Commit preprocessed `f_elf` (`m_elf = 16`, `lb0 = 6`, `K_elf = 1`, `tree_h = 21`, `d3 = 14`)
/// via a 3-ary `DM-GL16` Merkle tree (unsalted public leaves of `2` base `F` = `1` perm/leaf).
pub fn build_elf_tree_3ary(
    profile: InnerProfile,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> (Vec<[F; N_ELF_COLS]>, Vec<F>, Vec<F>, Merkle3Tree) {
    let m_elf = profile.m_elf();
    let lb0 = profile.lb0;
    let k_elf = profile.k_elf();
    let log_n = m_elf + lb0;
    let tree_h = log_n - k_elf;
    let d3 = merkle3_depth_for_log2(tree_h);
    let n_cosets = 1usize << lb0;
    let coset_len = 1usize << m_elf;
    let leaf_elems = 1usize << k_elf;
    let q_per_coset = 1usize << (m_elf - k_elf);

    let elf_rows = build_elf_table(profile, rom, elf_init);
    let f_elf_evals = elf_table_to_evals(&elf_rows);
    let mut f_elf_mono = f_elf_evals.clone();
    evals_to_monomials_base(&mut f_elf_mono, m_elf);

    let tw = precompute_twiddles(m_elf);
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
            let fm_ref = f_elf_mono.as_slice();
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let mut batch8: Vec<Vec<F>> = (0..8).map(|_| vec![F::ZERO; leaf_elems]).collect();
                let mut local = vec![[F::ZERO; 5]; (end - start) * q_per_coset];
                let mut shift = w_n.pow(start as u64);
                let bitrevs: Vec<usize> = (0..leaf_elems).map(|pos| bitrev(pos, k_elf)).collect();
                let q_shift = m_elf - k_elf;

                for (ci, _k) in (start..end).enumerate() {
                    eval_coset_base(fm_ref, m_elf, shift, tw_ref, &mut buf);
                    let row_off = ci * q_per_coset;
                    let mut q = 0usize;
                    while q + 8 <= q_per_coset {
                        for lane in 0..8 {
                            let ql = q + lane;
                            let dst = &mut batch8[lane];
                            for pos in 0..leaf_elems {
                                dst[pos] = buf[ql + (bitrevs[pos] << q_shift)];
                            }
                        }
                        let refs: [&[F]; 8] = std::array::from_fn(|i| batch8[i].as_slice());
                        let digs = hash_leaf_8x(&refs);
                        local[row_off + q..row_off + q + 8].copy_from_slice(&digs);
                        q += 8;
                    }
                    while q < q_per_coset {
                        let dst = &mut batch8[0];
                        for pos in 0..leaf_elems {
                            dst[pos] = buf[q + (bitrevs[pos] << q_shift)];
                        }
                        local[row_off + q] = hash_leaf(dst);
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
        for (ci, k) in (start..end).enumerate() {
            let row_off = ci * q_per_coset;
            for q in 0..q_per_coset {
                leaf_digests[(q << lb0) | k] = local[row_off + q];
            }
        }
    }

    let tree = Merkle3Tree::from_leaves_with_depth(leaf_digests, d3);
    (elf_rows, f_elf_evals, f_elf_mono, tree)
}

/// Open a single public `f_elf` leaf (`2^{k_elf}` base `F` elements) at `leaf_idx`.
pub fn open_elf_tree_leaf(
    f_elf_mono: &[F],
    m_elf: usize,
    lb0: usize,
    k_elf: usize,
    leaf_idx: usize,
    tw: &[F],
) -> Vec<F> {
    let c = leaf_idx & ((1 << lb0) - 1);
    let q = leaf_idx >> lb0;
    let w_n = F::two_adic_generator(m_elf + lb0);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![F::ZERO; 1 << m_elf];
    eval_coset_base(f_elf_mono, m_elf, shift, tw, &mut buf);
    let leaf_elems = 1usize << k_elf;
    let mut vals = vec![F::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_elf);
        vals[pos] = buf[q + (j << (m_elf - k_elf))];
    }
    vals
}

// ===================================================================== Public Statement

#[derive(Clone, Debug)]
pub struct PublicStatement {
    pub profile: Rv32Profile,
    pub prog_hash: [u8; 32],
    pub prog_hash_gl16: Digest5,
    pub rt_elf: Option<Digest5>,
    pub elf_max_addr: u32,
    pub pc_init: u32,
    pub rom: Vec<RomEntry>,
    pub elf_init: Vec<(u32, u32)>, // sorted (word_addr, init_word)
    pub pub_inputs: Vec<u32>,
    pub pub_outputs: Vec<(u32, u32)>, // sorted (out_idx, out_val)
    pub exit_code: u32,
    pub ctx: [F; 4],
    pub chunk: Option<ChunkBoundary>,
}

impl PublicStatement {
    pub fn from_elf_and_io(
        elf: &ElfImage,
        profile: Rv32Profile,
        pub_inputs: &[u32],
        pub_outputs: &BTreeMap<u32, u32>,
        exit_code: u32,
        ctx: [F; 4],
    ) -> Result<Self, String> {
        let mut rom = Vec::with_capacity(elf.code_words.len());
        for (&pc, &instr) in &elf.code_words {
            let dec = decode_rv32im(instr)?;
            if dec.op == Op::Trap && !profile.forbid_trap() {
                return Err(format!(
                    "EBREAK/UNIMP at 0x{:08x}: profile {} has no constraint for trap instructions",
                    pc, profile.name
                ));
            }
            rom.push(RomEntry::from_decoded(pc, dec));
        }
        assert!(rom.len() <= profile.n_exec(), "ROM {} > n_exec {}", rom.len(), profile.n_exec());
        assert!(rom.len() <= profile.max_rom(), "ROM {} > max_rom {}", rom.len(), profile.max_rom());
        assert!(pub_inputs.len() <= 8, "At most 8 public input words supported in REC3");
        assert!(pub_outputs.len() <= 8, "At most 8 public output words supported in REC3");

        let elf_init: Vec<(u32, u32)> = elf.init_words.iter().map(|(&a, &v)| (a, v)).collect();
        assert!(!elf_init.is_empty(), "ELF must have at least 1 init word");
        assert!(
            elf_init.len() <= profile.max_init(),
            "elf_init {} > max_init {}",
            elf_init.len(),
            profile.max_init()
        );
        assert!(
            32 + elf_init.len() <= profile.n_exec(),
            "ELF init words {} exceed trace capacity",
            elf_init.len()
        );
        let elf_max_addr = elf_init.last().unwrap().0;

        let (prog_hash_gl16, rt_elf) = if profile.use_boot_hash {
            (
                compute_prog_hash_gl16_boot_n(
                    elf.pc_init,
                    elf_max_addr,
                    &rom,
                    &elf_init,
                    profile.boot_n_perms(),
                ),
                None,
            )
        } else if profile.use_rt_elf {
            let (_rows, _evals, _mono, tree) = build_elf_tree_3ary(profile, &rom, &elf_init);
            let rt = tree.root();
            let ph = compute_prog_hash_gl16_rt_elf(rt, elf.pc_init, elf_max_addr, elf_init.len() as u32);
            (ph, Some(rt))
        } else {
            (compute_prog_hash_gl16(elf.pc_init, &rom, &elf_init), None)
        };
        let pub_outputs_vec: Vec<(u32, u32)> = pub_outputs.iter().map(|(&k, &v)| (k, v)).collect();

        Ok(Self {
            profile,
            prog_hash: elf.prog_hash,
            prog_hash_gl16,
            rt_elf,
            elf_max_addr,
            pc_init: elf.pc_init,
            rom,
            elf_init,
            pub_inputs: pub_inputs.to_vec(),
            pub_outputs: pub_outputs_vec,
            exit_code,
            ctx,
            chunk: None,
        })
    }

    /// Build a `PublicStatement` for one `L0B_CHUNK_P2` continuation chunk (`use_chunk == true`).
    pub fn from_elf_chunk(
        elf: &ElfImage,
        chunk_exec: &ChunkExecTrace,
        pub_inputs: &[u32],
        ctx: [F; 4],
    ) -> Result<Self, String> {
        let profile = InnerProfile::L0B_CHUNK_P2;
        if elf.pc_init != CHUNK_PC_INIT {
            return Err(format!(
                "Chunk ELF pc_init 0x{:08x} != CHUNK_PC_INIT 0x{:08x}",
                elf.pc_init, CHUNK_PC_INIT
            ));
        }
        let mut rom = Vec::with_capacity(elf.code_words.len());
        for (&pc, &instr) in &elf.code_words {
            let dec = decode_rv32im(instr)?;
            rom.push(RomEntry::from_decoded(pc, dec));
        }
        assert!(rom.len() <= profile.max_rom(), "ROM {} > max_rom {}", rom.len(), profile.max_rom());
        assert!(pub_inputs.len() <= 8, "At most 8 public input words supported");
        assert!(chunk_exec.pub_outputs.len() <= 8, "At most 8 public output words supported");

        let rw_end = CHUNK_RW_BASE + (4 * CHUNK_RW_WORDS as u32);
        let mut ro_init: Vec<(u32, u32)> = Vec::new();
        for (&a, &v) in &elf.init_words {
            if a < CHUNK_RW_BASE {
                ro_init.push((a, v));
            } else if a < rw_end {
                if v != 0 {
                    return Err(format!("Non-zero RW init word at 0x{:08x} = 0x{:08x}", a, v));
                }
            } else {
                return Err(format!("Init word 0x{:08x} >= rw_end 0x{:08x}", a, rw_end));
            }
        }
        assert!(
            ro_init.len() <= profile.max_init(),
            "ro_init {} > max_init {}",
            ro_init.len(),
            profile.max_init()
        );

        let prog_hash_gl16 = compute_prog_hash_gl16_chunk(&rom, &ro_init);
        let state_in_hash = compute_cont_state_hash(
            chunk_exec.pc_in,
            chunk_exec.halted_in as u32,
            chunk_exec.exit_code_in,
            &chunk_exec.regs_in,
            &chunk_exec.rw_mem_in,
        );
        let state_out_hash = compute_cont_state_hash(
            chunk_exec.pc_out,
            chunk_exec.halted_out as u32,
            chunk_exec.exit_code_out,
            &chunk_exec.regs_out,
            &chunk_exec.rw_mem_out,
        );
        let cb = ChunkBoundary {
            pc_in: chunk_exec.pc_in,
            pc_out: chunk_exec.pc_out,
            halted_in: chunk_exec.halted_in as u32,
            halted_out: chunk_exec.halted_out as u32,
            exit_code_in: chunk_exec.exit_code_in,
            exit_code_out: chunk_exec.exit_code_out,
            state_in_hash,
            state_out_hash,
        };
        let pub_outputs_vec: Vec<(u32, u32)> =
            chunk_exec.pub_outputs.iter().map(|(&k, &v)| (k, v)).collect();

        Ok(Self {
            profile,
            prog_hash: elf.prog_hash,
            prog_hash_gl16,
            rt_elf: None,
            elf_max_addr: 0,
            pc_init: CHUNK_PC_INIT,
            rom,
            elf_init: ro_init,
            pub_inputs: pub_inputs.to_vec(),
            pub_outputs: pub_outputs_vec,
            exit_code: chunk_exec.exit_code_out,
            ctx,
            chunk: Some(cb),
        })
    }

    /// Canonical Goldilocks elements absorbed into Fiat-Shamir transcript binding the full statement.
    pub fn transcript_elems(&self) -> Vec<F> {
        let mut out = Vec::with_capacity(32 + self.pub_inputs.len() + self.pub_outputs.len() * 2);
        for k in 0..8 {
            let w = u32::from_le_bytes(self.prog_hash[4 * k..4 * k + 4].try_into().unwrap());
            out.push(F(w as u64));
        }
        out.push(F(self.pc_init as u64));
        out.push(F(self.exit_code as u64));
        out.push(F(self.pub_inputs.len() as u64));
        for &v in &self.pub_inputs {
            out.push(F(v as u64));
        }
        out.push(F(self.pub_outputs.len() as u64));
        for &(idx, val) in &self.pub_outputs {
            out.push(F(idx as u64));
            out.push(F(val as u64));
        }
        out.extend_from_slice(&self.ctx);
        out
    }
}

// ===================================================================== Row Coordinates & Public MLEs

#[inline(always)]
pub fn shift_row(r: usize, n_rows: usize) -> usize {
    (r + 1) & (n_rows - 1)
}

/// Evaluate exact cyclic +1 shift multilinear kernel `T(x, y)` in `O(log_rows)`.
pub fn eval_shift_t(x: &[EF], y: &[EF]) -> EF {
    let l = x.len();
    debug_assert_eq!(y.len(), l);
    // suffix_eq[k] = prod_{b=k}^{l-1} eq(x[b], y[b])
    let mut suffix_eq = vec![EF::ONE; l + 1];
    for b in (0..l).rev() {
        let eq_b = x[b].mul(y[b]).add(EF::ONE.sub(x[b]).mul(EF::ONE.sub(y[b])));
        suffix_eq[b] = suffix_eq[b + 1].mul(eq_b);
    }
    let mut acc = EF::ZERO;
    let mut pref = EF::ONE; // prod_{b=0}^{k-1} x[b] * (1 - y[b])
    for k in 0..l {
        // bit k flips 0 -> 1: (1 - x[k]) * y[k]
        let flip = EF::ONE.sub(x[k]).mul(y[k]);
        acc = acc.add(pref.mul(flip).mul(suffix_eq[k + 1]));
        pref = pref.mul(x[k]).mul(EF::ONE.sub(y[k]));
    }
    // Wraparound case k = l: all x[b] = 1, all y[b] = 0
    acc.add(pref)
}

pub fn build_shift_t_table(r_zc: &[EF]) -> Vec<EF> {
    let l = r_zc.len();
    let n = 1usize << l;
    let eq_r = build_eq_table(r_zc);
    let mut out = vec![EF::ZERO; n];
    for r in 0..n {
        out[shift_row(r, n)] = eq_r[r];
    }
    out
}

#[derive(Clone, Debug)]
pub struct RowCoords {
    pub log_rows: usize,
    pub x0: EF,
    pub x1: EF,
    pub x2: EF,
    pub x9: EF,
    pub x12: EF,
    pub row_val: EF,
    pub eq_zero: EF,
    pub eq_last_exec: EF,
    pub is_exec: EF,
    pub is_exec_trans: EF,
    pub is_lo32: EF,
    pub is_ge32_exec: EF,
    pub is_lo256: EF,
    pub is_blind: EF,
    pub is_blind_gkr: EF,
    pub is_boot: EF,
    pub is_p2: EF,
    pub is_p2_perm: EF,
    pub is_p2_io: EF,
    pub p2_s0: EF,
    pub p2_s3: EF,
    pub p2_io_0: EF,
    pub p2_s7: EF,
    pub is_p2_io_trans: EF,
    pub is_state: EF,
    pub is_state_in: EF,
    pub is_state_out: EF,
    pub state_s0: EF,
    pub state_in_s0: EF,
    pub state_out_s0: EF,
    pub eq_first_state_in: EF,
    pub eq_last_state_in: EF,
    pub eq_first_state_out: EF,
    pub eq_last_state_out: EF,
    pub is_reg_blk: EF,
    pub blk_lo: EF,
    pub blk_hi: EF,
    pub dm_act: EF,
    pub dm_s0: EF,
    pub dm_s1: EF,
    pub dm_s2: EF,
    pub dm_s3: EF,
    pub block_base: EF,
    pub io_pair_base: EF,
    pub eq_row32: EF,
    pub eq_first_boot: EF,
    pub eq_last_boot: EF,
    pub b_s0: EF,
    pub b_s1: EF,
    pub b_s2: EF,
    pub b_s3: EF,
    pub a4_val: EF,
    pub b4_val: EF,
    pub xor4_val: EF,
    pub pow2_sh_val: EF,
}

pub fn eval_row_coords(x: &[EF]) -> RowCoords {
    eval_row_coords_full(x, false, false)
}

pub fn eval_row_coords_for_profile(x: &[EF], use_boot_hash: bool) -> RowCoords {
    eval_row_coords_full(x, use_boot_hash, false)
}

pub fn eval_row_coords_full(x: &[EF], use_boot_hash: bool, use_p2: bool) -> RowCoords {
    eval_row_coords_ext(x, use_boot_hash, use_p2, false)
}

pub fn eval_row_coords_ext(x: &[EF], use_boot_hash: bool, use_p2: bool, use_chunk: bool) -> RowCoords {
    let l = x.len();
    assert!(l >= 9);
    if use_p2 {
        assert!(
            use_boot_hash && (l == 13 || l == 12),
            "use_p2 requires use_boot_hash && log_rows in {{12, 13}}"
        );
    }
    if use_chunk {
        assert!(
            use_boot_hash && use_p2 && l == 13,
            "use_chunk requires use_boot_hash && use_p2 && log_rows == 13"
        );
    }
    let one = EF::ONE;

    let mut row_val = EF::ZERO;
    for b in 0..l {
        row_val = row_val.add(x[b].scale(F(1u64 << b)));
    }

    // eq_zero: all bits 0
    let mut eq_zero = one;
    for b in 0..l {
        eq_zero = eq_zero.mul(one.sub(x[b]));
    }

    let nx0 = one.sub(x[0]);
    let nx1 = one.sub(x[1]);
    let nx2 = one.sub(x[2]);
    let x9 = if l > 9 { x[9] } else { EF::ZERO };
    // Top row bit (`x[12]` for 8,192-row profiles; `x[11]` for 4,096-row `L0B_M19_ZK_P2`)
    let x12 = if use_boot_hash { x[l - 1] } else if l >= 13 { x[12] } else { EF::ZERO };

    let mut is_p2 = EF::ZERO;
    let mut is_p2_perm = EF::ZERO;
    let mut is_p2_io = EF::ZERO;
    let mut p2_s0 = EF::ZERO;
    let mut p2_s3 = EF::ZERO;
    let mut p2_io_0 = EF::ZERO;
    let mut p2_s7 = EF::ZERO;
    let mut is_p2_io_trans = EF::ZERO;
    let mut is_state = EF::ZERO;
    let mut is_state_in = EF::ZERO;
    let mut is_state_out = EF::ZERO;
    let mut state_s0 = EF::ZERO;
    let mut state_in_s0 = EF::ZERO;
    let mut state_out_s0 = EF::ZERO;
    let mut eq_first_state_in = EF::ZERO;
    let mut eq_last_state_in = EF::ZERO;
    let mut eq_first_state_out = EF::ZERO;
    let mut eq_last_state_out = EF::ZERO;
    let mut is_reg_blk = EF::ZERO;
    let mut blk_lo = EF::ZERO;
    let mut blk_hi = EF::ZERO;
    let mut dm_act = EF::ZERO;
    let mut dm_s0 = EF::ZERO;
    let mut dm_s1 = EF::ZERO;
    let mut dm_s2 = EF::ZERO;
    let mut dm_s3 = EF::ZERO;
    let mut block_base = EF::ZERO;
    let mut io_pair_base = EF::ZERO;

    let (is_boot, is_blind, is_blind_gkr, is_exec, eq_last_exec, eq_row32, eq_first_boot, eq_last_boot, b_s0, b_s1, b_s2, b_s3) =
        if use_boot_hash && l == 12 {
            // Stage 5 Full-ZK + P2 binary-aligned 4,096-row partition (`L0B_M19_ZK_P2`):
            //   0..2,047     (b11=0):             EXEC (2,048 cycles)
            //   2,048..2,559 (b11=1,b10=0,b9=0):  P2 (64 × 8 rows)
            //   2,560..3,071 (b11=1,b10=0,b9=1):  B2 BLIND (256 GKR-blind + 256 scale-blind)
            //   3,072..4,095 (b11=1,b10=1):       BOOT (256 × 4 perms = 512 ROM + 512 init)
            assert!(use_p2, "log_rows == 12 boot_hash requires use_p2 == true (L0B_M19_ZK_P2)");
            let om10 = one.sub(x[10]);
            let om9 = one.sub(x[9]);
            let om8 = one.sub(x[8]);
            let is_exec = one.sub(x[11]);
            let is_boot = x[11].mul(x[10]);
            let b11_om10 = x[11].mul(om10);
            is_p2 = b11_om10.mul(om9);
            let is_blind = b11_om10.mul(x[9]);
            let is_blind_gkr = is_blind.mul(om8);

            // eq_row32 = eq(x, 32): bit 5 = 1, all other bits = 0
            let mut eq32 = x[5];
            for b in 0..12 {
                if b != 5 {
                    eq32 = eq32.mul(one.sub(x[b]));
                }
            }
            // eq_last_exec = eq(x, 2047) = (1 - x[11]) * prod_{b=0..11} x[b]
            let mut eq_le = is_exec;
            for b in 0..11 {
                eq_le = eq_le.mul(x[b]);
            }
            // eq_first_boot = eq(x, 3072) = x[11] * x[10] * prod_{b=0..10} (1 - x[b])
            let mut eq_fb = is_boot;
            for b in 0..10 {
                eq_fb = eq_fb.mul(one.sub(x[b]));
            }
            // eq_last_boot = eq(x, 4095) = x[11] * x[10] * prod_{b=0..10} x[b]
            let mut eq_lb = is_boot;
            for b in 0..10 {
                eq_lb = eq_lb.mul(x[b]);
            }

            let b_s0 = is_boot.mul(nx1).mul(nx0);
            let b_s1 = is_boot.mul(nx1).mul(x[0]);
            let b_s2 = is_boot.mul(x[1]).mul(nx0);
            let b_s3 = is_boot.mul(x[1]).mul(x[0]);

            is_p2_perm = is_p2.mul(nx2);
            is_p2_io = is_p2.mul(x[2]);
            p2_s0 = is_p2_perm.mul(nx1).mul(nx0);
            p2_s3 = is_p2_perm.mul(x[1]).mul(x[0]);
            p2_io_0 = is_p2_io.mul(nx1).mul(nx0);
            p2_s7 = is_p2_io.mul(x[1]).mul(x[0]);
            is_p2_io_trans = is_p2_io.sub(p2_s7);

            // CRITIC FIX 1: dm_act = x[11] * (x[10] + (1 - x[10]) * (1 - x[9]) * (1 - x[2]))
            // Identically 0 on B2 BLIND, individual deg <= 1 in EVERY x[b]!
            dm_act = x[11].mul(x[10].add(om10.mul(om9).mul(nx2)));
            dm_s0 = dm_act.mul(nx1).mul(nx0);
            dm_s1 = dm_act.mul(nx1).mul(x[0]);
            dm_s2 = dm_act.mul(x[1]).mul(nx0);
            dm_s3 = dm_act.mul(x[1]).mul(x[0]);
            let low_g = x[0].add(x[1].scale(F(2)));
            let x2_4 = x[2].scale(F(4));
            block_base = row_val.sub(low_g).sub(x2_4);
            io_pair_base = row_val.add(low_g).sub(x2_4);

            (is_boot, is_blind, is_blind_gkr, is_exec, eq_le, eq32, eq_fb, eq_lb, b_s0, b_s1, b_s2, b_s3)
        } else if use_boot_hash {
            assert_eq!(l, 13, "use_boot_hash requires log_rows == 13 (8,192 rows) or 12 (L0B_M19_ZK_P2)");
            let is_boot = x[12].mul(x[11]);
            let is_blind = EF::ZERO;
            let is_blind_gkr = EF::ZERO;

            // eq_row32 = eq(x, 32): bit 5 = 1, all other bits = 0
            let mut eq32 = x[5];
            for b in 0..13 {
                if b != 5 {
                    eq32 = eq32.mul(one.sub(x[b]));
                }
            }

            // eq_first_boot = eq(x, 6144): bits 11,12 = 1, bits 0..11 = 0
            let mut eq_fb = is_boot;
            for b in 0..11 {
                eq_fb = eq_fb.mul(one.sub(x[b]));
            }

            // eq_last_boot = eq(x, 8191): all bits = 1
            let mut eq_lb = is_boot;
            for b in 0..11 {
                eq_lb = eq_lb.mul(x[b]);
            }

            let b_s0 = is_boot.mul(nx1).mul(nx0);
            let b_s1 = is_boot.mul(nx1).mul(x[0]);
            let b_s2 = is_boot.mul(x[1]).mul(nx0);
            let b_s3 = is_boot.mul(x[1]).mul(x[0]);

            let (is_exec, eq_le) = if use_chunk {
                // Multi-chunk IVC (`L0B_CHUNK_P2`, 8,192 rows):
                //   0..4,095     (x12=0):             EXEC (<= 4,095 cycles + frozen row 4,095)
                //   4,096..5,119 (x12=1,x11=0,x10=0): P2 (128 × 8)
                //   5,120..5,631 (x12=1,x11=0,x10=1,x9=0): STATE_IN (128 × 4)
                //   5,632..6,143 (x12=1,x11=0,x10=1,x9=1): STATE_OUT (128 × 4)
                //   6,144..8,191 (x12=1,x11=1):       BOOT (512 × 4)
                let ie = one.sub(x[12]);
                let mut eq_le = ie;
                for b in 0..12 {
                    eq_le = eq_le.mul(x[b]);
                }
                let om11 = one.sub(x[11]);
                let om10 = one.sub(x[10]);
                let om9 = one.sub(x[9]);
                let x12_om11 = x[12].mul(om11);
                is_p2 = x12_om11.mul(om10);
                is_p2_perm = is_p2.mul(nx2);
                is_p2_io = is_p2.mul(x[2]);
                p2_s0 = is_p2_perm.mul(nx1).mul(nx0);
                p2_s3 = is_p2_perm.mul(x[1]).mul(x[0]);
                p2_io_0 = is_p2_io.mul(nx1).mul(nx0);
                p2_s7 = is_p2_io.mul(x[1]).mul(x[0]);
                is_p2_io_trans = is_p2_io.sub(p2_s7);

                is_state = x12_om11.mul(x[10]);
                is_state_in = is_state.mul(om9);
                is_state_out = is_state.mul(x[9]);
                let nx10 = nx1.mul(nx0);
                state_s0 = is_state.mul(nx10);
                state_in_s0 = is_state_in.mul(nx10);
                state_out_s0 = is_state_out.mul(nx10);

                let mut prod_zero_9 = one;
                let mut prod_one_9 = one;
                for b in 0..9 {
                    prod_zero_9 = prod_zero_9.mul(one.sub(x[b]));
                    prod_one_9 = prod_one_9.mul(x[b]);
                }
                eq_first_state_in = is_state_in.mul(prod_zero_9);
                eq_last_state_in = is_state_in.mul(prod_one_9);
                eq_first_state_out = is_state_out.mul(prod_zero_9);
                eq_last_state_out = is_state_out.mul(prod_one_9);

                // Degree-1 block index decomposition for `STATE_IN`/`STATE_OUT` (blk = 4*blk_hi + blk_lo):
                blk_lo = x[2].add(x[3].scale(F(2)));
                blk_hi = x[4]
                    .add(x[5].scale(F(2)))
                    .add(x[6].scale(F(4)))
                    .add(x[7].scale(F(8)))
                    .add(x[8].scale(F(16)));
                is_reg_blk = one
                    .sub(x[4])
                    .mul(one.sub(x[5]))
                    .mul(one.sub(x[6]))
                    .mul(one.sub(x[7]))
                    .mul(one.sub(x[8]));

                // dm_act = x12 * (1 - (1 - x11) * (1 - x10) * x2) — individual deg <= 1 in EVERY x[b]!
                dm_act = x[12].mul(one.sub(om11.mul(om10).mul(x[2])));
                dm_s0 = dm_act.mul(nx1).mul(nx0);
                dm_s1 = dm_act.mul(nx1).mul(x[0]);
                dm_s2 = dm_act.mul(x[1]).mul(nx0);
                dm_s3 = dm_act.mul(x[1]).mul(x[0]);
                let low_g = x[0].add(x[1].scale(F(2)));
                let x2_4 = x[2].scale(F(4));
                block_base = row_val.sub(low_g).sub(x2_4);
                io_pair_base = row_val.add(low_g).sub(x2_4);
                (ie, eq_le)
            } else if use_p2 {
                // Partition: 0..4,095 = EXEC, 4,096..6,143 = P2 (256 × 8), 6,144..8,191 = BOOT (512 × 4)
                let ie = one.sub(x[12]);
                // eq_last_exec = eq(x, 4095) = (1 - x[12]) * prod_{b=0..12} x[b]
                let mut eq_le = ie;
                for b in 0..12 {
                    eq_le = eq_le.mul(x[b]);
                }
                is_p2 = x[12].mul(one.sub(x[11]));
                is_p2_perm = is_p2.mul(nx2);
                is_p2_io = is_p2.mul(x[2]);
                p2_s0 = is_p2_perm.mul(nx1).mul(nx0);
                p2_s3 = is_p2_perm.mul(x[1]).mul(x[0]);
                p2_io_0 = is_p2_io.mul(nx1).mul(nx0);
                p2_s7 = is_p2_io.mul(x[1]).mul(x[0]);
                is_p2_io_trans = is_p2_io.sub(p2_s7);
                // dm_act = is_boot + is_p2_perm = x[12] * (1 - (1 - x[11]) * x[2])
                dm_act = x[12].mul(one.sub(one.sub(x[11]).mul(x[2])));
                dm_s0 = dm_act.mul(nx1).mul(nx0);
                dm_s1 = dm_act.mul(nx1).mul(x[0]);
                dm_s2 = dm_act.mul(x[1]).mul(nx0);
                dm_s3 = dm_act.mul(x[1]).mul(x[0]);
                let low_g = x[0].add(x[1].scale(F(2)));
                let x2_4 = x[2].scale(F(4));
                block_base = row_val.sub(low_g).sub(x2_4);
                io_pair_base = row_val.add(low_g).sub(x2_4);
                (ie, eq_le)
            } else {
                // Non-ZK (`zk = false`): rows 0..6,143 = RV32IM exec cycles, rows 6,144..8,191 = boot-hash rows!
                let ie = one.sub(is_boot);
                // eq_last_exec = eq(x, 6143): x[12]=1, x[11]=0, x[0..11]=1
                let mut eq_le = x[12].mul(one.sub(x[11]));
                for b in 0..11 {
                    eq_le = eq_le.mul(x[b]);
                }
                dm_act = is_boot;
                dm_s0 = b_s0;
                dm_s1 = b_s1;
                dm_s2 = b_s2;
                dm_s3 = b_s3;
                (ie, eq_le)
            };

            (is_boot, is_blind, is_blind_gkr, is_exec, eq_le, eq32, eq_fb, eq_lb, b_s0, b_s1, b_s2, b_s3)
        } else {
            // is_blind = x[l-1] * x[l-2] * x[l-3] (top 1/8 of rows: 7*2^{l-3} .. 2^l - 1)
            let is_blind = x[l - 1].mul(x[l - 2]).mul(x[l - 3]);
            let is_exec = one.sub(is_blind);
            let is_blind_gkr = is_blind.mul(one.sub(x[l - 4]));
            let mut eq_le = x[l - 1].mul(x[l - 2]).mul(one.sub(x[l - 3]));
            for b in 0..(l - 3) {
                eq_le = eq_le.mul(x[b]);
            }
            (
                EF::ZERO,
                is_blind,
                is_blind_gkr,
                is_exec,
                eq_le,
                EF::ZERO,
                EF::ZERO,
                EF::ZERO,
                EF::ZERO,
                EF::ZERO,
                EF::ZERO,
                EF::ZERO,
            )
        };
    let is_exec_trans = is_exec.sub(eq_last_exec);

    // is_lo32: bits 5..l-1 all 0
    let mut is_lo32 = one;
    for b in 5..l {
        is_lo32 = is_lo32.mul(one.sub(x[b]));
    }
    let is_ge32_exec = is_exec.sub(is_lo32);

    // is_lo256: bits 8..l-1 all 0
    let mut is_lo256 = one;
    for b in 8..l {
        is_lo256 = is_lo256.mul(one.sub(x[b]));
    }

    // b4_val = row & 15, a4_val = (row >> 4) & 15, xor4_val = a4 ^ b4 (multilinear!)
    let mut b4_val = EF::ZERO;
    let mut a4_val = EF::ZERO;
    let mut xor4_val = EF::ZERO;
    for b in 0..4 {
        let w = F(1u64 << b);
        let xb = x[b];
        let xa = x[b + 4];
        b4_val = b4_val.add(xb.scale(w));
        a4_val = a4_val.add(xa.scale(w));
        // xa XOR xb = xa + xb - 2*xa*xb
        let xab = xa.add(xb).sub(xa.mul(xb).scale(F(2)));
        xor4_val = xor4_val.add(xab.scale(w));
    }

    // pow2_sh_val = 2^(row & 31) = prod_{b=0..4} ((1 - x[b]) + 2^(2^b) * x[b])
    let mut pow2_sh_val = one;
    for b in 0..5 {
        let mult = F(1u64 << (1usize << b));
        let factor = one.sub(x[b]).add(x[b].scale(mult));
        pow2_sh_val = pow2_sh_val.mul(factor);
    }

    RowCoords {
        log_rows: l,
        x0: x[0],
        x1: x[1],
        x2: x[2],
        x9,
        x12,
        row_val,
        eq_zero,
        eq_last_exec,
        is_exec,
        is_exec_trans,
        is_lo32,
        is_ge32_exec,
        is_lo256,
        is_blind,
        is_blind_gkr,
        is_boot,
        is_p2,
        is_p2_perm,
        is_p2_io,
        p2_s0,
        p2_s3,
        p2_io_0,
        p2_s7,
        is_p2_io_trans,
        is_state,
        is_state_in,
        is_state_out,
        state_s0,
        state_in_s0,
        state_out_s0,
        eq_first_state_in,
        eq_last_state_in,
        eq_first_state_out,
        eq_last_state_out,
        is_reg_blk,
        blk_lo,
        blk_hi,
        dm_act,
        dm_s0,
        dm_s1,
        dm_s2,
        dm_s3,
        block_base,
        io_pair_base,
        eq_row32,
        eq_first_boot,
        eq_last_boot,
        b_s0,
        b_s1,
        b_s2,
        b_s3,
        a4_val,
        b4_val,
        xor4_val,
        pow2_sh_val,
    }
}

/// Public per-row MLE values evaluated at `x` (either boolean hypercube row or Zerocheck `r_zc`).
#[derive(Copy, Clone, Debug)]
pub struct PubRowEval {
    pub rom_active: EF,
    pub rom_fp: EF,
    pub is_elf_init: EF,
    pub elf_init_addr: EF,
    pub ram_init_val: EF,
    pub is_extra_ram: EF,  // row in 32 + n_elf_init .. N_EXEC - 1
    pub is_ram_step: EF,   // row in 32 + n_elf_init - 1 .. N_EXEC - 2
    pub pub_in_active: EF,
    pub pub_in_fp: EF,
    pub pub_out_active: EF,
    pub pub_out_fp: EF,
}

#[inline(always)]
pub fn fp2(tag: u64, a: EF, g: EF) -> EF {
    EF::from_base(F(tag)).add(g.mul(a))
}

#[inline(always)]
pub fn fp3(tag: u64, a: EF, b: EF, g: EF, g2: EF) -> EF {
    EF::from_base(F(tag)).add(g.mul(a)).add(g2.mul(b))
}

#[inline(always)]
pub fn fp4(tag: u64, a: EF, b: EF, c: EF, g: EF, g2: EF, g3: EF) -> EF {
    EF::from_base(F(tag)).add(g.mul(a)).add(g2.mul(b)).add(g3.mul(c))
}

#[inline(always)]
pub fn fp7(
    tag: u64,
    a: EF, b: EF, c: EF, d: EF, e: EF, f: EF,
    gp: &[EF; 7],
) -> EF {
    EF::from_base(F(tag))
        .add(gp[1].mul(a))
        .add(gp[2].mul(b))
        .add(gp[3].mul(c))
        .add(gp[4].mul(d))
        .add(gp[5].mul(e))
        .add(gp[6].mul(f))
}

/// Precomputed per-row public vectors (length `N_ROWS`) for fast prover Zerocheck & GKR leaf building.
#[derive(Clone, Debug)]
pub struct PublicRowTables {
    pub rom_active: Vec<F>,
    pub rom_fp: Vec<EF>,
    pub is_elf_init: Vec<F>,
    pub elf_init_addr: Vec<F>,
    pub ram_init_val: Vec<F>,
    pub is_extra_ram: Vec<F>,
    pub is_ram_step: Vec<F>,
    pub pub_in_active: Vec<F>,
    pub pub_in_fp: Vec<EF>,
    pub pub_out_active: Vec<F>,
    pub pub_out_fp: Vec<EF>,
}

impl PublicRowTables {
    pub fn build(stmt: &PublicStatement, gamma: EF) -> Self {
        let n = stmt.profile.n_rows();
        let n_exec = stmt.profile.n_exec();
        let mut gp = [EF::ONE; 7];
        for i in 1..7 {
            gp[i] = gp[i - 1].mul(gamma);
        }

        let mut rom_active = vec![F::ZERO; n];
        let mut rom_fp = if stmt.profile.use_rt_elf {
            // In rt_elf mode, rom_fp(r) = TAG_ROM + g*rom_pc(r) + g^2*rom_ctl_reg(r) + g^3*rom_imm(r)
            // on EVERY row (so its MLE equals fp4(TAG_ROM, elf_eval[1..4]) identically!).
            vec![EF::from_base(F(TAG_ROM)); n]
        } else {
            vec![EF::ZERO; n]
        };
        if !stmt.profile.use_boot_hash {
            for (i, e) in stmt.rom.iter().enumerate() {
                rom_active[i] = F::ONE;
                rom_fp[i] = if stmt.profile.use_rt_elf {
                    fp4(
                        TAG_ROM,
                        EF::from_base(F(e.pc as u64)),
                        EF::from_base(F(e.ctl_reg_pack())),
                        EF::from_base(F(e.imm as u64)),
                        gp[1],
                        gp[2],
                        gp[3],
                    )
                } else {
                    fp7(
                        TAG_ROM,
                        EF::from_base(F(e.pc as u64)),
                        EF::from_base(F(e.ctl_pack())),
                        EF::from_base(F(e.rd as u64)),
                        EF::from_base(F(e.rs1 as u64)),
                        EF::from_base(F(e.rs2 as u64)),
                        EF::from_base(F(e.imm as u64)),
                        &gp,
                    )
                };
            }
        }

        let mut is_elf_init = vec![F::ZERO; n];
        let mut elf_init_addr = if stmt.profile.use_boot_hash && !stmt.profile.use_chunk {
            vec![F(stmt.elf_max_addr as u64); n]
        } else {
            vec![F::ZERO; n]
        };
        let mut ram_init_val = vec![F::ZERO; n];
        let mut is_extra_ram = vec![F::ZERO; n];
        let mut is_ram_step = vec![F::ZERO; n];
        if !stmt.profile.use_chunk {
            let (first_extra, first_step) = if stmt.profile.use_boot_hash {
                // Row 32 is the elf_max_addr anchor; extra zero-init RAM starts at row 33!
                is_elf_init[32] = F::ONE;
                (33usize, 32usize)
            } else {
                for (k, &(addr, val)) in stmt.elf_init.iter().enumerate() {
                    let r = 32 + k;
                    is_elf_init[r] = F::ONE;
                    elf_init_addr[r] = F(addr as u64);
                    ram_init_val[r] = F(val as u64);
                }
                let fe = 32 + stmt.elf_init.len();
                (fe, fe - 1)
            };

            for r in first_extra..n_exec {
                is_extra_ram[r] = F::ONE;
            }
            for r in first_step..(n_exec - 1) {
                is_ram_step[r] = F::ONE;
            }
        }

        let mut pub_in_active = vec![F::ZERO; n];
        let mut pub_in_fp = vec![EF::ZERO; n];
        for (i, &val) in stmt.pub_inputs.iter().enumerate() {
            pub_in_active[i] = F::ONE;
            pub_in_fp[i] = fp3(
                TAG_PUB_IN,
                EF::from_base(F(i as u64)),
                EF::from_base(F(val as u64)),
                gp[1],
                gp[2],
            );
        }
        if stmt.profile.enable_ctx_read() {
            let ctx_u64 = [stmt.ctx[0].0, stmt.ctx[1].0, stmt.ctx[2].0, stmt.ctx[3].0];
            let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
            for j in 0..CTX_U32_WORDS {
                let idx = (SYSCALL_READ_CTX_BASE as usize) + j;
                pub_in_active[idx] = F::ONE;
                pub_in_fp[idx] = fp3(
                    TAG_PUB_IN,
                    EF::from_base(F(idx as u64)),
                    EF::from_base(F(ctx_words[j] as u64)),
                    gp[1],
                    gp[2],
                );
            }
        }

        let mut pub_out_active = vec![F::ZERO; n];
        let mut pub_out_fp = vec![EF::ZERO; n];
        for (k, &(idx, val)) in stmt.pub_outputs.iter().enumerate() {
            let r = 32 + k;
            pub_out_active[r] = F::ONE;
            pub_out_fp[r] = fp3(
                TAG_PUB_OUT,
                EF::from_base(F(idx as u64)),
                EF::from_base(F(val as u64)),
                gp[1],
                gp[2],
            );
        }

        Self {
            rom_active,
            rom_fp,
            is_elf_init,
            elf_init_addr,
            ram_init_val,
            is_extra_ram,
            is_ram_step,
            pub_in_active,
            pub_in_fp,
            pub_out_active,
            pub_out_fp,
        }
    }

    #[inline]
    pub fn at_row(&self, r: usize) -> PubRowEval {
        PubRowEval {
            rom_active: EF::from_base(self.rom_active[r]),
            rom_fp: self.rom_fp[r],
            is_elf_init: EF::from_base(self.is_elf_init[r]),
            elf_init_addr: EF::from_base(self.elf_init_addr[r]),
            ram_init_val: EF::from_base(self.ram_init_val[r]),
            is_extra_ram: EF::from_base(self.is_extra_ram[r]),
            is_ram_step: EF::from_base(self.is_ram_step[r]),
            pub_in_active: EF::from_base(self.pub_in_active[r]),
            pub_in_fp: self.pub_in_fp[r],
            pub_out_active: EF::from_base(self.pub_out_active[r]),
            pub_out_fp: self.pub_out_fp[r],
        }
    }
}

/// Evaluate all public row MLEs at an arbitrary point `r_zc` (used by verifier in `O(N_ROWS)`).
pub fn eval_pub_row_at_point(stmt: &PublicStatement, r_zc: &[EF], gamma: EF) -> PubRowEval {
    if stmt.profile.use_boot_hash {
        let rc = eval_row_coords_ext(r_zc, true, stmt.profile.use_p2, stmt.profile.use_chunk);
        return pub_row_eval_boot_io_ext(
            &rc,
            stmt.elf_max_addr,
            &stmt.pub_inputs,
            &stmt.pub_outputs,
            &stmt.ctx,
            r_zc,
            gamma,
            stmt.profile.use_chunk,
        );
    }
    let eq = build_eq_table(r_zc);
    let n_exec = stmt.profile.n_exec();
    let mut gp = [EF::ONE; 7];
    for i in 1..7 {
        gp[i] = gp[i - 1].mul(gamma);
    }

    let mut rom_active = EF::ZERO;
    let mut rom_fp = if stmt.profile.use_rt_elf {
        EF::from_base(F(TAG_ROM))
    } else {
        EF::ZERO
    };
    for (i, e) in stmt.rom.iter().enumerate() {
        let w = eq[i];
        rom_active = rom_active.add(w);
        if stmt.profile.use_rt_elf {
            let delta = gp[1]
                .scale(F(e.pc as u64))
                .add(gp[2].scale(F(e.ctl_reg_pack())))
                .add(gp[3].scale(F(e.imm as u64)));
            rom_fp = rom_fp.add(w.mul(delta));
        } else {
            let fp = fp7(
                TAG_ROM,
                EF::from_base(F(e.pc as u64)),
                EF::from_base(F(e.ctl_pack())),
                EF::from_base(F(e.rd as u64)),
                EF::from_base(F(e.rs1 as u64)),
                EF::from_base(F(e.rs2 as u64)),
                EF::from_base(F(e.imm as u64)),
                &gp,
            );
            rom_fp = rom_fp.add(w.mul(fp));
        }
    }

    let mut is_elf_init = EF::ZERO;
    let mut elf_init_addr = EF::ZERO;
    let mut ram_init_val = EF::ZERO;
    for (k, &(addr, val)) in stmt.elf_init.iter().enumerate() {
        let w = eq[32 + k];
        is_elf_init = is_elf_init.add(w);
        elf_init_addr = elf_init_addr.add(w.scale(F(addr as u64)));
        ram_init_val = ram_init_val.add(w.scale(F(val as u64)));
    }

    let first_extra = 32 + stmt.elf_init.len();
    let mut is_extra_ram = EF::ZERO;
    for r in first_extra..n_exec {
        is_extra_ram = is_extra_ram.add(eq[r]);
    }
    let mut is_ram_step = EF::ZERO;
    for r in (first_extra - 1)..(n_exec - 1) {
        is_ram_step = is_ram_step.add(eq[r]);
    }

    let mut pub_in_active = EF::ZERO;
    let mut pub_in_fp = EF::ZERO;
    for (i, &val) in stmt.pub_inputs.iter().enumerate() {
        let w = eq[i];
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(i as u64)),
            EF::from_base(F(val as u64)),
            gp[1],
            gp[2],
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }
    if stmt.profile.enable_ctx_read() {
        let ctx_u64 = [stmt.ctx[0].0, stmt.ctx[1].0, stmt.ctx[2].0, stmt.ctx[3].0];
        let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
        for j in 0..CTX_U32_WORDS {
            let idx = (SYSCALL_READ_CTX_BASE as usize) + j;
            let w = eq[idx];
            pub_in_active = pub_in_active.add(w);
            let fp = fp3(
                TAG_PUB_IN,
                EF::from_base(F(idx as u64)),
                EF::from_base(F(ctx_words[j] as u64)),
                gp[1],
                gp[2],
            );
            pub_in_fp = pub_in_fp.add(w.mul(fp));
        }
    }

    let mut pub_out_active = EF::ZERO;
    let mut pub_out_fp = EF::ZERO;
    for (k, &(idx, val)) in stmt.pub_outputs.iter().enumerate() {
        let w = eq[32 + k];
        pub_out_active = pub_out_active.add(w);
        let fp = fp3(
            TAG_PUB_OUT,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(val as u64)),
            gp[1],
            gp[2],
        );
        pub_out_fp = pub_out_fp.add(w.mul(fp));
    }

    PubRowEval {
        rom_active,
        rom_fp,
        is_elf_init,
        elf_init_addr,
        ram_init_val,
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    }
}

/// Evaluate the exact 6 ELF-stream MLEs carried in `INNER_CHAL_RV32.pub_elf[6]`:
/// `[rom_active, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init]`.
pub fn eval_pub_elf_at_point(stmt: &PublicStatement, r_zc: &[EF], gamma: EF) -> [EF; 6] {
    let eq = build_eq_table(r_zc);
    let mut gp = [EF::ONE; 7];
    for i in 1..7 {
        gp[i] = gp[i - 1].mul(gamma);
    }

    let mut rom_active = EF::ZERO;
    let mut rom_fp = if stmt.profile.use_rt_elf {
        EF::from_base(F(TAG_ROM))
    } else {
        EF::ZERO
    };
    for (i, e) in stmt.rom.iter().enumerate() {
        let w = eq[i];
        rom_active = rom_active.add(w);
        if stmt.profile.use_rt_elf {
            let delta = gp[1]
                .scale(F(e.pc as u64))
                .add(gp[2].scale(F(e.ctl_reg_pack())))
                .add(gp[3].scale(F(e.imm as u64)));
            rom_fp = rom_fp.add(w.mul(delta));
        } else {
            let fp = fp7(
                TAG_ROM,
                EF::from_base(F(e.pc as u64)),
                EF::from_base(F(e.ctl_pack())),
                EF::from_base(F(e.rd as u64)),
                EF::from_base(F(e.rs1 as u64)),
                EF::from_base(F(e.rs2 as u64)),
                EF::from_base(F(e.imm as u64)),
                &gp,
            );
            rom_fp = rom_fp.add(w.mul(fp));
        }
    }

    let mut is_elf_init = EF::ZERO;
    let mut elf_init_addr = EF::ZERO;
    let mut ram_init_val = EF::ZERO;
    for (k, &(addr, val)) in stmt.elf_init.iter().enumerate() {
        let w = eq[32 + k];
        is_elf_init = is_elf_init.add(w);
        elf_init_addr = elf_init_addr.add(w.scale(F(addr as u64)));
        ram_init_val = ram_init_val.add(w.scale(F(val as u64)));
    }
    let eq_last_elf_init = eq[32 + stmt.elf_init.len() - 1];

    [rom_active, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init]
}

/// Reconstruct the complete `PubRowEval` from `pub_elf[6]` + `RowCoords` + bounded `pub_inputs`/`pub_outputs`
/// (exact formula executed by BCH CashVM on `IN 2` with ZERO ELF bytes on-chain!).
pub fn pub_row_eval_from_elf_and_io(
    rc: &RowCoords,
    pub_elf: &[EF; 6],
    pub_inputs: &[u32],
    pub_outputs: &[(u32, u32)],
    r_zc: &[EF],
    gamma: EF,
) -> PubRowEval {
    let eq = build_eq_table(r_zc);
    let g2 = gamma.square();

    let is_extra_ram = rc.is_ge32_exec.sub(pub_elf[2]);
    let is_ram_step = is_extra_ram.add(pub_elf[5]).sub(rc.eq_last_exec);

    let mut pub_in_active = EF::ZERO;
    let mut pub_in_fp = EF::ZERO;
    for (i, &val) in pub_inputs.iter().enumerate() {
        let w = eq[i];
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(i as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }

    let mut pub_out_active = EF::ZERO;
    let mut pub_out_fp = EF::ZERO;
    for (k, &(idx, val)) in pub_outputs.iter().enumerate() {
        let w = eq[32 + k];
        pub_out_active = pub_out_active.add(w);
        let fp = fp3(
            TAG_PUB_OUT,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_out_fp = pub_out_fp.add(w.mul(fp));
    }

    PubRowEval {
        rom_active: pub_elf[0],
        rom_fp: pub_elf[1],
        is_elf_init: pub_elf[2],
        elf_init_addr: pub_elf[3],
        ram_init_val: pub_elf[4],
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    }
}

/// Reconstruct `PubRowEval` in `O(1)` from committed `f_elf` MLE evaluations `elf_eval[0..8]`
/// + `RowCoords` + bounded `pub_inputs`/`pub_outputs` + `ctx[0..4]` (`SYSCALL_READ_CTX` slots `8..15`).
/// Used by `L0B_M20_LB6` verifier and `WCPU-128` verifier ROM with ZERO `O(N_ROWS)` ELF scan!
pub fn pub_row_eval_from_elf_evals_and_io(
    rc: &RowCoords,
    elf_eval: &[EF; N_ELF_COLS],
    pub_inputs: &[u32],
    pub_outputs: &[(u32, u32)],
    ctx: &[F; 4],
    r_zc: &[EF],
    gamma: EF,
) -> PubRowEval {
    let l = r_zc.len();
    let g2 = gamma.square();
    let g3 = g2.mul(gamma);

    let rom_active = elf_eval[ELF_C_ROM_ACTIVE];
    let rom_fp = fp4(
        TAG_ROM,
        elf_eval[ELF_C_ROM_PC],
        elf_eval[ELF_C_ROM_CTL_REG],
        elf_eval[ELF_C_ROM_IMM],
        gamma,
        g2,
        g3,
    );
    let is_elf_init = elf_eval[ELF_C_IS_ELF_INIT];
    let elf_init_addr = elf_eval[ELF_C_ELF_INIT_ADDR];
    let ram_init_val = elf_eval[ELF_C_ELF_INIT_VAL];
    let eq_last_elf_init = elf_eval[ELF_C_EQ_LAST_ELF_INIT];

    let is_extra_ram = rc.is_ge32_exec.sub(is_elf_init);
    let is_ram_step = is_extra_ram.add(eq_last_elf_init).sub(rc.eq_last_exec);

    // Evaluate eq(r_zc, r) only for the tiny bounded I/O rows (0..16 and 32..40) in O(log_rows)!
    let eq_lo4 = build_eq_table(&r_zc[0..4]);
    let eq_lo3 = build_eq_table(&r_zc[0..3]);
    let mut hi_0 = EF::ONE; // bits 4..l all 0 (rows 0..15)
    for b in 4..l {
        hi_0 = hi_0.mul(EF::ONE.sub(r_zc[b]));
    }
    let mut hi_32 = EF::ONE.sub(r_zc[3]).mul(EF::ONE.sub(r_zc[4])).mul(r_zc[5]); // bits 3,4=0, bit 5=1, bits 6..l=0 (rows 32..39)
    for b in 6..l {
        hi_32 = hi_32.mul(EF::ONE.sub(r_zc[b]));
    }

    let mut pub_in_active = EF::ZERO;
    let mut pub_in_fp = EF::ZERO;
    for (i, &val) in pub_inputs.iter().enumerate() {
        let w = hi_0.mul(eq_lo4[i]);
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(i as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }
    let ctx_u64 = [ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0];
    let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
    for j in 0..CTX_U32_WORDS {
        let idx = (SYSCALL_READ_CTX_BASE as usize) + j;
        let w = hi_0.mul(eq_lo4[idx]);
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(ctx_words[j] as u64)),
            gamma,
            g2,
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }

    let mut pub_out_active = EF::ZERO;
    let mut pub_out_fp = EF::ZERO;
    for (k, &(idx, val)) in pub_outputs.iter().enumerate() {
        let w = hi_32.mul(eq_lo3[k]);
        pub_out_active = pub_out_active.add(w);
        let fp = fp3(
            TAG_PUB_OUT,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_out_fp = pub_out_fp.add(w.mul(fp));
    }

    PubRowEval {
        rom_active,
        rom_fp,
        is_elf_init,
        elf_init_addr,
        ram_init_val,
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    }
}

/// Reconstruct `PubRowEval` in `O(log_rows)` for `use_boot_hash == true` (`L0B_1TREE_LB9_2R` / `LB10_2R`):
/// ZERO `f_elf` openings and ZERO `O(N_ROWS)` ELF scan!
pub fn pub_row_eval_boot_io(
    rc: &RowCoords,
    elf_max_addr: u32,
    pub_inputs: &[u32],
    pub_outputs: &[(u32, u32)],
    ctx: &[F; 4],
    r_zc: &[EF],
    gamma: EF,
) -> PubRowEval {
    pub_row_eval_boot_io_ext(rc, elf_max_addr, pub_inputs, pub_outputs, ctx, r_zc, gamma, false)
}

pub fn pub_row_eval_boot_io_ext(
    rc: &RowCoords,
    elf_max_addr: u32,
    pub_inputs: &[u32],
    pub_outputs: &[(u32, u32)],
    ctx: &[F; 4],
    r_zc: &[EF],
    gamma: EF,
    use_chunk: bool,
) -> PubRowEval {
    let l = r_zc.len();
    let g2 = gamma.square();

    let (is_elf_init, elf_init_addr, is_extra_ram, is_ram_step) = if use_chunk {
        (EF::ZERO, EF::ZERO, EF::ZERO, EF::ZERO)
    } else {
        (
            rc.eq_row32,
            EF::from_base(F(elf_max_addr as u64)),
            rc.is_ge32_exec.sub(rc.eq_row32),
            rc.is_ge32_exec.sub(rc.eq_last_exec),
        )
    };

    let eq_lo4 = build_eq_table(&r_zc[0..4]);
    let eq_lo3 = build_eq_table(&r_zc[0..3]);
    let mut hi_0 = EF::ONE;
    for b in 4..l {
        hi_0 = hi_0.mul(EF::ONE.sub(r_zc[b]));
    }
    let mut hi_32 = EF::ONE.sub(r_zc[3]).mul(EF::ONE.sub(r_zc[4])).mul(r_zc[5]);
    for b in 6..l {
        hi_32 = hi_32.mul(EF::ONE.sub(r_zc[b]));
    }

    let mut pub_in_active = EF::ZERO;
    let mut pub_in_fp = EF::ZERO;
    for (i, &val) in pub_inputs.iter().enumerate() {
        let w = hi_0.mul(eq_lo4[i]);
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(i as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }
    let ctx_u64 = [ctx[0].0, ctx[1].0, ctx[2].0, ctx[3].0];
    let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
    for j in 0..CTX_U32_WORDS {
        let idx = (SYSCALL_READ_CTX_BASE as usize) + j;
        let w = hi_0.mul(eq_lo4[idx]);
        pub_in_active = pub_in_active.add(w);
        let fp = fp3(
            TAG_PUB_IN,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(ctx_words[j] as u64)),
            gamma,
            g2,
        );
        pub_in_fp = pub_in_fp.add(w.mul(fp));
    }

    let mut pub_out_active = EF::ZERO;
    let mut pub_out_fp = EF::ZERO;
    for (k, &(idx, val)) in pub_outputs.iter().enumerate() {
        let w = hi_32.mul(eq_lo3[k]);
        pub_out_active = pub_out_active.add(w);
        let fp = fp3(
            TAG_PUB_OUT,
            EF::from_base(F(idx as u64)),
            EF::from_base(F(val as u64)),
            gamma,
            g2,
        );
        pub_out_fp = pub_out_fp.add(w.mul(fp));
    }

    PubRowEval {
        rom_active: EF::ZERO,
        rom_fp: EF::ZERO,
        is_elf_init,
        elf_init_addr,
        ram_init_val: EF::ZERO,
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    }
}

// ===================================================================== AIR Evaluator

#[inline(always)]
fn recon4(b: &[EF]) -> EF {
    b[0].add(b[1].scale(F(256)))
        .add(b[2].scale(F(65536)))
        .add(b[3].scale(F(16777216)))
}

#[inline(always)]
fn bool_chk(v: EF) -> EF {
    v.mul(v.sub(EF::ONE))
}

/// Evaluate ALL RV32IM AIR constraints batched via Horner with `alpha_air` (legacy `L0a`/`L0b` mode).
/// Guaranteed max individual row-variable degree <= 7 (`eq_tau * air <= DEG_ZC = 8`).
pub fn eval_rv32im_air(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    pc_init: u32,
    exit_code: u32,
    alpha_air: EF,
) -> EF {
    eval_rv32im_air_with_mode(rc, col, next, pub_row, pc_init, exit_code, alpha_air, false)
}

/// Evaluate ALL RV32IM AIR constraints batched via Horner with `alpha_air` (`L0a` / `L0b_rt_elf` mode).
pub fn eval_rv32im_air_with_mode(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    pc_init: u32,
    exit_code: u32,
    alpha_air: EF,
    forbid_trap: bool,
) -> EF {
    let mut next_full = [EF::ZERO; N_NEXT_BOOT];
    next_full[0] = next[0];
    next_full[1] = next[1];
    next_full[16] = next[2];
    next_full[17] = next[3];
    eval_rv32im_air_full(
        rc,
        col,
        &next_full,
        pub_row,
        pc_init,
        exit_code,
        0,
        0,
        &[F::ZERO; 5],
        alpha_air,
        forbid_trap,
        false,
        false,
    )
}

/// Full RV32IM AIR evaluator supporting optional in-trace `DM-GL16` Boot-Hash (`use_boot_hash == true`)
/// and native `SYSCALL_POSEIDON2_COMPRESS` precompile (`use_p2 == true`).
/// Guaranteed max individual row-variable degree `<= 7` (`use_boot_hash == false`, `eq_tau * air <= 8`)
/// or `<= 8` (`use_boot_hash == true`, `eq_tau * air <= DEG_ZC_BOOT = 9`).
pub fn eval_rv32im_air_full(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next_full: &[EF; N_NEXT_BOOT],
    pub_row: &PubRowEval,
    pc_init: u32,
    exit_code: u32,
    elf_max_addr: u32,
    n_elf_init: u32,
    prog_hash_gl16: &Digest5,
    alpha_air: EF,
    forbid_trap: bool,
    use_boot_hash: bool,
    use_p2: bool,
) -> EF {
    eval_rv32im_air_ext(
        rc,
        col,
        next_full,
        pub_row,
        pc_init,
        exit_code,
        elf_max_addr,
        n_elf_init,
        prog_hash_gl16,
        alpha_air,
        forbid_trap,
        use_boot_hash,
        use_p2,
        None,
    )
}

pub fn eval_rv32im_air_ext(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next_full: &[EF; N_NEXT_BOOT],
    pub_row: &PubRowEval,
    pc_init: u32,
    exit_code: u32,
    elf_max_addr: u32,
    n_elf_init: u32,
    prog_hash_gl16: &Digest5,
    alpha_air: EF,
    forbid_trap: bool,
    use_boot_hash: bool,
    use_p2: bool,
    chunk: Option<&ChunkBoundary>,
) -> EF {
    let one = EF::ONE;
    let two = EF::from_base(F(2));
    let four = EF::from_base(F(4));
    let pow2_32 = EF::from_base(F(POW2_32));
    let pow2_31 = EF::from_base(F(POW2_31));

    let pc = col[C_PC];
    let halted = col[C_HALTED];
    let paused = if chunk.is_some() { col[C_PAUSED] } else { EF::ZERO };
    let f_arith = col[C_F_ARITH];
    let f_ctrl = col[C_F_CTRL];
    let f_bit = col[C_F_BIT];
    let f_shift = col[C_F_SHIFT];
    let f_mul = col[C_F_MUL];
    let f_div = col[C_F_DIV];
    let f_mem = col[C_F_MEM];
    let sum_f7 = f_arith.add(f_ctrl).add(f_bit).add(f_shift).add(f_mul).add(f_div).add(f_mem);
    let f_sys = one.sub(halted).sub(paused).sub(sum_f7);

    let s0 = col[C_S0];
    let s1 = col[C_S1];
    let s2 = col[C_S2];
    let ns0 = one.sub(s0);
    let ns1 = one.sub(s1);
    let ns2 = one.sub(s2);

    // 2-bit and 3-bit sub-op selectors (keep degrees minimal!)
    let sub00 = ns0.mul(ns1);
    let sub01 = s0.mul(ns1);
    let sub10 = ns0.mul(s1);
    let sub11 = s0.mul(s1);

    let use_imm = col[C_USE_IMM];
    let rs1_val = col[C_RS1_VAL];
    let rd_nz = col[C_RD_NZ];
    let old_rd = col[C_OLD_RD];
    let new_rd = col[C_NEW_RD];

    let a_word = recon4(&col[C_A0..C_A0 + 4]);
    let b_word = recon4(&col[C_B0..C_B0 + 4]);
    let r_word = recon4(&col[C_R0..C_R0 + 4]);
    let x_word = recon4(&col[C_X0..C_X0 + 4]);
    let u_word = recon4(&col[C_U0..C_U0 + 4]);

    let u0 = col[C_U0]; let u1 = col[C_U0 + 1]; let u2 = col[C_U0 + 2]; let u3 = col[C_U0 + 3];
    let v0 = col[C_V0]; let v1 = col[C_V0 + 1]; let v2 = col[C_V0 + 2]; let v3 = col[C_V0 + 3];
    let w0 = col[C_W0]; let w1 = col[C_W0 + 1]; let w2 = col[C_W0 + 2]; let w3 = col[C_W0 + 3];

    let imm = col[C_IMM];
    let next_pc = next_full[0];
    let next_halted = next_full[1];
    let next_ram_active = next_full[16];
    let next_paused = next_full[17];

    let ie = rc.is_exec;
    let iet = rc.is_exec_trans;
    let act = ie.mul(one.sub(halted).sub(paused));

    let mut c: Vec<EF> = Vec::with_capacity(140);

    // ==================== 1. Boundaries, Booleanity, HALT/PAUSE Freeze ====================
    if let Some(cb) = chunk {
        let hi_ef = EF::from_base(F(cb.halted_in as u64));
        let ho_ef = EF::from_base(F(cb.halted_out as u64));
        let eci_ef = EF::from_base(F(cb.exit_code_in as u64));
        let eco_ef = EF::from_base(F(cb.exit_code_out as u64));
        c.push(rc.eq_zero.mul(pc.sub(EF::from_base(F(cb.pc_in as u64)))));
        c.push(rc.eq_zero.mul(halted.sub(hi_ef)));
        c.push(rc.eq_zero.mul(paused));
        c.push(rc.eq_zero.mul(bool_chk(hi_ef)));
        c.push(rc.eq_zero.mul(bool_chk(ho_ef)));
        c.push(rc.eq_zero.mul(hi_ef).mul(eco_ef.sub(eci_ef)));
        c.push(rc.eq_zero.mul(one.sub(ho_ef)).mul(eco_ef));
        c.push(rc.eq_last_exec.mul(one.sub(halted).sub(paused)));
        c.push(rc.eq_last_exec.mul(pc.sub(EF::from_base(F(cb.pc_out as u64)))));
        c.push(rc.eq_last_exec.mul(halted.sub(ho_ef)));
        c.push(ie.mul(bool_chk(paused)));
        c.push(ie.mul(paused).mul(halted));
        c.push(ie.mul(paused).mul(sum_f7));
        c.push(iet.mul(paused).mul(one.sub(next_paused)));
        c.push(iet.mul(paused).mul(next_pc.sub(pc)));
        c.push(iet.mul(halted).mul(next_paused));
    } else {
        // Initial row: pc == pc_init, halted == 0
        c.push(rc.eq_zero.mul(pc.sub(EF::from_base(F(pc_init as u64)))));
        c.push(rc.eq_zero.mul(halted));
        // Final execution row: halted == 1
        c.push(rc.eq_last_exec.mul(one.sub(halted)));
    }

    // Booleanity of halted, f_arith..f_mem, f_sys, s0..s2, use_imm, rd_nz
    c.push(ie.mul(bool_chk(halted)));
    c.push(ie.mul(bool_chk(f_arith)));
    c.push(ie.mul(bool_chk(f_ctrl)));
    c.push(ie.mul(bool_chk(f_bit)));
    c.push(ie.mul(bool_chk(f_shift)));
    c.push(ie.mul(bool_chk(f_mul)));
    c.push(ie.mul(bool_chk(f_div)));
    c.push(ie.mul(bool_chk(f_mem)));
    c.push(ie.mul(bool_chk(f_sys)));
    c.push(ie.mul(bool_chk(s0)));
    c.push(ie.mul(bool_chk(s1)));
    c.push(ie.mul(bool_chk(s2)));
    c.push(ie.mul(bool_chk(use_imm)));
    c.push(ie.mul(bool_chk(rd_nz)));

    // When halted == 1: all 7 class flags are 0, next.halted == 1, next.pc == pc
    c.push(ie.mul(halted).mul(sum_f7));
    c.push(iet.mul(halted).mul(one.sub(next_halted)));
    c.push(iet.mul(halted).mul(next_pc.sub(pc)));

    // Operand word bindings (on active non-halted rows):
    // When !f_mem: a_word == rs1_val
    c.push(act.mul(one.sub(f_mem)).mul(a_word.sub(rs1_val)));
    // When use_imm == 1: b_word == imm
    c.push(act.mul(use_imm).mul(b_word.sub(imm)));

    // When !f_sys && rd_nz == 0: new_rd == 0
    c.push(act.mul(one.sub(f_sys)).mul(one.sub(rd_nz)).mul(new_rd));

    // Sequential PC transition for non-ctrl, non-halt active rows: next.pc == pc + 4 (and next.halted == 0)
    // Wait: f_sys with s0==0 (ECALL) and HALT (u0==0 && u1==0 && (!use_p2 || v0==0)) freezes PC and sets next.halted == 1!
    let is_ecall = f_sys.mul(ns0);
    let is_halt_ecall = if use_p2 {
        is_ecall.mul(one.sub(u0)).mul(one.sub(u1)).mul(one.sub(v0))
    } else {
        is_ecall.mul(one.sub(u0)).mul(one.sub(u1))
    };
    let is_normal_seq = one.sub(halted).sub(paused).sub(f_ctrl).sub(is_halt_ecall);
    c.push(iet.mul(one.sub(halted).sub(paused)).mul(next_halted.sub(is_halt_ecall)));
    c.push(iet.mul(is_normal_seq).mul(next_pc.sub(pc.add(four))));
    c.push(iet.mul(is_halt_ecall).mul(next_pc.sub(pc)));

    // ==================== 2. Class 0: f_arith (ADD, SUB, SLT, SLTU, LUI, AUIPC) ====================
    // v0 = carry / borrow / lt (boolean), w0 = a_msb, w1 = b_msb
    let fa = ie.mul(f_arith);
    c.push(fa.mul(bool_chk(v0)));
    c.push(fa.mul(bool_chk(w0)));
    c.push(fa.mul(bool_chk(w1)));
    // sub=0 (ADD): r_word + v0 * 2^32 == a_word + b_word, res = r_word
    let fa_add = fa.mul(ns2).mul(sub00);
    c.push(fa_add.mul(r_word.add(v0.mul(pow2_32)).sub(a_word.add(b_word))));
    // sub=1 (SUB): r_word + b_word == a_word + v0 * 2^32, res = r_word
    let fa_sub = fa.mul(ns2).mul(sub01);
    c.push(fa_sub.mul(r_word.add(b_word).sub(a_word.add(v0.mul(pow2_32)))));
    // sub=2 (SLT): signed a < b => a_s = a + (1-2*w0)*2^31, b_s = b + (1-2*w1)*2^31; r_word + b_s == a_s + v0 * 2^32
    let a_signed_shift = a_word.add(one.sub(w0.scale(F(2))).mul(pow2_31));
    let b_signed_shift = b_word.add(one.sub(w1.scale(F(2))).mul(pow2_31));
    let fa_slt = fa.mul(ns2).mul(sub10);
    c.push(fa_slt.mul(r_word.add(b_signed_shift).sub(a_signed_shift.add(v0.mul(pow2_32)))));
    // sub=3 (SLTU): r_word + b_word == a_word + v0 * 2^32, res = v0
    let fa_sltu = fa.mul(ns2).mul(sub11);
    c.push(fa_sltu.mul(r_word.add(b_word).sub(a_word.add(v0.mul(pow2_32)))));
    // sub=4 (LUI): r_word == imm
    let fa_lui = fa.mul(s2).mul(sub00);
    c.push(fa_lui.mul(r_word.sub(imm)));
    // sub=5 (AUIPC): r_word + v0 * 2^32 == pc + imm
    let fa_auipc = fa.mul(s2).mul(sub01);
    c.push(fa_auipc.mul(r_word.add(v0.mul(pow2_32)).sub(pc.add(imm))));
    // Writeback for f_arith when rd_nz == 1:
    // For ADD/SUB/LUI/AUIPC (ns2*ns1 + s2 == 1 - ns2*s1): new_rd == r_word; for SLT/SLTU (ns2*s1): new_rd == v0
    let fa_is_cmp = ns2.mul(s1);
    let fa_res = one.sub(fa_is_cmp).mul(r_word).add(fa_is_cmp.mul(v0));
    c.push(fa.mul(rd_nz).mul(new_rd.sub(fa_res)));

    // ==================== 3. Class 1: f_ctrl (JAL, JALR, BEQ, BNE, BLT, BGE, BLTU, BGEU) ====================
    // v0 = is_eq (for BEQ/BNE) OR lt (for BLT/BGE/BLTU/BGEU) OR carry_target (for JAL/JALR)
    // v1 = inv_diff (for BEQ/BNE)
    // v2 = br_taken (boolean: 1 on JAL/JALR or taken branch)
    // v3 = pc_carry (boolean for pc+imm or rs1+imm wrap mod 2^32)
    // w0 = a_msb, w1 = b_msb, w2 = jalr_lsb (boolean)
    // x_word = target_pc (4 bytes in T_U8 => in [0, 2^32-1]!)
    let fc = ie.mul(f_ctrl);
    c.push(fc.mul(bool_chk(v0)));
    c.push(fc.mul(bool_chk(v2)));
    c.push(fc.mul(bool_chk(v3)));
    c.push(fc.mul(bool_chk(w0)));
    c.push(fc.mul(bool_chk(w1)));
    c.push(fc.mul(bool_chk(w2)));

    let _fc_jal = fc.mul(ns2).mul(sub00);
    let fc_jalr = fc.mul(ns2).mul(sub01);
    let fc_beq  = fc.mul(ns2).mul(sub10);
    let fc_bne  = fc.mul(ns2).mul(sub11);
    let fc_blt  = fc.mul(s2).mul(sub00);
    let fc_bge  = fc.mul(s2).mul(sub01);
    let fc_bltu = fc.mul(s2).mul(sub10);
    let fc_bgeu = fc.mul(s2).mul(sub11);

    // Target PC computation:
    // JALR: x_word + w2 + v3 * 2^32 == rs1_val + imm (and x_word is even since x0 is even -> x_word+w2 has LSB stripped;
    // Wait: we must also prove x_word is even on JALR! Check: x_word = next_pc; since next_pc is fetched from ROM on next step
    // and every ROM pc is 4-byte aligned, x_word is automatically 4-byte aligned, AND w2 in {0,1} strips ONLY bit 0!)
    c.push(fc_jalr.mul(x_word.add(w2).add(v3.mul(pow2_32)).sub(rs1_val.add(imm))));
    // Non-JALR (JAL and all 6 branches): x_word + v3 * 2^32 == pc + imm
    let fc_not_jalr = one.sub(ns2.mul(sub01));
    c.push(fc.mul(fc_not_jalr).mul(x_word.add(v3.mul(pow2_32)).sub(pc.add(imm))));

    // JAL & JALR: br_taken == 1, and if rd_nz == 1 then new_rd == pc + 4
    let fc_is_jump = ns2.mul(ns1);
    c.push(fc.mul(fc_is_jump).mul(one.sub(v2)));
    c.push(fc.mul(fc_is_jump).mul(rd_nz).mul(new_rd.sub(pc.add(four))));

    // BEQ / BNE: is_eq = v0, inv_diff = v1
    let fc_eq_grp = fc.mul(ns2).mul(s1);
    let ab_diff = a_word.sub(b_word);
    c.push(fc_eq_grp.mul(v0).mul(ab_diff));
    c.push(fc_eq_grp.mul(ab_diff.mul(v1).sub(one.sub(v0))));
    c.push(fc_beq.mul(v2.sub(v0)));
    c.push(fc_bne.mul(v2.sub(one.sub(v0))));

    // BLT / BGE: signed comparison via r_word + b_s == a_s + v0 * 2^32
    let fc_s_grp = fc.mul(s2).mul(ns1);
    c.push(fc_s_grp.mul(r_word.add(b_signed_shift).sub(a_signed_shift.add(v0.mul(pow2_32)))));
    c.push(fc_blt.mul(v2.sub(v0)));
    c.push(fc_bge.mul(v2.sub(one.sub(v0))));

    // BLTU / BGEU: unsigned comparison via r_word + b == a + v0 * 2^32
    let fc_u_grp = fc.mul(s2).mul(s1);
    c.push(fc_u_grp.mul(r_word.add(b_word).sub(a_word.add(v0.mul(pow2_32)))));
    c.push(fc_bltu.mul(v2.sub(v0)));
    c.push(fc_bgeu.mul(v2.sub(one.sub(v0))));

    // Next PC on f_ctrl: if v2 == 1 -> x_word, else pc + 4
    let ctrl_next_pc = v2.mul(x_word).add(one.sub(v2).mul(pc.add(four)));
    c.push(iet.mul(f_ctrl).mul(next_pc.sub(ctrl_next_pc)));

    // ==================== 4. Class 2: f_bit (XOR, AND, OR) ====================
    // x_word == a_word ^ b_word is PROVED by 8 T_XOR4 lookups in G12 & G13!
    // Exact identities over F_p (no overflow since a+b < 2^33 << P):
    //   XOR (sub=0): res = x_word
    //   AND (sub=1): res = (a_word + b_word - x_word) / 2
    //   OR  (sub=2): res = (a_word + b_word + x_word) / 2
    let fb = ie.mul(f_bit);
    let and_res = a_word.add(b_word).sub(x_word).scale(F(INV_2));
    let or_res  = a_word.add(b_word).add(x_word).scale(F(INV_2));
    c.push(fb.mul(sub00).mul(r_word.sub(x_word)));
    c.push(fb.mul(sub01).mul(r_word.sub(and_res)));
    c.push(fb.mul(sub10).mul(r_word.sub(or_res)));
    c.push(fb.mul(rd_nz).mul(new_rd.sub(r_word)));

    // ==================== 5. Class 3: f_shift (SLL, SRL, SRA) ====================
    // v0 = pow2_sh (2^{b0 & 31}) proved by T_SHAMT lookup in G3!
    // w0 = a_msb (boolean, proved by G15)
    let fsh = ie.mul(f_shift);
    c.push(fsh.mul(bool_chk(w0)));
    // sub=0 (SLL): a_word * pow2_sh == r_word + x_word * 2^32, and u3 == 2 * x3 (u3 in T_U8 => x3 < 128 => hi < 2^31, no mod P wrap!)
    let fsh_sll = fsh.mul(sub00);
    c.push(fsh_sll.mul(a_word.mul(v0).sub(r_word.add(x_word.mul(pow2_32)))));
    c.push(fsh_sll.mul(u3.sub(col[C_X0 + 3].scale(F(2)))));
    // sub=1 (SRL): r_word * pow2_sh + x_word == a_word, x_word + u_word == pow2_sh - 1
    let fsh_srl = fsh.mul(sub01);
    c.push(fsh_srl.mul(r_word.mul(v0).add(x_word).sub(a_word)));
    c.push(fsh_srl.mul(x_word.add(u_word).sub(v0.sub(one))));
    // sub=2 (SRA): r_word * pow2_sh + x_word == a_word + w0 * 2^32 * (pow2_sh - 1), x_word + u_word == pow2_sh - 1
    let fsh_sra = fsh.mul(sub10);
    let sra_fill = w0.mul(pow2_32).mul(v0.sub(one));
    c.push(fsh_sra.mul(r_word.mul(v0).add(x_word).sub(a_word.add(sra_fill))));
    c.push(fsh_sra.mul(x_word.add(u_word).sub(v0.sub(one))));
    c.push(fsh.mul(rd_nz).mul(new_rd.sub(r_word)));

    // ==================== 6. Class 4: f_mul (MUL, MULH, MULHSU, MULHU) ====================
    // Unsigned full product: r_word + x_word * 2^32 == a_word * b_word (mod P),
    // with (x_word - 0xFFFF_FFFF) * v0 == 1 => x_word <= 2^32 - 2 => both sides <= P - 2 < P (EXACT in Z!).
    // Signed high word u_word (4 bytes in G14):
    //   s_a = is_signed_a * w0 (sub 1 or 2 -> s0 ^ s1), s_b = is_signed_b * w1 (sub 1 -> sub01)
    //   u_word + s_a * b_word + s_b * a_word == x_word + v1 * 2^32, v1 in {0, 1, 2}
    let fm = ie.mul(f_mul);
    c.push(fm.mul(bool_chk(w0)));
    c.push(fm.mul(bool_chk(w1)));
    c.push(fm.mul(v1.mul(v1.sub(one)).mul(v1.sub(two))));
    c.push(fm.mul(r_word.add(x_word.mul(pow2_32)).sub(a_word.mul(b_word))));
    c.push(fm.mul(x_word.sub(EF::from_base(F(0xFFFF_FFFF))).mul(v0).sub(one)));
    // Signed adjustment per sub-op (keep degree <= 5!):
    // sub=0 (MUL): new_rd = r_word
    // sub=1 (MULH): s_a = w0, s_b = w1, new_rd = u_word
    // sub=2 (MULHSU): s_a = w0, s_b = 0, new_rd = u_word
    // sub=3 (MULHU): u_word == x_word, new_rd = u_word
    let fm_mulh   = fm.mul(sub01);
    let fm_mulhsu = fm.mul(sub10);
    let fm_mulhu  = fm.mul(sub11);
    c.push(fm_mulh.mul(u_word.add(w0.mul(b_word)).add(w1.mul(a_word)).sub(x_word.add(v1.mul(pow2_32)))));
    c.push(fm_mulhsu.mul(u_word.add(w0.mul(b_word)).sub(x_word.add(v1.mul(pow2_32)))));
    c.push(fm_mulhu.mul(u_word.sub(x_word)));
    let mul_out = sub00.mul(r_word).add(one.sub(sub00).mul(u_word));
    c.push(fm.mul(rd_nz).mul(new_rd.sub(mul_out)));

    // ==================== 7. Class 5: f_div (DIV, DIVU, REM, REMU) ====================
    // sub=0 (DIV), sub=1 (DIVU), sub=2 (REM), sub=3 (REMU):
    //   is_signed = ns0 (sub 0 or 2), is_rem = s1 (sub 2 or 3)
    // v0 = is_b_zero (bool), v1 = inv_b, v2 = signed_res (final result word before rd_nz),
    // w0 = a_msb (bool), w1 = b_msb (bool), w2 = is_abs_res_zero (bool), w3 = inv_abs_res
    // r_word = abs_q, x_word = abs_r, u_word = abs_b - 1 - abs_r (proves 0 <= abs_r < abs_b!)
    // Max abs_q * abs_b + abs_r <= P - 2 < P (EXACT in Z!).
    let fd = ie.mul(f_div);
    c.push(fd.mul(bool_chk(v0)));
    c.push(fd.mul(bool_chk(w0)));
    c.push(fd.mul(bool_chk(w1)));
    c.push(fd.mul(bool_chk(w2)));
    // Zero-divisor detection: v0 == 1 <=> b_word == 0
    c.push(fd.mul(v0).mul(b_word));
    c.push(fd.mul(b_word.mul(v1).sub(one.sub(v0))));

    // Unsigned DIVU (sub=1) & REMU (sub=3): s0 == 1
    let fd_u = fd.mul(s0);
    let fd_u_nz = fd_u.mul(one.sub(v0));
    c.push(fd_u_nz.mul(r_word.mul(b_word).add(x_word).sub(a_word)));
    c.push(fd_u_nz.mul(x_word.add(one).add(u_word).sub(b_word)));
    // Output on DIVU/REMU:
    let divu_out = v0.mul(EF::from_base(F(0xFFFF_FFFF))).add(one.sub(v0).mul(r_word));
    let remu_out = v0.mul(a_word).add(one.sub(v0).mul(x_word));
    c.push(fd.mul(sub01).mul(rd_nz).mul(new_rd.sub(divu_out)));
    c.push(fd.mul(sub11).mul(rd_nz).mul(new_rd.sub(remu_out)));

    // Signed DIV (sub=0) & REM (sub=2): s0 == 0
    // v3 = q_neg = w0 ^ w1 = w0 + w1 - 2*w0*w1 (stored in v3 to keep total degree <= 7!)
    let fd_s = fd.mul(ns0);
    let fd_s_nz = fd_s.mul(one.sub(v0));
    let abs_a = a_word.add(w0.mul(pow2_32.sub(a_word.scale(F(2)))));
    let abs_b = b_word.add(w1.mul(pow2_32.sub(b_word.scale(F(2)))));
    c.push(fd_s.mul(v3.sub(w0.add(w1).sub(w0.mul(w1).scale(F(2))))));
    c.push(fd_s_nz.mul(r_word.mul(abs_b).add(x_word).sub(abs_a)));
    c.push(fd_s_nz.mul(x_word.add(one).add(u_word).sub(abs_b)));
    // w2 == 1 <=> abs_val == 0 (split DIV vs REM so abs_val is degree 1!)
    let fd_div_nz = fd.mul(sub00).mul(one.sub(v0));
    let fd_rem_nz = fd.mul(sub10).mul(one.sub(v0));
    c.push(fd_div_nz.mul(w2).mul(r_word));
    c.push(fd_div_nz.mul(r_word.mul(w3).sub(one.sub(w2))));
    c.push(fd_rem_nz.mul(w2).mul(x_word));
    c.push(fd_rem_nz.mul(x_word.mul(w3).sub(one.sub(w2))));
    // Linear sign-negation:
    //   if neg == 0 -> v2 == abs_val
    //   if neg == 1 -> v2 == (1 - w2) * 2^32 - abs_val
    //   combined: v2 - abs_val + neg * (2*abs_val - (1 - w2)*2^32) == 0 (degree 2!)
    let div_sign_eq = v2.sub(r_word).add(v3.mul(r_word.scale(F(2)).sub(one.sub(w2).mul(pow2_32))));
    let rem_sign_eq = v2.sub(x_word).add(w0.mul(x_word.scale(F(2)).sub(one.sub(w2).mul(pow2_32))));
    c.push(fd_div_nz.mul(div_sign_eq));
    c.push(fd.mul(sub00).mul(v0).mul(v2.sub(EF::from_base(F(0xFFFF_FFFF)))));
    c.push(fd_rem_nz.mul(rem_sign_eq));
    c.push(fd.mul(sub10).mul(v0).mul(v2.sub(a_word)));
    c.push(fd_s.mul(rd_nz).mul(new_rd.sub(v2)));

    // ==================== 8. Class 6: f_mem (LB, LH, LW, LBU, LHU, SB, SH, SW) ====================
    // a0..a3 = mem_old_word, b0..b3 = rs2_val (on store), r0..r3 = mem_new_word, x0..x3 = eff_addr
    // v0 = mem_word_addr, v1 = prev_ts_m, v2 = dtm_hi, v3 = carry_addr (bool)
    // w0 = bo0 (bool), w1 = bo1 (bool), w2 = load_sign (bool), w3 = byte_sel (degree-1 cache of selected byte!)
    // u0 = ea0_hi6, u1 = 4*ea0_hi6, u2 = 2*(u3 - 128*w2), u3 = loaded_msb_byte (all 4 in T_U8 via G14!)
    let fmem = ie.mul(f_mem);
    c.push(fmem.mul(bool_chk(v3)));
    c.push(fmem.mul(bool_chk(w0)));
    c.push(fmem.mul(bool_chk(w1)));
    c.push(fmem.mul(bool_chk(w2)));
    // Effective address: x_word + v3 * 2^32 == rs1_val + imm
    c.push(fmem.mul(x_word.add(v3.mul(pow2_32)).sub(rs1_val.add(imm))));
    // Word alignment & byte offset extraction:
    let byte_off = w0.add(w1.scale(F(2)));
    c.push(fmem.mul(u1.sub(u0.scale(F(4)))));
    c.push(fmem.mul(col[C_X0].sub(byte_off.add(u1))));
    c.push(fmem.mul(v0.add(byte_off).sub(x_word)));
    // Sign bit check on u3 (loaded_msb_byte): u2 == 2 * (u3 - 128 * w2)
    c.push(fmem.mul(u2.sub(u3.sub(w2.scale(F(128))).scale(F(2)))));

    // Sub-op selectors for Mem:
    // Loads have use_imm == 1 (sub 0..4); Stores have use_imm == 0 (sub 5:SB, 6:SH, 7:SW)!
    let is_store = one.sub(use_imm);
    let fm_lb  = fmem.mul(ns2).mul(sub00);
    let fm_lh  = fmem.mul(ns2).mul(sub01);
    let fm_lw  = fmem.mul(ns2).mul(sub10);
    let fm_lbu = fmem.mul(ns2).mul(sub11);
    let fm_lhu = fmem.mul(use_imm).mul(s2); // only load with s2==1! (deg 4)
    let fm_sb  = fmem.mul(is_store).mul(ns1); // only store with s1==0! (deg 4)
    let fm_sh  = fmem.mul(is_store).mul(ns0); // only store with s0==0! (deg 4)
    let fm_sw  = fmem.mul(is_store).mul(sub11);

    // Alignment constraints: LW/SW => bo0 == 0 && bo1 == 0; LH/LHU/SH => bo0 == 0
    c.push(fm_lw.add(fm_sw).mul(w0));
    c.push(fm_lw.add(fm_sw).mul(w1));
    c.push(fm_lh.add(fm_lhu).add(fm_sh).mul(w0));

    // On all Loads (use_imm == 1): mem_new_word == mem_old_word (r_word == a_word)
    c.push(fmem.mul(use_imm).mul(r_word.sub(a_word)));

    // Byte / halfword selection from a0..a3 via (bo0=w0, bo1=w1):
    let nw0 = one.sub(w0);
    let nw1 = one.sub(w1);
    let sel_b0 = nw0.mul(nw1);
    let sel_b1 = w0.mul(nw1);
    let sel_b2 = nw0.mul(w1);
    let sel_b3 = w0.mul(w1);
    let m0 = col[C_A0]; let m1 = col[C_A0 + 1]; let m2 = col[C_A0 + 2]; let m3 = col[C_A0 + 3];
    let byte_sel = sel_b0.mul(m0).add(sel_b1.mul(m1)).add(sel_b2.mul(m2)).add(sel_b3.mul(m3));
    let half_lo  = m0.add(m1.scale(F(256)));
    let half_hi  = m2.add(m3.scale(F(256)));
    let half_sel = nw1.mul(half_lo).add(w1.mul(half_hi));
    let half_msb = nw1.mul(m1).add(w1.mul(m3));

    // Cache byte_sel into w3 (deg 5) so LB/LBU stay <= deg 7!
    c.push(fmem.mul(w3.sub(byte_sel)));

    // Bind u3 (loaded_msb_byte) and new_rd for each Load:
    c.push(fm_lb.mul(u3.sub(w3)));
    c.push(fm_lb.mul(rd_nz).mul(new_rd.sub(w3.add(w2.scale(F(0xFFFF_FF00))))));
    c.push(fm_lbu.mul(rd_nz).mul(new_rd.sub(w3)));
    c.push(fm_lh.mul(u3.sub(half_msb)));
    // Since w0 == 0 on LH, w3 == low byte of half_sel and u3 == high byte of half_sel => half_sel == w3 + 256*u3 (deg 1!)
    c.push(fm_lh.mul(rd_nz).mul(new_rd.sub(w3.add(u3.scale(F(256))).add(w2.scale(F(0xFFFF_0000))))));
    c.push(fm_lhu.mul(rd_nz).mul(new_rd.sub(half_sel)));
    c.push(fm_lw.mul(rd_nz).mul(new_rd.sub(a_word)));

    // Store updates on r0..r3 (mem_new_word):
    let sb0 = col[C_B0]; let sb1 = col[C_B0 + 1];
    c.push(fm_sw.mul(r_word.sub(b_word)));
    // SB (deg 4 + 3 = 7!): replace byte at (bo0, bo1) with sb0, keep other 3 bytes from m0..m3
    c.push(fm_sb.mul(col[C_R0 + 0].sub(m0.add(sel_b0.mul(sb0.sub(m0))))));
    c.push(fm_sb.mul(col[C_R0 + 1].sub(m1.add(sel_b1.mul(sb0.sub(m1))))));
    c.push(fm_sb.mul(col[C_R0 + 2].sub(m2.add(sel_b2.mul(sb0.sub(m2))))));
    c.push(fm_sb.mul(col[C_R0 + 3].sub(m3.add(sel_b3.mul(sb0.sub(m3))))));
    // SH (deg 4 + 2 = 6!): replace halfword at bo1 with (sb0, sb1)
    c.push(fm_sh.mul(col[C_R0 + 0].sub(m0.add(nw1.mul(sb0.sub(m0))))));
    c.push(fm_sh.mul(col[C_R0 + 1].sub(m1.add(nw1.mul(sb1.sub(m1))))));
    c.push(fm_sh.mul(col[C_R0 + 2].sub(m2.add(w1.mul(sb0.sub(m2))))));
    c.push(fm_sh.mul(col[C_R0 + 3].sub(m3.add(w1.mul(sb1.sub(m3))))));
    // Multi-chunk RO `.rodata` write protection: every store MUST target `0x0002_xxxx` (RW RAM)!
    if chunk.is_some() {
        c.push(fmem.mul(is_store).mul(col[C_X0 + 3]));
        c.push(fmem.mul(is_store).mul(col[C_X0 + 2].sub(two)));
    }

    // ==================== 9. Class 7: f_sys (ECALL + FENCE) ====================
    // On ECALL (f_sys * ns0):
    //   u0, u1 = 2 bits of a7 = rs1_val (0=HALT, 1=READ_PUB, 2=READ_WIT, 3=WRITE_OUT);
    //   if use_p2: v0 = 1 iff a7 = 4 (SYSCALL_POSEIDON2_COMPRESS, u0=u1=0)
    //   u2 = is_read_pub (u0*(1-u1)), u3 = is_write_out (u0*u1)
    // On FENCE (f_sys * s0): u0 = u1 = u2 = u3 = 0 (and v0 = 0 when use_p2), new_rd == 0
    let fsys = ie.mul(f_sys);
    let fec = fsys.mul(ns0);
    let ffence = fsys.mul(s0);
    c.push(fsys.mul(bool_chk(u0)));
    c.push(fsys.mul(bool_chk(u1)));
    c.push(fsys.mul(u2.sub(ns0.mul(u0).mul(one.sub(u1)))));
    c.push(fsys.mul(u3.sub(ns0.mul(u0).mul(u1))));
    c.push(ffence.mul(u0));
    c.push(ffence.mul(u1));
    c.push(ffence.mul(new_rd));
    if use_p2 {
        c.push(fsys.mul(bool_chk(v0)));
        c.push(ffence.mul(v0));
        c.push(fec.mul(v0).mul(u0));
        c.push(fec.mul(v0).mul(u1));
        c.push(fec.mul(rs1_val.sub(u0.add(u1.scale(F(2))).add(v0.scale(F(4))))));
        let ec_halt = fec.mul(one.sub(u0)).mul(one.sub(u1)).mul(one.sub(v0));
        c.push(ec_halt.mul(old_rd.sub(EF::from_base(F(exit_code as u64)))));
        c.push(ec_halt.mul(new_rd.sub(old_rd)));
        let ec_p2 = fsys.mul(v0); // ffence * v0 == 0 guarantees s0 == 0!
        c.push(ec_p2.mul(new_rd.sub(old_rd)));
        c.push(ec_p2.mul(r_word.sub(old_rd)));
        c.push(ec_p2.mul(col[C_X0].scale(F(4)).sub(col[C_R0])));
        c.push(ec_p2.mul(col[C_X0 + 1].scale(F(4)).sub(col[C_B0])));
        c.push(ec_p2.mul(col[C_X0 + 2].add(col[C_R0 + 3]).sub(EF::from_base(F(254)))));
        c.push(ec_p2.mul(col[C_X0 + 3].add(col[C_B0 + 3]).sub(EF::from_base(F(254)))));
        if chunk.is_some() {
            // RO `.rodata` write protection on P2 syscall `out_ptr` (`b_word`): must be `0x0002_xxxx`!
            c.push(ec_p2.mul(col[C_B0 + 3]));
            c.push(ec_p2.mul(col[C_B0 + 2].sub(two)));
        }
    } else {
        // ECALL a7 decode: rs1_val == u0 + 2*u1
        c.push(fec.mul(rs1_val.sub(u0.add(u1.scale(F(2))))));
        // HALT (u0=0, u1=0): old_rd == exit_code, new_rd == old_rd
        let ec_halt = fec.mul(one.sub(u0)).mul(one.sub(u1));
        c.push(ec_halt.mul(old_rd.sub(EF::from_base(F(exit_code as u64)))));
        c.push(ec_halt.mul(new_rd.sub(old_rd)));
    }
    // WRITE_OUT (u0=1, u1=1): new_rd == old_rd
    c.push(fec.mul(u3).mul(new_rd.sub(old_rd)));
    if let Some(cb) = chunk {
        // WRITE_OUT uniqueness: allowed ONLY on the unique halting transition chunk (halted_in==0 && halted_out==1)!
        c.push(fec.mul(u3).mul(EF::from_base(F(cb.halted_in as u64))));
        c.push(fec.mul(u3).mul(one.sub(EF::from_base(F(cb.halted_out as u64)))));
    }
    // READ_WIT (u0=0, u1=1): new_rd == r_word (range-checked 32-bit private witness via r0..r3 in G10!)
    let ec_wit = fec.mul(one.sub(u0)).mul(u1);
    c.push(ec_wit.mul(new_rd.sub(r_word)));
    // READ_PUB (u0=1, u1=0): new_rd verified by TAG_PUB_IN lookup in G4!
    if forbid_trap {
        // Forbid Op::Trap (class=7, sub=2 -> s1=1) on any active execution row!
        c.push(fsys.mul(s1));
    }

    // ==================== 10. RAM Init/Final Slot Constraints ====================
    let ram_active = col[C_RAM_ACTIVE];
    let ram_addr = col[C_RAM_ADDR];
    // On ELF init rows (32 .. 32 + n_elf_init - 1): ram_active == 1, ram_addr == elf_init_addr
    c.push(pub_row.is_elf_init.mul(one.sub(ram_active)));
    c.push(pub_row.is_elf_init.mul(ram_addr.sub(pub_row.elf_init_addr)));
    // On extra RAM rows (32 + n_elf_init .. N_EXEC - 1): ram_active is boolean
    c.push(pub_row.is_extra_ram.mul(bool_chk(ram_active)));
    // Prefix monotonicity on ram_step rows: next_ram_active * (1 - ram_active) == 0
    c.push(pub_row.is_ram_step.mul(next_ram_active).mul(one.sub(ram_active)));

    // ==================== 11. In-Trace DM-GL16 Boot-Hash & P2 Perm Constraints ====================
    if use_boot_hash {
        let b_s0 = rc.b_s0;
        let dm_act = rc.dm_act;
        let dm_s0 = rc.dm_s0;
        let dm_s1 = rc.dm_s1;
        let dm_s2 = rc.dm_s2;
        let dm_s13 = dm_act.mul(rc.x0); // dm_s1 + dm_s3
        let dm_pr = dm_s1.add(dm_s2);
        let nx0 = one.sub(rc.x0);
        let nx1 = one.sub(rc.x1);

        // 11a. Initial sponge state on row 6,144 (eq_first_boot) — Critic 1 Fix #1:
        // Rate lanes S[0..11] == 0; Capacity lanes S[11..16] == [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]
        // (or fixed `[DOMAIN_ELF_META, CHUNK_PC_INIT, 0, 0, 1]` in chunk mode)!
        for j in 0..11 {
            c.push(rc.eq_first_boot.mul(col[j]));
        }
        c.push(rc.eq_first_boot.mul(col[11].sub(EF::from_base(DOMAIN_ELF_META))));
        if chunk.is_some() {
            c.push(rc.eq_first_boot.mul(col[12].sub(EF::from_base(F(CHUNK_PC_INIT as u64)))));
            c.push(rc.eq_first_boot.mul(col[13]));
            c.push(rc.eq_first_boot.mul(col[14]));
            c.push(rc.eq_first_boot.mul(col[15].sub(one)));
        } else {
            c.push(rc.eq_first_boot.mul(col[12].sub(EF::from_base(F(pc_init as u64)))));
            c.push(rc.eq_first_boot.mul(col[13].sub(EF::from_base(F(elf_max_addr as u64)))));
            c.push(rc.eq_first_boot.mul(col[14].sub(EF::from_base(F(n_elf_init as u64)))));
            c.push(rc.eq_first_boot.mul(col[15]));
        }

        // 11b. Sub-row 0 boolean flags + inactive m_rom == 0 guards (STRICTLY on b_s0!)
        c.push(b_s0.mul(bool_chk(col[32])));
        c.push(b_s0.mul(bool_chk(col[36])));
        c.push(b_s0.mul(bool_chk(col[40])));
        c.push(b_s0.mul(bool_chk(col[43])));
        c.push(b_s0.mul(one.sub(col[32])).mul(col[46]));
        c.push(b_s0.mul(one.sub(col[36])).mul(col[47]));
        if let Some(cb) = chunk {
            // RO `.rodata` immutability: fin_val == ro_val on all BOOT slots!
            c.push(b_s0.mul(col[48].sub(col[42])));
            c.push(b_s0.mul(col[50].sub(col[45])));
            // STATE_IN / STATE_OUT capacity initialization & regs[0]==0 & zero padding
            for j in 0..11 {
                c.push(rc.eq_first_state_in.mul(col[j]));
                c.push(rc.eq_first_state_out.mul(col[j]));
            }
            c.push(rc.eq_first_state_in.mul(col[11].sub(EF::from_base(DOMAIN_CONT_STATE))));
            c.push(rc.eq_first_state_in.mul(col[12].sub(EF::from_base(F(cb.pc_in as u64)))));
            c.push(rc.eq_first_state_in.mul(col[13].sub(EF::from_base(F(cb.halted_in as u64)))));
            c.push(rc.eq_first_state_in.mul(col[14].sub(EF::from_base(F(cb.exit_code_in as u64)))));
            c.push(rc.eq_first_state_in.mul(col[15]));
            c.push(rc.eq_first_state_in.mul(col[32])); // regs_in[0] == 0!

            c.push(rc.eq_first_state_out.mul(col[11].sub(EF::from_base(DOMAIN_CONT_STATE))));
            c.push(rc.eq_first_state_out.mul(col[12].sub(EF::from_base(F(cb.pc_out as u64)))));
            c.push(rc.eq_first_state_out.mul(col[13].sub(EF::from_base(F(cb.halted_out as u64)))));
            c.push(rc.eq_first_state_out.mul(col[14].sub(EF::from_base(F(cb.exit_code_out as u64)))));
            c.push(rc.eq_first_state_out.mul(col[15]));
            c.push(rc.eq_first_state_out.mul(col[32])); // regs_out[0] == 0!

            // Unused FR_A rate lanes on state_s0 must be 0 so only STATE_VAL_COLS[0..8] are absorbed
            for &zc in &[36usize, 40, 42, 43, 44, 45] {
                c.push(rc.state_s0.mul(col[zc]));
            }
            // STATE_IN timestamps col[48..56] == 0 (enables degree-1 `ts_j = col[48 + j]` in GKR!)
            for j in 0..8 {
                c.push(rc.state_in_s0.mul(col[48 + j]));
            }
        }

        if use_p2 {
            // On p2_s0: col[32] == DOMAIN_GUEST_P2, col[33..46] == 0, bool_chk(col[46]) == 0
            c.push(rc.p2_s0.mul(col[32].sub(EF::from_base(DOMAIN_GUEST_P2))));
            for j in 33..46 {
                c.push(rc.p2_s0.mul(col[j]));
            }
            c.push(rc.p2_s0.mul(bool_chk(col[46])));
        }

        // 11c. Shared PR13 chain (sub 1: PR0..12, sub 2: PR13..25):
        // On sub 2, copy T1[0..16] (cols 32..48) == S[0..16] (cols 0..16)
        for j in 0..T {
            c.push(dm_s2.mul(col[32 + j].sub(col[j])));
        }
        let mut pr_st: [EF; T] = std::array::from_fn(|j| col[32 + j]);
        for k in 0..13 {
            let rc_k = EF::from_base(RC_INT[k])
                .add(rc.x1.scale(RC_INT[13 + k].sub(RC_INT[k])));
            let y_k = col[48 + k];
            c.push(dm_pr.mul(y_k.sub(sbox7_ef(pr_st[0].add(rc_k)))));
            pr_st[0] = y_k;
            apply_mi_ef(&mut pr_st);
        }
        // On sub 1, nxt[0..16] == pr_st[0..16]
        for j in 0..T {
            c.push(dm_s1.mul(next_full[j].sub(pr_st[j])));
        }

        // 11d. Shared FR_A -> T0 (cols 16..32):
        let mut s0_in: [EF; T] = std::array::from_fn(|j| col[j]);
        let flags = col[32]
            .add(col[36].scale(F(2)))
            .add(col[40].scale(F(4)))
            .add(col[43].scale(F(8)));
        s0_in[0] = s0_in[0].add(flags);
        s0_in[1] = s0_in[1].add(col[33]);
        s0_in[2] = s0_in[2].add(col[34]);
        s0_in[3] = s0_in[3].add(col[35]);
        s0_in[4] = s0_in[4].add(col[37]);
        s0_in[5] = s0_in[5].add(col[38]);
        s0_in[6] = s0_in[6].add(col[39]);
        s0_in[7] = s0_in[7].add(col[41]);
        s0_in[8] = s0_in[8].add(col[42]);
        s0_in[9] = s0_in[9].add(col[44]);
        s0_in[10] = s0_in[10].add(col[45]);
        apply_me_ef(&mut s0_in);

        let mut t_a = [EF::ZERO; T];
        for j in 0..T {
            let u0 = sbox7_ef(s0_in[j].add(EF::from_base(RC_INIT[0][j])));
            let rc13 = EF::from_base(RC_INIT[2][j])
                .add(rc.x1.scale(RC_FINAL[2][j].sub(RC_INIT[2][j])));
            let u13 = sbox7_ef(col[j].add(rc13));
            let u2 = sbox7_ef(pr_st[j].add(EF::from_base(RC_FINAL[0][j])));
            t_a[j] = dm_s0.mul(u0).add(dm_s13.mul(u13)).add(dm_s2.mul(u2));
        }
        apply_me_ef(&mut t_a);
        for j in 0..T {
            c.push(dm_act.mul(col[16 + j]).sub(t_a[j]));
        }

        // 11e. Shared FR_B (from T0 cols 16..32) -> T1 (sub 1) / nxt / PROG_HASH_GL16 (row 8,191)
        let w00 = nx1.mul(nx0);
        let w01 = nx1.mul(rc.x0);
        let w10 = rc.x1.mul(nx0);
        let w11 = rc.x1.mul(rc.x0);
        let mut t_b = [EF::ZERO; T];
        for j in 0..T {
            let rc_b = w00
                .scale(RC_INIT[1][j])
                .add(w01.scale(RC_INIT[3][j]))
                .add(w10.scale(RC_FINAL[1][j]))
                .add(w11.scale(RC_FINAL[3][j]));
            t_b[j] = sbox7_ef(col[16 + j].add(rc_b));
        }
        apply_me_ef(&mut t_b);

        let eq_dm_end = if chunk.is_some() {
            rc.eq_last_boot.add(rc.eq_last_state_in).add(rc.eq_last_state_out)
        } else {
            rc.eq_last_boot
        };
        let dm_to_nxt = dm_act.sub(dm_s1).sub(eq_dm_end);
        let dm_no_last = dm_act.sub(eq_dm_end);
        if use_p2 {
            // CRITICAL #4 — 3-way split so p2_s3 writes ONLY cols 0..4 (S_perm[0..4]) into sub 4!
            let dm_to_nxt_hi = dm_to_nxt.sub(rc.p2_s3);
            let dm_act_no_p2s3 = dm_act.sub(rc.p2_s3);
            let dm_no_last_no_p2s3 = dm_no_last.sub(rc.p2_s3);
            for j in 0..T {
                let end_target = if j < 5 {
                    let mut et = rc.eq_last_boot.scale(prog_hash_gl16[j]);
                    if let Some(cb) = chunk {
                        et = et
                            .add(rc.eq_last_state_in.scale(cb.state_in_hash[j]))
                            .add(rc.eq_last_state_out.scale(cb.state_out_hash[j]));
                    }
                    et
                } else {
                    EF::ZERO
                };
                if j < 4 {
                    c.push(
                        dm_s1.mul(col[32 + j])
                            .add(dm_to_nxt.mul(next_full[j]))
                            .add(end_target)
                            .sub(dm_act.mul(t_b[j])),
                    );
                } else if j == 4 {
                    c.push(
                        dm_s1.mul(col[36])
                            .add(dm_to_nxt_hi.mul(next_full[4]))
                            .add(end_target)
                            .sub(dm_act_no_p2s3.mul(t_b[4])),
                    );
                } else {
                    c.push(
                        dm_s1.mul(col[32 + j])
                            .add(dm_to_nxt_hi.mul(next_full[j]))
                            .sub(dm_no_last_no_p2s3.mul(t_b[j])),
                    );
                }
            }

            // ==================== 12. P2 I/O Sub-Rows (sub = 4..7) ====================
            let is_p2_io = rc.is_p2_io;
            let is_p2_io_trans = rc.is_p2_io_trans;
            let is_active = col[11];
            let p2_io_act = is_p2_io.mul(is_active);
            let p2_io_trans_act = is_p2_io_trans.mul(is_active);
            let p2_io_0_act = rc.p2_io_0.mul(is_active);

            // Unconditional is_active booleanity & constancy across sub 4..7
            c.push(is_p2_io.mul(bool_chk(is_active)));
            c.push(is_p2_io_trans.mul(next_full[11].sub(is_active)));

            // Carry S_perm[0..4] & S_out[0..4] across sub 4..7
            for j in 0..8 {
                c.push(is_p2_io_trans.mul(next_full[j].sub(col[j])));
            }
            // Advance in_ptr (+16), out_ptr (+8), and carry ts_call when active
            c.push(p2_io_trans_act.mul(next_full[8].sub(col[8]).sub(EF::from_base(F(16)))));
            c.push(p2_io_trans_act.mul(next_full[9].sub(col[9]).sub(EF::from_base(F(8)))));
            c.push(p2_io_trans_act.mul(next_full[10].sub(col[10])));

            // Davies-Meyer feed-forward on p2_io_0 * is_active (sub 4 holds r_val[0..4] = inp[0..4] in col[12..16]!)
            c.push(p2_io_0_act.mul(
                col[4].sub(col[0].add(col[12]).add(EF::from_base(DOMAIN_GUEST_P2))),
            ));
            for k_dm in 1..4 {
                c.push(p2_io_0_act.mul(col[4 + k_dm].sub(col[k_dm].add(col[12 + k_dm]))));
            }

            // Select S_out[g] and enforce canonical < P decomposition into (a_word = lo_g, b_word = hi_g)
            let s_out_sel = w00
                .mul(col[4])
                .add(w01.mul(col[5]))
                .add(w10.mul(col[6]))
                .add(w11.mul(col[7]));
            let is_hi_max = col[24];
            let inv_hi = col[25];
            let hi_m_max = b_word.sub(EF::from_base(F(0xFFFF_FFFF)));
            c.push(p2_io_act.mul(bool_chk(is_hi_max)));
            c.push(p2_io_act.mul(is_hi_max).mul(hi_m_max));
            c.push(p2_io_act.mul(hi_m_max.mul(inv_hi).sub(one.sub(is_hi_max))));
            c.push(p2_io_act.mul(is_hi_max).mul(a_word));
            c.push(p2_io_act.mul(s_out_sel.sub(a_word.add(b_word.mul(pow2_32)))));

            // Stage 5 Critic Fix 1: 9 linear `is_blind_gkr` Pair A/B/C equality constraints (deg <= 2)
            // Strictly gated on `log_rows == 12` (`L0B_M19_ZK_P2`) so Stage 3B / 3B-P2 are 100% untouched!
            if rc.log_rows == 12 {
                let bg = rc.is_blind_gkr;
                // Pair A (TAG_ROM): col[37..40] == col[33..36]
                c.push(bg.mul(col[37].sub(col[33])));
                c.push(bg.mul(col[38].sub(col[34])));
                c.push(bg.mul(col[39].sub(col[35])));
                // Pair B (TAG_RAM): col[44,50,51] == col[9,22,20]
                c.push(bg.mul(col[44].sub(col[9])));
                c.push(bg.mul(col[50].sub(col[22])));
                c.push(bg.mul(col[51].sub(col[20])));
                // Pair C (TAG_RAM): col[47] == col[9] + 4, col[48] == col[21], col[23] == a_word
                c.push(bg.mul(col[47].sub(col[9].add(EF::from_base(F(4))))));
                c.push(bg.mul(col[48].sub(col[21])));
                c.push(bg.mul(col[23].sub(a_word)));
            }
        } else {
            for j in 0..T {
                if j < 5 {
                    c.push(
                        dm_s1.mul(col[32 + j])
                            .add(dm_to_nxt.mul(next_full[j]))
                            .add(rc.eq_last_boot.scale(prog_hash_gl16[j]))
                            .sub(dm_act.mul(t_b[j])),
                    );
                } else {
                    c.push(
                        dm_s1.mul(col[32 + j])
                            .add(dm_to_nxt.mul(next_full[j]))
                            .sub(dm_no_last.mul(t_b[j])),
                    );
                }
            }
        }
    }

    // Horner batch all constraints with alpha_air
    let mut acc = EF::ZERO;
    for &ci in c.iter().rev() {
        acc = acc.mul(alpha_air).add(ci);
    }
    acc
}

// ===================================================================== GKR-LogUp Leaf Evaluator

/// Combine 4 atomic fractions `sum_{k=0..3} n[k] / d[k]` into `(P, Q)`.
#[inline(always)]
fn combine4(n: [EF; 4], d: [EF; 4]) -> (EF, EF) {
    let d01 = d[0].mul(d[1]);
    let d23 = d[2].mul(d[3]);
    let p01 = n[0].mul(d[1]).add(n[1].mul(d[0]));
    let p23 = n[2].mul(d[3]).add(n[3].mul(d[2]));
    (p01.mul(d23).add(p23.mul(d01)), d01.mul(d23))
}

/// Evaluate all 16 GKR-LogUp leaf groups `(P[0..16], Q[0..16])` (legacy `L0a`/`L0b` `fp7` ROM mode).
pub fn eval_row_groups_ef(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
) -> ([EF; N_GROUPS], [EF; N_GROUPS]) {
    eval_row_groups_ef_with_mode(rc, col, next, pub_row, gamma, beta, false)
}

/// Evaluate all 16 GKR-LogUp leaf groups `(P[0..16], Q[0..16])` at any point `(rc, col, next, pub_row)`.
pub fn eval_row_groups_ef_with_mode(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    use_rt_elf: bool,
) -> ([EF; N_GROUPS], [EF; N_GROUPS]) {
    eval_row_groups_ef_full(rc, col, next, pub_row, gamma, beta, use_rt_elf, false, false)
}

/// Evaluate all 16 GKR-LogUp leaf groups `(P[0..16], Q[0..16])` supporting `use_rt_elf`, `use_boot_hash`, and `use_p2`.
/// Used identically for BOTH hypercube leaf construction (`build_gkr_leaves`) AND Zerocheck verification!
pub fn eval_row_groups_ef_full(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    use_rt_elf: bool,
    use_boot_hash: bool,
    use_p2: bool,
) -> ([EF; N_GROUPS], [EF; N_GROUPS]) {
    eval_row_groups_ef_ext(
        rc,
        col,
        next,
        pub_row,
        gamma,
        beta,
        use_rt_elf,
        use_boot_hash,
        use_p2,
        false,
    )
}

/// Evaluate all 16 GKR-LogUp leaf groups `(P[0..16], Q[0..16])` supporting `use_rt_elf`, `use_boot_hash`,
/// `use_p2`, and `use_chunk` (`L0B_CHUNK_P2`).
pub fn eval_row_groups_ef_ext(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    use_rt_elf: bool,
    use_boot_hash: bool,
    use_p2: bool,
    use_chunk: bool,
) -> ([EF; N_GROUPS], [EF; N_GROUPS]) {
    let one = EF::ONE;
    let mut gp = [EF::ONE; 7];
    for i in 1..7 {
        gp[i] = gp[i - 1].mul(gamma);
    }

    let ie = rc.is_exec;
    let halted = col[C_HALTED];
    let paused = if use_chunk { col[C_PAUSED] } else { EF::ZERO };
    let act = ie.mul(one.sub(halted).sub(paused));
    let neg_act = act.neg();

    let f_arith = col[C_F_ARITH];
    let f_ctrl = col[C_F_CTRL];
    let f_bit = col[C_F_BIT];
    let f_shift = col[C_F_SHIFT];
    let f_mul = col[C_F_MUL];
    let f_div = col[C_F_DIV];
    let f_mem = col[C_F_MEM];
    let sum_f7 = f_arith.add(f_ctrl).add(f_bit).add(f_shift).add(f_mul).add(f_div).add(f_mem);
    let f_sys = one.sub(halted).sub(paused).sub(sum_f7);

    // Packed control word for ROM lookup (degree 1!)
    let ctl = f_arith
        .add(f_ctrl.scale(F(2)))
        .add(f_bit.scale(F(4)))
        .add(f_shift.scale(F(8)))
        .add(f_mul.scale(F(16)))
        .add(f_div.scale(F(32)))
        .add(f_mem.scale(F(64)))
        .add(f_sys.scale(F(128)))
        .add(col[C_S0].scale(F(256)))
        .add(col[C_S1].scale(F(512)))
        .add(col[C_S2].scale(F(1024)))
        .add(col[C_USE_IMM].scale(F(2048)))
        .add(col[C_RD_NZ].scale(F(4096)));

    let clk = rc.row_val.add(one);
    let ts_base = clk.scale(F(4));
    let ts0 = ts_base;
    let ts1 = ts_base.add(one);
    let ts2 = ts_base.add(EF::from_base(F(2)));
    let ts3 = ts_base.add(EF::from_base(F(3)));

    let a_word = recon4(&col[C_A0..C_A0 + 4]);
    let b_word = recon4(&col[C_B0..C_B0 + 4]);
    let r_word = recon4(&col[C_R0..C_R0 + 4]);
    let rs2_val_eff = one.sub(col[C_USE_IMM]).mul(b_word);

    // Timestamp delta low bytes (degree 1!)
    let dt1_lo = ts0.sub(col[C_TS1]).sub(one).sub(col[C_DT1_HI].scale(F(256)));
    let dt2_lo = ts1.sub(col[C_TS2]).sub(one).sub(col[C_DT2_HI].scale(F(256)));
    let dtd_lo = ts2.sub(col[C_TSD]).sub(one).sub(col[C_DTD_HI].scale(F(256)));
    let dtm_lo = ts3.sub(col[C_V0 + 1]).sub(one).sub(col[C_V0 + 2].scale(F(256)));

    // Extra RAM step low byte (degree 1!)
    let ram_step_lo = next[3]
        .sub(col[C_RAM_ADDR])
        .scale(F(INV_4))
        .sub(one)
        .sub(col[C_RAM_STEP_HI].scale(F(256)));
    let ram_step_num = pub_row.is_ram_step.mul(next[2]).neg();

    let act_mem = ie.mul(f_mem);
    let act_bit = ie.mul(f_bit);
    let act_shift = ie.mul(f_shift);
    let act_u = ie.mul(f_shift.add(f_mul).add(f_div).add(f_mem)).neg();
    let act_a_msb = ie.mul(f_arith.add(f_ctrl).add(f_shift).add(f_mul).add(f_div)).neg();
    let act_b_msb = ie.mul(f_arith.add(f_ctrl).add(f_mul).add(f_div)).neg();

    let mut p_out = [EF::ZERO; N_GROUPS];
    let mut q_out = [EF::ZERO; N_GROUPS];

    let d_u8 = |v: EF| -> EF { beta.sub(fp2(TAG_U8, v, gp[1])) };

    // P2 helper terms (all ZERO / unused when !use_p2)
    let x12 = rc.x12;
    let nx12 = one.sub(x12);
    let x12_nx2 = x12.mul(one.sub(rc.x2));
    let x12_x2 = x12.mul(rc.x2);
    let p2_io_act = if use_p2 { rc.is_p2_io.mul(col[11]) } else { EF::ZERO };
    let p2_io_0_act = if use_p2 { rc.p2_io_0.mul(col[11]) } else { EF::ZERO };
    let p2_s0_act = if use_p2 { rc.p2_s0.mul(col[46]) } else { EF::ZERO };
    let ec_p2 = if use_p2 { ie.mul(f_sys).mul(col[C_V0]) } else { EF::ZERO };
    let ts_call_io = col[10];
    let ts_r_io = ts_call_io.add(one);
    let ts_w_io = ts_call_io.add(EF::from_base(F(2)));
    let r_dt_lo: [EF; 4] = std::array::from_fn(|j| {
        ts_call_io.sub(col[16 + j]).sub(col[C_X0 + j].scale(F(256)))
    });
    let w_dt_lo: [EF; 2] = std::array::from_fn(|j| {
        ts_r_io.sub(col[20 + j]).sub(col[C_U0 + j].scale(F(256)))
    });
    let mux12 = |v_exec: EF, v_p2: EF| -> EF { v_exec.add(x12.mul(v_p2.sub(v_exec))) };

    // Multi-chunk `STATE_IN`/`STATE_OUT` degree-1 `TAG_REG`/`TAG_RAM` emissions (`use_chunk == true`):
    //   addr_j = (1 - is_reg_blk)*(0x0002_0000 - 128) + 128*blk_hi + (32 - 24*is_reg_blk)*blk_lo + (4 - 3*is_reg_blk)*j
    //   ts_j   = col[48 + j] (enforced == 0 on state_in_s0 in AIR -> individual deg <= 1 in EVERY x_b!)
    let state_num = if use_chunk { rc.state_in_s0.sub(rc.state_out_s0) } else { EF::ZERO };
    let d_state: [EF; 8] = if use_chunk {
        let om_reg = one.sub(rc.is_reg_blk);
        let tag_st = EF::from_base(F(TAG_RAM))
            .add(rc.is_reg_blk.scale(F(TAG_REG).sub(F(TAG_RAM))));
        let base_addr = om_reg
            .scale(F((CHUNK_RW_BASE - 128) as u64))
            .add(rc.blk_hi.scale(F(128)))
            .add(rc.blk_lo.mul(EF::from_base(F(32)).sub(rc.is_reg_blk.scale(F(24)))));
        let step_addr = EF::from_base(F(4)).sub(rc.is_reg_blk.scale(F(3)));
        std::array::from_fn(|j| {
            let addr_j = base_addr.add(step_addr.scale(F(j as u64)));
            let fp = tag_st
                .add(gp[1].mul(addr_j))
                .add(gp[2].mul(col[STATE_VAL_COLS[j]]))
                .add(gp[3].mul(col[48 + j]));
            beta.sub(fp)
        })
    } else {
        [EF::ONE; 8]
    };

    // Stage 5 4-Quadrant B2 Blinding (`L0B_M19_ZK_P2`: `use_boot_hash && use_p2`, zero on all other profiles!)
    let blind_4q = if use_boot_hash && use_p2 { rc.is_blind_gkr } else { EF::ZERO };
    let is_boot_or_blind = if use_boot_hash && use_p2 { rc.is_boot.add(rc.is_blind) } else { rc.is_boot };
    let not_boot_or_blind = one.sub(is_boot_or_blind);

    // G0: ROM fetch + ROM supply (+ Pair A Q0 `+is_blind_gkr`) + Reg P1 read/write
    let rom_fetch_denom = if use_rt_elf || use_boot_hash {
        let ctl_reg = ctl
            .add(col[C_RD].scale(F(1u64 << 13)))
            .add(col[C_RS1].scale(F(1u64 << 18)))
            .add(col[C_RS2].scale(F(1u64 << 23)));
        beta.sub(fp4(TAG_ROM, col[C_PC], ctl_reg, col[C_IMM], gp[1], gp[2], gp[3]))
    } else {
        beta.sub(fp7(TAG_ROM, col[C_PC], ctl, col[C_RD], col[C_RS1], col[C_RS2], col[C_IMM], &gp))
    };
    let (rom0_sup_num, rom0_sup_den) = if use_boot_hash {
        (
            rc.b_s0.mul(col[46]).add(blind_4q),
            beta.sub(fp4(TAG_ROM, col[33], col[34], col[35], gp[1], gp[2], gp[3])),
        )
    } else {
        (pub_row.rom_active.mul(col[C_M_ROM]), beta.sub(pub_row.rom_fp))
    };
    (p_out[0], q_out[0]) = combine4(
        [neg_act, rom0_sup_num, neg_act, act],
        [
            rom_fetch_denom,
            rom0_sup_den,
            beta.sub(fp4(TAG_REG, col[C_RS1], col[C_RS1_VAL], col[C_TS1], gp[1], gp[2], gp[3])),
            beta.sub(fp4(TAG_REG, col[C_RS1], col[C_RS1_VAL], ts0, gp[1], gp[2], gp[3])),
        ],
    );

    // G1: Reg P2 read + Reg P3 read/write + RAM read (+ Pair C Q0 `+is_blind_gkr`, or chunk `d_state[6]`)
    let g1_d3_ram = beta.sub(fp4(TAG_RAM, col[C_V0], a_word, col[C_V0 + 1], gp[1], gp[2], gp[3]));
    let (g1_n3, g1_d3) = if use_chunk {
        (act_mem.neg().add(state_num), mux12(g1_d3_ram, d_state[6]))
    } else {
        (act_mem.neg().add(blind_4q), g1_d3_ram)
    };
    (p_out[1], q_out[1]) = combine4(
        [neg_act, neg_act, act, g1_n3],
        [
            beta.sub(fp4(TAG_REG, col[C_RS2], rs2_val_eff, col[C_TS2], gp[1], gp[2], gp[3])),
            beta.sub(fp4(TAG_REG, col[C_RD], col[C_OLD_RD], col[C_TSD], gp[1], gp[2], gp[3])),
            beta.sub(fp4(TAG_REG, col[C_RD], col[C_NEW_RD], ts2, gp[1], gp[2], gp[3])),
            g1_d3,
        ],
    );

    // G2: Reg P2 write + RAM write + Reg Init/Final (OR chunk `d_state[0..2]` UNMUXED!)
    if use_chunk {
        (p_out[2], q_out[2]) = combine4(
            [act, act_mem, state_num, state_num],
            [
                beta.sub(fp4(TAG_REG, col[C_RS2], rs2_val_eff, ts1, gp[1], gp[2], gp[3])),
                beta.sub(fp4(TAG_RAM, col[C_V0], r_word, ts3, gp[1], gp[2], gp[3])),
                d_state[0],
                d_state[1],
            ],
        );
    } else {
        (p_out[2], q_out[2]) = combine4(
            [act, act_mem, rc.is_lo32, rc.is_lo32.neg()],
            [
                beta.sub(fp4(TAG_REG, col[C_RS2], rs2_val_eff, ts1, gp[1], gp[2], gp[3])),
                beta.sub(fp4(TAG_RAM, col[C_V0], r_word, ts3, gp[1], gp[2], gp[3])),
                beta.sub(fp4(TAG_REG, rc.row_val, EF::ZERO, EF::ZERO, gp[1], gp[2], gp[3])),
                beta.sub(fp4(TAG_REG, rc.row_val, col[C_FIN_VAL], col[C_FIN_TS], gp[1], gp[2], gp[3])),
            ],
        );
    }

    // G3: RAM Init + RAM Final (OR chunk `d_state[2..4]` UNMUXED!) + P2_CALL / Blind + T_SHAMT lookup
    let ram_slot_num = if use_boot_hash {
        pub_row.is_extra_ram.mul(col[C_RAM_ACTIVE])
    } else {
        rc.is_ge32_exec.mul(col[C_RAM_ACTIVE])
    };
    let blind_num = rc.is_blind_gkr;
    let (g3_n2, g3_d2) = if use_p2 {
        let d_exec = beta.sub(fp4(TAG_P2_CALL, col[C_OLD_RD], b_word, ts0, gp[1], gp[2], gp[3]));
        let d_p2 = beta.sub(fp4(TAG_P2_CALL, col[8], col[9], col[10], gp[1], gp[2], gp[3]));
        (ec_p2.sub(p2_io_0_act), mux12(d_exec, d_p2))
    } else {
        (
            blind_num,
            beta.sub(fp4(TAG_BLIND, col[C_A0], col[C_A0 + 1], col[C_A0 + 2], gp[1], gp[2], gp[3])),
        )
    };
    if use_chunk {
        (p_out[3], q_out[3]) = combine4(
            [state_num, state_num, g3_n2, act_shift.neg()],
            [
                d_state[2],
                d_state[3],
                g3_d2,
                beta.sub(fp3(TAG_SHAMT, col[C_B0], col[C_V0], gp[1], gp[2])),
            ],
        );
    } else {
        (p_out[3], q_out[3]) = combine4(
            [ram_slot_num, ram_slot_num.neg(), g3_n2, act_shift.neg()],
            [
                beta.sub(fp4(TAG_RAM, col[C_RAM_ADDR], pub_row.ram_init_val, EF::ZERO, gp[1], gp[2], gp[3])),
                beta.sub(fp4(TAG_RAM, col[C_RAM_ADDR], col[C_FIN_VAL], col[C_FIN_TS], gp[1], gp[2], gp[3])),
                g3_d2,
                beta.sub(fp3(TAG_SHAMT, col[C_B0], col[C_V0], gp[1], gp[2])),
            ],
        );
    }

    // G4: PUB_IN exec/supply + PUB_OUT exec/drain
    let ec_read_pub = ie.mul(f_sys).mul(col[C_U0 + 2]);
    let ec_write_out = ie.mul(f_sys).mul(col[C_U0 + 3]);
    (p_out[4], q_out[4]) = combine4(
        [
            ec_read_pub.neg(),
            pub_row.pub_in_active.mul(col[C_RAM_ACTIVE]), // col 60 = m_pub_in on row < 32
            ec_write_out,
            pub_row.pub_out_active.neg(),
        ],
        [
            beta.sub(fp3(TAG_PUB_IN, col[C_OLD_RD], col[C_NEW_RD], gp[1], gp[2])),
            beta.sub(pub_row.pub_in_fp),
            beta.sub(fp3(TAG_PUB_OUT, col[C_OLD_RD], b_word, gp[1], gp[2])),
            beta.sub(pub_row.pub_out_fp),
        ],
    );

    // G5: T_U8 supply + T_XOR4 supply + T_SHAMT supply + dt1_lo (or chunk `d_state[7]`)
    let (g5_n3, g5_d3) = if use_chunk {
        (neg_act.add(state_num), mux12(d_u8(dt1_lo), d_state[7]))
    } else {
        (neg_act, d_u8(dt1_lo))
    };
    (p_out[5], q_out[5]) = combine4(
        [
            rc.is_lo256.mul(col[C_M_U8]),
            rc.is_lo256.mul(col[C_M_XOR4]),
            rc.is_lo256.mul(col[C_M_SHAMT]),
            g5_n3,
        ],
        [
            beta.sub(fp2(TAG_U8, rc.row_val, gp[1])),
            beta.sub(fp4(TAG_XOR4, rc.a4_val, rc.b4_val, rc.xor4_val, gp[1], gp[2], gp[3])),
            beta.sub(fp3(TAG_SHAMT, rc.row_val, rc.pow2_sh_val, gp[1], gp[2])),
            g5_d3,
        ],
    );

    // G6..G10: on use_boot_hash, slot 0 is muxed with boot ROM1 / Init0 / Init1 supply & finalization!
    // Stage 5 Pair A (`Q0 <-> Q1`): G6[0] emits `-is_blind_gkr` and uses `is_boot_or_blind` denom mux!
    let not_boot = one.sub(rc.is_boot);
    let (g6_n0, g6_d0) = if use_boot_hash {
        let d_boot = beta.sub(fp4(TAG_ROM, col[37], col[38], col[39], gp[1], gp[2], gp[3]));
        (
            neg_act.add(rc.b_s0.mul(col[47])).sub(blind_4q),
            not_boot_or_blind.mul(d_u8(col[C_DT1_HI])).add(is_boot_or_blind.mul(d_boot)),
        )
    } else {
        (neg_act, d_u8(col[C_DT1_HI]))
    };
    if use_p2 {
        let neg_act_p2 = neg_act.sub(p2_io_act);
        (p_out[6], q_out[6]) = combine4(
            [g6_n0, neg_act_p2, neg_act_p2, neg_act_p2],
            [
                g6_d0,
                d_u8(mux12(dt2_lo, r_dt_lo[0])),
                d_u8(mux12(col[C_DT2_HI], r_dt_lo[1])),
                d_u8(mux12(dtd_lo, r_dt_lo[2])),
            ],
        );
    } else {
        (p_out[6], q_out[6]) = combine4(
            [g6_n0, neg_act, neg_act, neg_act],
            [g6_d0, d_u8(dt2_lo), d_u8(col[C_DT2_HI]), d_u8(dtd_lo)],
        );
    }

    // G7: dtd_hi (+ boot Init0 RAM init), dtm_lo, dtm_hi, ram_step_lo (+ P2 r_dt_lo[3], w_dt_lo[0..2])
    let (g7_n0, g7_d0) = if use_boot_hash {
        let d_boot = beta.sub(fp4(TAG_RAM, col[41], col[42], EF::ZERO, gp[1], gp[2], gp[3]));
        (
            neg_act.add(rc.b_s0.mul(col[40])),
            not_boot.mul(d_u8(col[C_DTD_HI])).add(rc.is_boot.mul(d_boot)),
        )
    } else {
        (neg_act, d_u8(col[C_DTD_HI]))
    };
    if use_p2 {
        let neg_mem_p2 = act_mem.neg().sub(p2_io_act);
        (p_out[7], q_out[7]) = combine4(
            [g7_n0, neg_mem_p2, neg_mem_p2, ram_step_num.sub(p2_io_act)],
            [
                g7_d0,
                d_u8(mux12(dtm_lo, r_dt_lo[3])),
                d_u8(mux12(col[C_V0 + 2], w_dt_lo[0])),
                d_u8(mux12(ram_step_lo, w_dt_lo[1])),
            ],
        );
    } else {
        (p_out[7], q_out[7]) = combine4(
            [g7_n0, act_mem.neg(), act_mem.neg(), ram_step_num],
            [g7_d0, d_u8(dtm_lo), d_u8(col[C_V0 + 2]), d_u8(ram_step_lo)],
        );
    }

    // G8..G11: a0..a3 (+ boot Init0 RAM final), b0..b3 (+ boot Init1 RAM init), r0..r3 (+ boot Init1 RAM final), x0..x3 in T_U8
    let (g8_n0, g8_d0) = if use_boot_hash {
        let d_boot = beta.sub(fp4(TAG_RAM, col[41], col[48], col[49], gp[1], gp[2], gp[3]));
        (
            neg_act.sub(rc.b_s0.mul(col[40])),
            not_boot.mul(d_u8(col[C_A0])).add(rc.is_boot.mul(d_boot)),
        )
    } else {
        (neg_act, d_u8(col[C_A0]))
    };
    let neg_act_lo = if use_p2 { neg_act.sub(p2_io_act) } else { neg_act };
    (p_out[8], q_out[8]) = combine4(
        [if use_p2 { g8_n0.sub(p2_io_act) } else { g8_n0 }, neg_act_lo, neg_act_lo, neg_act_lo],
        [g8_d0, d_u8(col[C_A0 + 1]), d_u8(col[C_A0 + 2]), d_u8(col[C_A0 + 3])],
    );
    let (g9_n0, g9_d0) = if use_boot_hash {
        let d_boot = beta.sub(fp4(TAG_RAM, col[44], col[45], EF::ZERO, gp[1], gp[2], gp[3]));
        (
            neg_act.add(rc.b_s0.mul(col[43])),
            not_boot.mul(d_u8(col[C_B0])).add(rc.is_boot.mul(d_boot)),
        )
    } else {
        (neg_act, d_u8(col[C_B0]))
    };
    (p_out[9], q_out[9]) = combine4(
        [if use_p2 { g9_n0.sub(p2_io_act) } else { g9_n0 }, neg_act_lo, neg_act_lo, neg_act_lo],
        [g9_d0, d_u8(col[C_B0 + 1]), d_u8(col[C_B0 + 2]), d_u8(col[C_B0 + 3])],
    );
    // Stage 5 Pair B (`Q2 <-> Q3`): G10[0] emits `+is_blind_gkr` and uses `is_boot_or_blind` denom mux!
    let (g10_n0, g10_d0) = if use_boot_hash {
        let d_boot = beta.sub(fp4(TAG_RAM, col[44], col[50], col[51], gp[1], gp[2], gp[3]));
        (
            neg_act.sub(rc.b_s0.mul(col[43])).add(blind_4q),
            not_boot_or_blind.mul(d_u8(col[C_R0])).add(is_boot_or_blind.mul(d_boot)),
        )
    } else {
        (neg_act, d_u8(col[C_R0]))
    };
    if use_chunk {
        let g10_n12 = neg_act.add(state_num);
        (p_out[10], q_out[10]) = combine4(
            [g10_n0, g10_n12, g10_n12, neg_act],
            [
                g10_d0,
                mux12(d_u8(col[C_R0 + 1]), d_state[4]),
                mux12(d_u8(col[C_R0 + 2]), d_state[5]),
                d_u8(col[C_R0 + 3]),
            ],
        );
    } else {
        (p_out[10], q_out[10]) = combine4(
            [g10_n0, neg_act, neg_act, neg_act],
            [g10_d0, d_u8(col[C_R0 + 1]), d_u8(col[C_R0 + 2]), d_u8(col[C_R0 + 3])],
        );
    }
    (p_out[11], q_out[11]) = combine4(
        [neg_act_lo, neg_act_lo, neg_act_lo, neg_act_lo],
        [d_u8(col[C_X0]), d_u8(col[C_X0 + 1]), d_u8(col[C_X0 + 2]), d_u8(col[C_X0 + 3])],
    );

    // G12: T_XOR4 low nibbles 0..3 (+ P2 p2_s0 TAG_P2_IN k=0..3 + is_p2_io TAG_RAM 4 read consumes)
    let nb = act_bit.neg();
    let d12_exec = [
        beta.sub(fp4(TAG_XOR4, col[C_U0 + 0], col[C_V0 + 0], col[C_W0 + 0], gp[1], gp[2], gp[3])),
        beta.sub(fp4(TAG_XOR4, col[C_U0 + 1], col[C_V0 + 1], col[C_W0 + 1], gp[1], gp[2], gp[3])),
        beta.sub(fp4(TAG_XOR4, col[C_U0 + 2], col[C_V0 + 2], col[C_W0 + 2], gp[1], gp[2], gp[3])),
        beta.sub(fp4(TAG_XOR4, col[C_U0 + 3], col[C_V0 + 3], col[C_W0 + 3], gp[1], gp[2], gp[3])),
    ];
    if use_p2 {
        let n12 = nb.add(p2_s0_act).sub(p2_io_act);
        let d12: [EF; 4] = std::array::from_fn(|j| {
            let d_s0 = beta.sub(fp4(
                TAG_P2_IN,
                rc.block_base.add(EF::from_base(F(j as u64))),
                col[2 * j],
                col[2 * j + 1],
                gp[1], gp[2], gp[3],
            ));
            let d_io = beta.sub(fp4(
                TAG_RAM,
                col[8].add(EF::from_base(F((4 * j) as u64))),
                col[12 + j],
                col[16 + j],
                gp[1], gp[2], gp[3],
            ));
            nx12.mul(d12_exec[j]).add(x12_nx2.mul(d_s0)).add(x12_x2.mul(d_io))
        });
        (p_out[12], q_out[12]) = combine4([n12; 4], d12);
    } else {
        (p_out[12], q_out[12]) = combine4([nb, nb, nb, nb], d12_exec);
    }

    // G13: T_XOR4 high nibbles 0..3 (+ P2 p2_s0 TAG_P2_IN k=4..7 + is_p2_io TAG_RAM 4 read produces)
    let inv16 = F(INV_16);
    let d13_exec: [EF; 4] = std::array::from_fn(|j| {
        beta.sub(fp4(
            TAG_XOR4,
            col[C_A0 + j].sub(col[C_U0 + j]).scale(inv16),
            col[C_B0 + j].sub(col[C_V0 + j]).scale(inv16),
            col[C_X0 + j].sub(col[C_W0 + j]).scale(inv16),
            gp[1], gp[2], gp[3],
        ))
    });
    if use_p2 {
        let n13 = nb.add(p2_s0_act).add(p2_io_act);
        let d13: [EF; 4] = std::array::from_fn(|j| {
            let d_s0 = beta.sub(fp4(
                TAG_P2_IN,
                rc.block_base.add(EF::from_base(F((4 + j) as u64))),
                col[8 + 2 * j],
                col[9 + 2 * j],
                gp[1], gp[2], gp[3],
            ));
            let d_io = beta.sub(fp4(
                TAG_RAM,
                col[8].add(EF::from_base(F((4 * j) as u64))),
                col[12 + j],
                ts_r_io,
                gp[1], gp[2], gp[3],
            ));
            nx12.mul(d13_exec[j]).add(x12_nx2.mul(d_s0)).add(x12_x2.mul(d_io))
        });
        (p_out[13], q_out[13]) = combine4([n13; 4], d13);
    } else {
        (p_out[13], q_out[13]) = combine4([nb, nb, nb, nb], d13_exec);
    }

    // G14: u0..u3 in T_U8 (+ P2 w_dt_hi[0..2] on slots 0..1, TAG_P2_IN 2 consumes on slots 2..3)
    if use_p2 {
        let n14 = act_u.sub(p2_io_act);
        let d14_2_p2 = beta.sub(fp4(TAG_P2_IN, rc.io_pair_base, col[12], col[13], gp[1], gp[2], gp[3]));
        let d14_3_p2 = beta.sub(fp4(
            TAG_P2_IN,
            rc.io_pair_base.add(one),
            col[14],
            col[15],
            gp[1], gp[2], gp[3],
        ));
        (p_out[14], q_out[14]) = combine4(
            [n14; 4],
            [
                d_u8(col[C_U0]),
                d_u8(col[C_U0 + 1]),
                mux12(d_u8(col[C_U0 + 2]), d14_2_p2),
                mux12(d_u8(col[C_U0 + 3]), d14_3_p2),
            ],
        );
    } else {
        (p_out[14], q_out[14]) = combine4(
            [act_u, act_u, act_u, act_u],
            [d_u8(col[C_U0]), d_u8(col[C_U0 + 1]), d_u8(col[C_U0 + 2]), d_u8(col[C_U0 + 3])],
        );
    }

    // G15: ram_step_hi + a_msb_lo7 + b_msb_lo7 + Right-Half B2 GKR Blind (-1/d_B)
    //      (on use_p2: TAG_RAM 2 write consumes on slots 0..1 + 2 write produces on slots 2..3!)
    let a_lo7_x2 = col[C_A0 + 3].sub(col[C_W0].scale(F(128))).scale(F(2));
    let b_lo7_x2 = col[C_B0 + 3].sub(col[C_W0 + 1].scale(F(128))).scale(F(2));
    if use_p2 {
        let out_p4 = col[9].add(EF::from_base(F(4)));
        let d_wc0 = beta.sub(fp4(TAG_RAM, col[9], col[22], col[20], gp[1], gp[2], gp[3]));
        let d_wc1 = beta.sub(fp4(TAG_RAM, out_p4, col[23], col[21], gp[1], gp[2], gp[3]));
        let d_wp0 = beta.sub(fp4(TAG_RAM, col[9], a_word, ts_w_io, gp[1], gp[2], gp[3]));
        let d_wp1 = beta.sub(fp4(TAG_RAM, out_p4, b_word, ts_w_io, gp[1], gp[2], gp[3]));
        // Stage 5 Pair B (`G15[0] -= is_blind_gkr`) & Pair C (`G15[1] -= is_blind_gkr`)
        (p_out[15], q_out[15]) = combine4(
            [
                ram_step_num.sub(p2_io_act).sub(blind_4q),
                act_a_msb.sub(p2_io_act).sub(blind_4q),
                act_b_msb.add(p2_io_act),
                p2_io_act,
            ],
            [
                mux12(d_u8(col[C_RAM_STEP_HI]), d_wc0),
                mux12(d_u8(a_lo7_x2), d_wc1),
                mux12(d_u8(b_lo7_x2), d_wp0),
                d_wp1,
            ],
        );
    } else {
        (p_out[15], q_out[15]) = combine4(
            [ram_step_num, act_a_msb, act_b_msb, blind_num.neg()],
            [
                d_u8(col[C_RAM_STEP_HI]),
                d_u8(a_lo7_x2),
                d_u8(b_lo7_x2),
                beta.sub(fp4(TAG_BLIND, col[C_B0], col[C_B0 + 1], col[C_B0 + 2], gp[1], gp[2], gp[3])),
            ],
        );
    }

    (p_out, q_out)
}

/// Evaluate combined GKR leaf polynomial `sum_g eq(r_group, g) * (P_g + lambda_lu * Q_g)` (legacy mode).
pub fn eval_rv32im_leaf_combined(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    r_group: &[EF; LOG_GROUPS],
    lambda_lu: EF,
) -> EF {
    eval_rv32im_leaf_combined_with_mode(rc, col, next, pub_row, gamma, beta, r_group, lambda_lu, false)
}

/// Evaluate combined GKR leaf polynomial `sum_g eq(r_group, g) * (P_g + lambda_lu * Q_g)` at a point.
pub fn eval_rv32im_leaf_combined_with_mode(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    r_group: &[EF; LOG_GROUPS],
    lambda_lu: EF,
    use_rt_elf: bool,
) -> EF {
    eval_rv32im_leaf_combined_full(rc, col, next, pub_row, gamma, beta, r_group, lambda_lu, use_rt_elf, false, false)
}

/// Evaluate combined GKR leaf polynomial supporting `use_rt_elf`, `use_boot_hash`, and `use_p2`.
pub fn eval_rv32im_leaf_combined_full(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    r_group: &[EF; LOG_GROUPS],
    lambda_lu: EF,
    use_rt_elf: bool,
    use_boot_hash: bool,
    use_p2: bool,
) -> EF {
    eval_rv32im_leaf_combined_ext(
        rc,
        col,
        next,
        pub_row,
        gamma,
        beta,
        r_group,
        lambda_lu,
        use_rt_elf,
        use_boot_hash,
        use_p2,
        false,
    )
}

/// Evaluate combined GKR leaf polynomial supporting `use_rt_elf`, `use_boot_hash`, `use_p2`, and `use_chunk`.
pub fn eval_rv32im_leaf_combined_ext(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_row: &PubRowEval,
    gamma: EF,
    beta: EF,
    r_group: &[EF; LOG_GROUPS],
    lambda_lu: EF,
    use_rt_elf: bool,
    use_boot_hash: bool,
    use_p2: bool,
    use_chunk: bool,
) -> EF {
    let (ps, qs) = eval_row_groups_ef_ext(
        rc,
        col,
        next,
        pub_row,
        gamma,
        beta,
        use_rt_elf,
        use_boot_hash,
        use_p2,
        use_chunk,
    );
    let eq_g = build_eq_table(r_group);
    let mut acc = EF::ZERO;
    for g in 0..N_GROUPS {
        acc = acc.add(eq_g[g].mul(ps[g].add(lambda_lu.mul(qs[g]))));
    }
    acc
}

/// Build `N_ROWS * 16` GKR leaf arrays `(p_leaves, q_leaves)` with **`leaf_idx = (g << log_rows) | r`**!
/// Putting `group` in the 4 MSBs makes GKR4 Layer 0 split on `group_bit[3]` (`groups 0..7` vs `groups 8..15`),
/// so BOTH Layer-0 halves include all blinding rows `N_EXEC..N_ROWS` and cross-half `TAG_BLIND` pairs (G3 vs G15)!
pub fn build_gkr_leaves(
    trace: &[[F; N_COLS]],
    pub_tabs: &PublicRowTables,
    profile: Rv32Profile,
    gamma: EF,
    beta: EF,
) -> (Vec<EF>, Vec<EF>) {
    let n_rows = profile.n_rows();
    let l = profile.log_rows;
    assert_eq!(trace.len(), n_rows);
    let total = n_rows * N_GROUPS;

    let eval_row = |r: usize| -> ([EF; N_GROUPS], [EF; N_GROUPS]) {
        let mut xb = vec![EF::ZERO; l];
        for b in 0..l {
            if (r >> b) & 1 == 1 {
                xb[b] = EF::ONE;
            }
        }
        let rc = eval_row_coords_ext(&xb, profile.use_boot_hash, profile.use_p2, profile.use_chunk);
        let mut col_ef = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col_ef[c] = EF::from_base(trace[r][c]);
        }
        let nr = shift_row(r, n_rows);
        let next_ef = [
            EF::from_base(trace[nr][NEXT_COLS[0]]),
            EF::from_base(trace[nr][NEXT_COLS[1]]),
            EF::from_base(trace[nr][NEXT_COLS[2]]),
            EF::from_base(trace[nr][NEXT_COLS[3]]),
        ];
        let pr = pub_tabs.at_row(r);
        eval_row_groups_ef_ext(
            &rc,
            &col_ef,
            &next_ef,
            &pr,
            gamma,
            beta,
            profile.use_rt_elf,
            profile.use_boot_hash,
            profile.use_p2,
            profile.use_chunk,
        )
    };

    let row_results: Vec<([EF; N_GROUPS], [EF; N_GROUPS])> = if n_rows >= 1024 {
        let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
        let chunk = (n_rows + n_threads - 1) / n_threads;
        std::thread::scope(|s| {
            let mut hs = Vec::new();
            for t in 0..n_threads {
                let start = t * chunk;
                let end = (start + chunk).min(n_rows);
                if start >= end {
                    continue;
                }
                let er = &eval_row;
                hs.push(s.spawn(move || (start..end).map(|r| er(r)).collect::<Vec<_>>()));
            }
            let mut all = Vec::with_capacity(n_rows);
            for h in hs {
                all.extend(h.join().unwrap());
            }
            all
        })
    } else {
        (0..n_rows).map(eval_row).collect()
    };

    let mut p_leaves = vec![EF::ZERO; total];
    let mut q_leaves = vec![EF::ZERO; total];
    for (r, (ps, qs)) in row_results.into_iter().enumerate() {
        for g in 0..N_GROUPS {
            let idx = (g << l) | r;
            p_leaves[idx] = ps[g];
            q_leaves[idx] = qs[g];
        }
    }
    (p_leaves, q_leaves)
}

// ===================================================================== Trace Builder

#[inline(always)]
fn set_bytes(row: &mut [F; N_COLS], base: usize, val: u32) {
    let b = val.to_le_bytes();
    for i in 0..4 {
        row[base + i] = F(b[i] as u64);
    }
}

/// Build the full `N_ROWS × 64` `RV32IM` execution trace (prior to B2 blinding).
/// Helper: fill one 4-row `DM-GL16` permutation block (`r0..r0+4`) starting from `st_in` and absorbing `abs[0..11]`,
/// returning the post-permutation state. Caller writes payload/aux columns on `trace[r0]` BEFORE calling.
fn fill_dm_gl16_4row(trace: &mut [[F; N_COLS]], r0: usize, st_in: [F; T], abs: [F; 11]) -> [F; T] {
    let r1 = r0 + 1;
    let r2 = r0 + 2;
    let r3 = r0 + 3;

    // sub 0: S_in, FR0 -> T0, FR1 -> st_r1
    trace[r0][0..T].copy_from_slice(&st_in);
    let mut s0 = st_in;
    for j in 0..11 {
        s0[j] = s0[j].add(abs[j]);
    }
    apply_me(&mut s0);
    for j in 0..T {
        s0[j] = sbox7(s0[j].add(RC_INIT[0][j]));
    }
    apply_me(&mut s0);
    trace[r0][16..32].copy_from_slice(&s0);
    for j in 0..T {
        s0[j] = sbox7(s0[j].add(RC_INIT[1][j]));
    }
    apply_me(&mut s0);
    let st_r1 = s0;

    // sub 1: S_in = st_r1, FR2 -> T0, FR3 -> T1, PR0..12 -> st_r2
    trace[r1][0..T].copy_from_slice(&st_r1);
    let mut s1 = st_r1;
    for j in 0..T {
        s1[j] = sbox7(s1[j].add(RC_INIT[2][j]));
    }
    apply_me(&mut s1);
    trace[r1][16..32].copy_from_slice(&s1);
    for j in 0..T {
        s1[j] = sbox7(s1[j].add(RC_INIT[3][j]));
    }
    apply_me(&mut s1);
    trace[r1][32..48].copy_from_slice(&s1);
    for k in 0..13 {
        let y = sbox7(s1[0].add(RC_INT[k]));
        trace[r1][48 + k] = y;
        s1[0] = y;
        apply_mi(&mut s1);
    }
    let st_r2 = s1;

    // sub 2: S_in = st_r2, T1 = st_r2, PR13..25, FR4 -> T0, FR5 -> st_r3
    trace[r2][0..T].copy_from_slice(&st_r2);
    trace[r2][32..48].copy_from_slice(&st_r2);
    let mut s2 = st_r2;
    for k in 0..13 {
        let y = sbox7(s2[0].add(RC_INT[13 + k]));
        trace[r2][48 + k] = y;
        s2[0] = y;
        apply_mi(&mut s2);
    }
    for j in 0..T {
        s2[j] = sbox7(s2[j].add(RC_FINAL[0][j]));
    }
    apply_me(&mut s2);
    trace[r2][16..32].copy_from_slice(&s2);
    for j in 0..T {
        s2[j] = sbox7(s2[j].add(RC_FINAL[1][j]));
    }
    apply_me(&mut s2);
    let st_r3 = s2;

    // sub 3: S_in = st_r3, FR6 -> T0, FR7 -> st_out
    trace[r3][0..T].copy_from_slice(&st_r3);
    let mut s3 = st_r3;
    for j in 0..T {
        s3[j] = sbox7(s3[j].add(RC_FINAL[2][j]));
    }
    apply_me(&mut s3);
    trace[r3][16..32].copy_from_slice(&s3);
    for j in 0..T {
        s3[j] = sbox7(s3[j].add(RC_FINAL[3][j]));
    }
    apply_me(&mut s3);
    s3
}

pub fn build_rv32im_trace(
    elf: &ElfImage,
    exec: &ExecutionTrace,
    stmt: &PublicStatement,
) -> Vec<[F; N_COLS]> {
    assert!(!stmt.profile.use_chunk, "Use build_rv32im_chunk_trace for chunk profiles");
    assert!(exec.halted, "Execution trace must have cleanly HALTed");
    build_rv32im_trace_impl(Some(elf), &exec.steps, &exec.p2_calls, None, stmt)
}

/// Build an `8,192 × 64` `L0B_CHUNK_P2` continuation trace for one `ChunkExecTrace`.
pub fn build_rv32im_chunk_trace(
    chunk: &ChunkExecTrace,
    stmt: &PublicStatement,
) -> Vec<[F; N_COLS]> {
    assert!(stmt.profile.use_chunk, "build_rv32im_chunk_trace requires use_chunk == true");
    build_rv32im_trace_impl(None, &chunk.steps, &chunk.p2_calls, Some(chunk), stmt)
}

fn build_rv32im_trace_impl(
    elf_opt: Option<&ElfImage>,
    steps: &[crate::emu::StepRecord],
    p2_calls: &[crate::emu::P2CallEvent],
    chunk_opt: Option<&ChunkExecTrace>,
    stmt: &PublicStatement,
) -> Vec<[F; N_COLS]> {
    let profile = stmt.profile;
    let n_rows = profile.n_rows();
    let n_exec = profile.n_exec();
    assert!(
        steps.len() < n_exec,
        "Execution steps {} >= n_exec {} (need >= 1 frozen HALT/PAUSE row)",
        steps.len(),
        n_exec
    );

    let mut trace = vec![[F::ZERO; N_COLS]; n_rows];

    // Map PC -> ROM index for multiplicity counting
    let mut rom_idx_map: BTreeMap<u32, usize> = BTreeMap::new();
    for (i, e) in stmt.rom.iter().enumerate() {
        rom_idx_map.insert(e.pc, i);
    }

    // Track register and RAM timestamps
    let mut reg_ts = [0u32; 32];
    let mut reg_vals = if let Some(ch) = chunk_opt { ch.regs_in } else { [0u32; 32] };
    let mut ram_ts: BTreeMap<u32, u32> = BTreeMap::new();
    let mut ram_vals: BTreeMap<u32, u32> = BTreeMap::new();
    for &(addr, val) in &stmt.elf_init {
        ram_ts.insert(addr, 0);
        ram_vals.insert(addr, val);
    }
    if let Some(ch) = chunk_opt {
        for (i, &val) in ch.rw_mem_in.iter().enumerate() {
            let addr = CHUNK_RW_BASE + 4 * (i as u32);
            ram_ts.insert(addr, 0);
            ram_vals.insert(addr, val);
        }
    }

    // Multiplicity counters
    let mut cnt_u8 = [0u64; 256];
    let mut cnt_xor4 = [0u64; 256];
    let mut cnt_shamt = [0u64; 256];
    let mut cnt_rom = vec![0u64; stmt.rom.len()];
    let mut cnt_pub_in = vec![
        0u64;
        if profile.enable_ctx_read() {
            (SYSCALL_READ_CTX_BASE as usize) + CTX_U32_WORDS
        } else {
            stmt.pub_inputs.len()
        }
    ];

    #[inline]
    fn add_u8_fn(cnt: &mut [u64; 256], v: u32) {
        debug_assert!(v < 256, "T_U8 out of range: {}", v);
        cnt[v as usize] += 1;
    }
    #[inline]
    fn add_u32_bytes(cnt: &mut [u64; 256], v: u32) {
        for b in v.to_le_bytes() {
            cnt[b as usize] += 1;
        }
    }

    // Populate active execution rows 0..steps.len()
    let mut p2_call_idx = 0usize;
    for (r, step) in steps.iter().enumerate() {
        let clk = (r as u32) + 1;
        let ts0 = 4 * clk;
        let ts1 = 4 * clk + 1;
        let ts2 = 4 * clk + 2;
        let ts3 = 4 * clk + 3;

        let rom_i = *rom_idx_map.get(&step.pc).expect("PC missing in ROM");
        let re = stmt.rom[rom_i];
        cnt_rom[rom_i] += 1;

        let mut row = [F::ZERO; N_COLS];
        row[C_PC] = F(step.pc as u64);
        row[C_HALTED] = F::ZERO;
        if re.class_idx < 7 {
            row[C_F_ARITH + (re.class_idx as usize)] = F::ONE;
        }
        row[C_S0] = F((re.sub & 1) as u64);
        row[C_S1] = F(((re.sub >> 1) & 1) as u64);
        row[C_S2] = F(((re.sub >> 2) & 1) as u64);
        row[C_USE_IMM] = F(re.use_imm as u64);
        row[C_RD] = F(re.rd as u64);
        row[C_RS1] = F(re.rs1 as u64);
        row[C_RS2] = F(re.rs2 as u64);
        row[C_IMM] = F(re.imm as u64);
        row[C_RD_NZ] = F(re.rd_nz as u64);

        // Register Port 1 (rs1)
        let p1_val = reg_vals[re.rs1 as usize];
        let p1_prev = reg_ts[re.rs1 as usize];
        assert!(p1_prev < ts0);
        let dt1 = ts0 - p1_prev - 1;
        assert!(dt1 < 65536);
        reg_ts[re.rs1 as usize] = ts0;
        row[C_RS1_VAL] = F(p1_val as u64);
        row[C_TS1] = F(p1_prev as u64);
        row[C_DT1_HI] = F((dt1 >> 8) as u64);
        add_u8_fn(&mut cnt_u8, dt1 & 0xff);
        add_u8_fn(&mut cnt_u8, dt1 >> 8);

        // Register Port 2 (rs2)
        let p2_val = reg_vals[re.rs2 as usize];
        let p2_prev = reg_ts[re.rs2 as usize];
        assert!(p2_prev < ts1);
        let dt2 = ts1 - p2_prev - 1;
        assert!(dt2 < 65536);
        reg_ts[re.rs2 as usize] = ts1;
        row[C_TS2] = F(p2_prev as u64);
        row[C_DT2_HI] = F((dt2 >> 8) as u64);
        add_u8_fn(&mut cnt_u8, dt2 & 0xff);
        add_u8_fn(&mut cnt_u8, dt2 >> 8);

        // Register Port 3 (rd)
        let old_rd_val = reg_vals[re.rd as usize];
        let new_rd_val = if step.is_ecall {
            if step.syscall_id == SYSCALL_READ_PUB || step.syscall_id == SYSCALL_READ_WIT {
                step.ecall_ret
            } else {
                old_rd_val
            }
        } else if re.rd_nz == 1 {
            step.rd_val
        } else {
            0
        };
        let p3_prev = reg_ts[re.rd as usize];
        assert!(p3_prev < ts2);
        let dtd = ts2 - p3_prev - 1;
        assert!(dtd < 65536);
        reg_ts[re.rd as usize] = ts2;
        if re.rd != 0 {
            reg_vals[re.rd as usize] = new_rd_val;
        }
        row[C_OLD_RD] = F(old_rd_val as u64);
        row[C_NEW_RD] = F(new_rd_val as u64);
        row[C_TSD] = F(p3_prev as u64);
        row[C_DTD_HI] = F((dtd >> 8) as u64);
        add_u8_fn(&mut cnt_u8, dtd & 0xff);
        add_u8_fn(&mut cnt_u8, dtd >> 8);

        // Operands A and B (except Mem which sets A=mem_old_word, B=rs2_val)
        let mut a_val = p1_val;
        let mut b_val = if re.use_imm == 1 { re.imm } else { p2_val };
        let mut r_val = 0u32;
        let mut x_val = 0u32;

        match re.class_idx {
            0 => {
                // Arith: 0:ADD, 1:SUB, 2:SLT, 3:SLTU, 4:LUI, 5:AUIPC
                let a_msb = (a_val >> 31) & 1;
                let b_msb = (b_val >> 31) & 1;
                row[C_W0] = F(a_msb as u64);
                row[C_W0 + 1] = F(b_msb as u64);
                add_u8_fn(&mut cnt_u8, 2 * ((a_val >> 24) - 128 * a_msb));
                add_u8_fn(&mut cnt_u8, 2 * ((b_val >> 24) - 128 * b_msb));
                match re.sub {
                    0 => {
                        let sum = (a_val as u64) + (b_val as u64);
                        r_val = sum as u32;
                        row[C_V0] = F(sum >> 32);
                    }
                    1 => {
                        let (diff, borrow) = a_val.overflowing_sub(b_val);
                        r_val = diff;
                        row[C_V0] = F(borrow as u64);
                    }
                    2 => {
                        let a_s = a_val ^ 0x8000_0000;
                        let b_s = b_val ^ 0x8000_0000;
                        let (diff, lt) = a_s.overflowing_sub(b_s);
                        r_val = diff;
                        row[C_V0] = F(lt as u64);
                    }
                    3 => {
                        let (diff, lt) = a_val.overflowing_sub(b_val);
                        r_val = diff;
                        row[C_V0] = F(lt as u64);
                    }
                    4 => {
                        r_val = re.imm;
                    }
                    5 => {
                        let sum = (step.pc as u64) + (re.imm as u64);
                        r_val = sum as u32;
                        row[C_V0] = F(sum >> 32);
                    }
                    _ => unreachable!(),
                }
            }
            1 => {
                // Ctrl: 0:JAL, 1:JALR, 2:BEQ, 3:BNE, 4:BLT, 5:BGE, 6:BLTU, 7:BGEU
                let a_msb = (a_val >> 31) & 1;
                let b_msb = (b_val >> 31) & 1;
                row[C_W0] = F(a_msb as u64);
                row[C_W0 + 1] = F(b_msb as u64);
                add_u8_fn(&mut cnt_u8, 2 * ((a_val >> 24) - 128 * a_msb));
                add_u8_fn(&mut cnt_u8, 2 * ((b_val >> 24) - 128 * b_msb));

                if re.sub == 1 {
                    // JALR
                    let raw = (p1_val as u64) + (re.imm as u64);
                    let carry = raw >> 32;
                    let raw32 = raw as u32;
                    let lsb = raw32 & 1;
                    x_val = raw32 & !1u32;
                    row[C_V0 + 2] = F::ONE; // taken
                    row[C_V0 + 3] = F(carry);
                    row[C_W0 + 2] = F(lsb as u64);
                } else {
                    let raw = (step.pc as u64) + (re.imm as u64);
                    x_val = raw as u32;
                    row[C_V0 + 3] = F(raw >> 32);
                    match re.sub {
                        0 => {
                            // JAL
                            row[C_V0 + 2] = F::ONE;
                        }
                        2 | 3 => {
                            let is_eq = a_val == b_val;
                            row[C_V0] = F(is_eq as u64);
                            if !is_eq {
                                row[C_V0 + 1] = F(a_val as u64).sub(F(b_val as u64)).inv();
                            }
                            let taken = if re.sub == 2 { is_eq } else { !is_eq };
                            row[C_V0 + 2] = F(taken as u64);
                        }
                        4 | 5 => {
                            let a_s = a_val ^ 0x8000_0000;
                            let b_s = b_val ^ 0x8000_0000;
                            let (diff, lt) = a_s.overflowing_sub(b_s);
                            r_val = diff;
                            row[C_V0] = F(lt as u64);
                            let taken = if re.sub == 4 { lt } else { !lt };
                            row[C_V0 + 2] = F(taken as u64);
                        }
                        6 | 7 => {
                            let (diff, lt) = a_val.overflowing_sub(b_val);
                            r_val = diff;
                            row[C_V0] = F(lt as u64);
                            let taken = if re.sub == 6 { lt } else { !lt };
                            row[C_V0 + 2] = F(taken as u64);
                        }
                        _ => unreachable!(),
                    }
                }
            }
            2 => {
                // Bitwise: 0:XOR, 1:AND, 2:OR
                x_val = a_val ^ b_val;
                r_val = match re.sub {
                    0 => x_val,
                    1 => a_val & b_val,
                    2 => a_val | b_val,
                    _ => unreachable!(),
                };
                let ab = a_val.to_le_bytes();
                let bb = b_val.to_le_bytes();
                let xb = x_val.to_le_bytes();
                for k in 0..4 {
                    let al = ab[k] & 0xf; let ah = ab[k] >> 4;
                    let bl = bb[k] & 0xf; let bh = bb[k] >> 4;
                    let xl = xb[k] & 0xf;
                    row[C_U0 + k] = F(al as u64);
                    row[C_V0 + k] = F(bl as u64);
                    row[C_W0 + k] = F(xl as u64);
                    cnt_xor4[((al as usize) << 4) | (bl as usize)] += 1;
                    cnt_xor4[((ah as usize) << 4) | (bh as usize)] += 1;
                }
            }
            3 => {
                // Shift: 0:SLL, 1:SRL, 2:SRA
                let b0 = b_val & 0xff;
                let shamt = b0 & 31;
                let pow2_sh = 1u64 << shamt;
                cnt_shamt[b0 as usize] += 1;
                row[C_V0] = F(pow2_sh);

                let a_msb = (a_val >> 31) & 1;
                row[C_W0] = F(a_msb as u64);
                add_u8_fn(&mut cnt_u8, 2 * ((a_val >> 24) - 128 * a_msb));

                match re.sub {
                    0 => {
                        // SLL
                        let full = (a_val as u64) * pow2_sh;
                        r_val = full as u32;
                        x_val = (full >> 32) as u32;
                        let u3_v = 2 * (x_val >> 24);
                        row[C_U0 + 3] = F(u3_v as u64);
                        add_u8_fn(&mut cnt_u8, 0);
                        add_u8_fn(&mut cnt_u8, 0);
                        add_u8_fn(&mut cnt_u8, 0);
                        add_u8_fn(&mut cnt_u8, u3_v);
                    }
                    1 => {
                        // SRL
                        r_val = a_val.wrapping_shr(shamt);
                        let rem = ((a_val as u64) & (pow2_sh - 1)) as u32;
                        x_val = rem;
                        let diff = ((pow2_sh - 1) - (rem as u64)) as u32;
                        set_bytes(&mut row, C_U0, diff);
                        add_u32_bytes(&mut cnt_u8, diff);
                    }
                    2 => {
                        // SRA
                        r_val = ((a_val as i32).wrapping_shr(shamt)) as u32;
                        let rem = ((a_val as u64) & (pow2_sh - 1)) as u32;
                        x_val = rem;
                        let diff = ((pow2_sh - 1) - (rem as u64)) as u32;
                        set_bytes(&mut row, C_U0, diff);
                        add_u32_bytes(&mut cnt_u8, diff);
                    }
                    _ => unreachable!(),
                }
            }
            4 => {
                // Mul: 0:MUL, 1:MULH, 2:MULHSU, 3:MULHU
                let a_msb = (a_val >> 31) & 1;
                let b_msb = (b_val >> 31) & 1;
                row[C_W0] = F(a_msb as u64);
                row[C_W0 + 1] = F(b_msb as u64);
                add_u8_fn(&mut cnt_u8, 2 * ((a_val >> 24) - 128 * a_msb));
                add_u8_fn(&mut cnt_u8, 2 * ((b_val >> 24) - 128 * b_msb));

                let full_u = (a_val as u64) * (b_val as u64);
                r_val = full_u as u32;
                x_val = (full_u >> 32) as u32;
                row[C_V0] = F(x_val as u64).sub(F(0xFFFF_FFFF)).inv();

                let (hi_s, hi_carry) = match re.sub {
                    0 | 3 => (x_val, 0u64),
                    1 => {
                        let s_a = a_msb as u64;
                        let s_b = b_msb as u64;
                        let prod = (a_val as i32 as i64).wrapping_mul(b_val as i32 as i64);
                        let hs = ((prod as u64) >> 32) as u32;
                        let lhs = (hs as u64) + s_a * (b_val as u64) + s_b * (a_val as u64);
                        let carry = (lhs - (x_val as u64)) >> 32;
                        (hs, carry)
                    }
                    2 => {
                        let s_a = a_msb as u64;
                        let prod = (a_val as i32 as i64).wrapping_mul(b_val as u64 as i64);
                        let hs = ((prod as u64) >> 32) as u32;
                        let lhs = (hs as u64) + s_a * (b_val as u64);
                        let carry = (lhs - (x_val as u64)) >> 32;
                        (hs, carry)
                    }
                    _ => unreachable!(),
                };
                row[C_V0 + 1] = F(hi_carry);
                set_bytes(&mut row, C_U0, hi_s);
                add_u32_bytes(&mut cnt_u8, hi_s);
            }
            5 => {
                // Div: 0:DIV, 1:DIVU, 2:REM, 3:REMU
                let a_msb = (a_val >> 31) & 1;
                let b_msb = (b_val >> 31) & 1;
                row[C_W0] = F(a_msb as u64);
                row[C_W0 + 1] = F(b_msb as u64);
                add_u8_fn(&mut cnt_u8, 2 * ((a_val >> 24) - 128 * a_msb));
                add_u8_fn(&mut cnt_u8, 2 * ((b_val >> 24) - 128 * b_msb));

                let is_b_zero = b_val == 0;
                row[C_V0] = F(is_b_zero as u64);
                if !is_b_zero {
                    row[C_V0 + 1] = F(b_val as u64).inv();
                }

                let is_signed = (re.sub & 1) == 0;
                let is_rem = (re.sub & 2) != 0;
                let mut u_val = 0u32;
                if is_signed {
                    row[C_V0 + 3] = F((a_msb ^ b_msb) as u64);
                }

                if !is_b_zero {
                    if !is_signed {
                        r_val = a_val / b_val;
                        x_val = a_val % b_val;
                        u_val = b_val - 1 - x_val;
                    } else {
                        let abs_a: u64 = if a_msb == 1 { POW2_32 - (a_val as u64) } else { a_val as u64 };
                        let abs_b: u64 = if b_msb == 1 { POW2_32 - (b_val as u64) } else { b_val as u64 };
                        let abs_q = (abs_a / abs_b) as u32;
                        let abs_r = (abs_a % abs_b) as u32;
                        r_val = abs_q;
                        x_val = abs_r;
                        u_val = (abs_b - 1 - (abs_r as u64)) as u32;

                        let abs_out = if is_rem { abs_r } else { abs_q };
                        let is_z = abs_out == 0;
                        row[C_W0 + 2] = F(is_z as u64);
                        if !is_z {
                            row[C_W0 + 3] = F(abs_out as u64).inv();
                        }
                        let res_neg = if is_rem { a_msb == 1 } else { (a_msb ^ b_msb) == 1 };
                        let signed_res = if res_neg && !is_z {
                            (POW2_32 - (abs_out as u64)) as u32
                        } else {
                            abs_out
                        };
                        row[C_V0 + 2] = F(signed_res as u64);
                    }
                } else if is_signed {
                    let signed_res = if is_rem { a_val } else { 0xFFFF_FFFF };
                    row[C_V0 + 2] = F(signed_res as u64);
                }
                set_bytes(&mut row, C_U0, u_val);
                add_u32_bytes(&mut cnt_u8, u_val);
            }
            6 => {
                // Mem: 0:LB, 1:LH, 2:LW, 3:LBU, 4:LHU, 5:SB, 6:SH, 7:SW
                assert_ne!(step.mem.kind, MemKind::None);
                let eff_sum = (p1_val as u64) + (re.imm as u64);
                let eff_addr = eff_sum as u32;
                let carry_addr = eff_sum >> 32;
                let word_addr = step.mem.word_addr;
                let bo = step.mem.byte_off;
                let bo0 = (bo & 1) as u32;
                let bo1 = ((bo >> 1) & 1) as u32;
                let ea0_hi6 = (eff_addr & 0xff) >> 2;

                let prev_m = *ram_ts.entry(word_addr).or_insert(0);
                assert!(prev_m < ts3);
                let dtm = ts3 - prev_m - 1;
                assert!(dtm < 65536);
                ram_ts.insert(word_addr, ts3);
                ram_vals.insert(word_addr, step.mem.new_word);

                a_val = step.mem.old_word;
                b_val = if re.sub >= 5 { p2_val } else { re.imm };
                r_val = step.mem.new_word;
                x_val = eff_addr;

                row[C_V0] = F(word_addr as u64);
                row[C_V0 + 1] = F(prev_m as u64);
                row[C_V0 + 2] = F((dtm >> 8) as u64);
                row[C_V0 + 3] = F(carry_addr);
                add_u8_fn(&mut cnt_u8, dtm & 0xff);
                add_u8_fn(&mut cnt_u8, dtm >> 8);

                let m_bytes = a_val.to_le_bytes();
                let loaded_msb_byte = match re.sub {
                    0 => m_bytes[bo as usize] as u32,
                    1 => m_bytes[(bo as usize) + 1] as u32,
                    _ => 0u32,
                };
                let load_sign = (loaded_msb_byte >> 7) & 1;
                let u2_v = 2 * (loaded_msb_byte - 128 * load_sign);

                row[C_W0] = F(bo0 as u64);
                row[C_W0 + 1] = F(bo1 as u64);
                row[C_W0 + 2] = F(load_sign as u64);
                row[C_W0 + 3] = F(m_bytes[bo as usize] as u64);
                row[C_U0] = F(ea0_hi6 as u64);
                row[C_U0 + 1] = F((4 * ea0_hi6) as u64);
                row[C_U0 + 2] = F(u2_v as u64);
                row[C_U0 + 3] = F(loaded_msb_byte as u64);
                add_u8_fn(&mut cnt_u8, ea0_hi6);
                add_u8_fn(&mut cnt_u8, 4 * ea0_hi6);
                add_u8_fn(&mut cnt_u8, u2_v);
                add_u8_fn(&mut cnt_u8, loaded_msb_byte);
            }
            7 => {
                // Sys: 0:ECALL, 1:FENCE
                if re.sub == 0 {
                    let sid = step.syscall_id;
                    if sid == SYSCALL_POSEIDON2_COMPRESS {
                        assert!(
                            profile.use_p2,
                            "SYSCALL_POSEIDON2_COMPRESS requires profile.use_p2 == true (got {})",
                            profile.name
                        );
                        let ev = p2_calls[p2_call_idx];
                        p2_call_idx += 1;
                        assert_eq!(ev.clk, clk);
                        assert_eq!(ev.in_ptr, old_rd_val);
                        assert_eq!(ev.out_ptr, b_val);

                        row[C_V0] = F::ONE; // v0 = 1, u0=u1=u2=u3=0
                        r_val = old_rd_val;
                        let r0 = r_val & 0xff;
                        let r3 = (r_val >> 24) & 0xff;
                        let b0 = b_val & 0xff;
                        let b3 = (b_val >> 24) & 0xff;
                        assert_eq!(r0 & 3, 0);
                        assert_eq!(b0 & 3, 0);
                        assert!(r3 <= 254 && b3 <= 254);
                        x_val = (r0 / 4)
                            | ((b0 / 4) << 8)
                            | ((254 - r3) << 16)
                            | ((254 - b3) << 24);

                        // Apply RAM timestamps/values in EXACT overlap order: 16 reads at ts_r, then 8 writes at ts_w!
                        let ts_r = ts0 + 1;
                        let ts_w = ts0 + 2;
                        for i in 0..16 {
                            let addr = ev.in_ptr + 4 * (i as u32);
                            let val = *ram_vals.entry(addr).or_insert(0);
                            let prev = *ram_ts.entry(addr).or_insert(0);
                            assert_eq!(val, ev.r_vals[i], "P2 read val mismatch at 0x{:08x}", addr);
                            assert_eq!(prev, ev.r_prev_ts[i], "P2 read prev_ts mismatch at 0x{:08x}", addr);
                            assert!(prev < ts_r);
                            let dt = ts_r - prev - 1;
                            assert!(dt < 65536);
                            ram_ts.insert(addr, ts_r);
                            add_u8_fn(&mut cnt_u8, dt & 0xff);
                            add_u8_fn(&mut cnt_u8, dt >> 8);
                        }
                        for j in 0..8 {
                            let addr = ev.out_ptr + 4 * (j as u32);
                            let old_v = *ram_vals.entry(addr).or_insert(0);
                            let prev = *ram_ts.entry(addr).or_insert(0);
                            assert_eq!(old_v, ev.w_old_vals[j], "P2 write old_val mismatch at 0x{:08x}", addr);
                            assert_eq!(prev, ev.w_prev_ts[j], "P2 write prev_ts mismatch at 0x{:08x}", addr);
                            assert!(prev < ts_w);
                            let dt = ts_w - prev - 1;
                            assert!(dt < 65536);
                            ram_vals.insert(addr, ev.out_vals[j]);
                            ram_ts.insert(addr, ts_w);
                            add_u8_fn(&mut cnt_u8, dt & 0xff);
                            add_u8_fn(&mut cnt_u8, dt >> 8);
                            add_u32_bytes(&mut cnt_u8, ev.out_vals[j]);
                        }
                    } else {
                        let u0 = sid & 1;
                        let u1 = (sid >> 1) & 1;
                        let is_rp = if sid == SYSCALL_READ_PUB { 1 } else { 0 };
                        let is_wo = if sid == SYSCALL_WRITE_OUT { 1 } else { 0 };
                        row[C_U0] = F(u0 as u64);
                        row[C_U0 + 1] = F(u1 as u64);
                        row[C_U0 + 2] = F(is_rp);
                        row[C_U0 + 3] = F(is_wo);
                        if sid == SYSCALL_READ_PUB {
                            cnt_pub_in[step.ecall_a0 as usize] += 1;
                        } else if sid == SYSCALL_READ_WIT {
                            r_val = step.ecall_ret;
                        }
                    }
                }
            }
            _ => unreachable!(),
        }

        set_bytes(&mut row, C_A0, a_val);
        set_bytes(&mut row, C_B0, b_val);
        set_bytes(&mut row, C_R0, r_val);
        set_bytes(&mut row, C_X0, x_val);
        add_u32_bytes(&mut cnt_u8, a_val);
        add_u32_bytes(&mut cnt_u8, b_val);
        add_u32_bytes(&mut cnt_u8, r_val);
        add_u32_bytes(&mut cnt_u8, x_val);

        trace[r] = row;
    }

    // Frozen HALT / PAUSE rows: steps.len() .. n_exec
    if let Some(ch) = chunk_opt {
        for r in steps.len()..n_exec {
            trace[r][C_PC] = F(ch.pc_out as u64);
            trace[r][C_HALTED] = F(ch.halted_out as u64);
            trace[r][C_PAUSED] = F((!ch.halted_out) as u64);
        }
        for (i, &cnt) in cnt_pub_in.iter().enumerate() {
            trace[i][C_RAM_ACTIVE] = F(cnt); // col 60 = m_pub_in on row < 32
        }
    } else {
        let halt_pc = steps.last().unwrap().pc;
        for r in steps.len()..n_exec {
            trace[r][C_PC] = F(halt_pc as u64);
            trace[r][C_HALTED] = F::ONE;
        }

        // Populate Register finalization (rows 0..31) & PUB_IN multiplicities (rows 0..pub_inputs.len())
        for reg in 0..32 {
            trace[reg][C_FIN_VAL] = F(reg_vals[reg] as u64);
            trace[reg][C_FIN_TS] = F(reg_ts[reg] as u64);
        }
        for (i, &cnt) in cnt_pub_in.iter().enumerate() {
            trace[i][C_RAM_ACTIVE] = F(cnt); // col 60 = m_pub_in on row < 32
        }
    }

    // Populate RAM Init/Final slots + BOOT / STATE_IN / STATE_OUT / P2:
    if let Some(ch) = chunk_opt {
        let cb = stmt.chunk.as_ref().expect("chunk statement missing ChunkBoundary");
        // Verify final reg & RW RAM match chunk_out
        assert_eq!(reg_vals, ch.regs_out, "chunk regs_out mismatch");
        for (i, &expected_v) in ch.rw_mem_out.iter().enumerate() {
            let addr = CHUNK_RW_BASE + 4 * (i as u32);
            assert_eq!(ram_vals[&addr], expected_v, "chunk rw_mem_out[{}] mismatch", i);
        }

        // 1. STATE_IN (rows 5,120..5,631, 128 × 4 perms)
        let mut st_in = [F::ZERO; T];
        st_in[11] = DOMAIN_CONT_STATE;
        st_in[12] = F(cb.pc_in as u64);
        st_in[13] = F(cb.halted_in as u64);
        st_in[14] = F(cb.exit_code_in as u64);
        st_in[15] = F::ZERO;
        for blk in 0..STATE_N_PERMS {
            let r0 = STATE_IN_START_ROW + 4 * blk;
            let mut abs = [F::ZERO; 11];
            for j in 0..8 {
                let v = if blk < 4 {
                    ch.regs_in[8 * blk + j]
                } else {
                    ch.rw_mem_in[8 * (blk - 4) + j]
                };
                let fv = F(v as u64);
                trace[r0][STATE_VAL_COLS[j]] = fv;
                trace[r0][48 + j] = F::ZERO;
                abs[j] = fv;
            }
            st_in = fill_dm_gl16_4row(&mut trace, r0, st_in, abs);
        }
        assert_eq!(
            [st_in[0], st_in[1], st_in[2], st_in[3], st_in[4]],
            cb.state_in_hash,
            "In-trace STATE_IN hash mismatch!"
        );

        // 2. STATE_OUT (rows 5,632..6,143, 128 × 4 perms)
        let mut st_out = [F::ZERO; T];
        st_out[11] = DOMAIN_CONT_STATE;
        st_out[12] = F(cb.pc_out as u64);
        st_out[13] = F(cb.halted_out as u64);
        st_out[14] = F(cb.exit_code_out as u64);
        st_out[15] = F::ZERO;
        for blk in 0..STATE_N_PERMS {
            let r0 = STATE_OUT_START_ROW + 4 * blk;
            let mut abs = [F::ZERO; 11];
            for j in 0..8 {
                let (v, t) = if blk < 4 {
                    let idx = 8 * blk + j;
                    (reg_vals[idx], reg_ts[idx])
                } else {
                    let addr = CHUNK_RW_BASE + 4 * ((8 * (blk - 4) + j) as u32);
                    (ram_vals[&addr], ram_ts[&addr])
                };
                let fv = F(v as u64);
                trace[r0][STATE_VAL_COLS[j]] = fv;
                trace[r0][48 + j] = F(t as u64);
                abs[j] = fv;
            }
            st_out = fill_dm_gl16_4row(&mut trace, r0, st_out, abs);
        }
        assert_eq!(
            [st_out[0], st_out[1], st_out[2], st_out[3], st_out[4]],
            cb.state_out_hash,
            "In-trace STATE_OUT hash mismatch!"
        );

        // 3. BOOT (rows 6,144..8,191, 512 × 4 perms; fixed capacity `[DOMAIN_ELF_META, CHUNK_PC_INIT, 0, 0, 1]`)
        let boot_n_perms = profile.boot_n_perms();
        let boot_start_row = profile.boot_start_row();
        let mut st_boot = [F::ZERO; T];
        st_boot[11] = DOMAIN_ELF_META;
        st_boot[12] = F(CHUNK_PC_INIT as u64);
        st_boot[13] = F::ZERO;
        st_boot[14] = F::ZERO;
        st_boot[15] = F::ONE;
        for blk in 0..boot_n_perms {
            let r0 = boot_start_row + 4 * blk;
            let i0 = 2 * blk;
            let i1 = i0 + 1;
            let (r0_act, r0_pc, r0_ctl, r0_imm, m_rom0) = if i0 < stmt.rom.len() {
                let e = stmt.rom[i0];
                (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64, cnt_rom[i0])
            } else {
                (0, 0, 0, 0, 0)
            };
            let (r1_act, r1_pc, r1_ctl, r1_imm, m_rom1) = if i1 < stmt.rom.len() {
                let e = stmt.rom[i1];
                (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64, cnt_rom[i1])
            } else {
                (0, 0, 0, 0, 0)
            };
            let (e0_act, e0_addr, e0_val, e0_fv, e0_ft) = if i0 < stmt.elf_init.len() {
                let (addr, val) = stmt.elf_init[i0];
                assert_eq!(ram_vals[&addr], val, "RO .rodata mutated at 0x{:08x}!", addr);
                (1u64, addr as u64, val as u64, val as u64, ram_ts[&addr] as u64)
            } else {
                (0, 0, 0, 0, 0)
            };
            let (e1_act, e1_addr, e1_val, e1_fv, e1_ft) = if i1 < stmt.elf_init.len() {
                let (addr, val) = stmt.elf_init[i1];
                assert_eq!(ram_vals[&addr], val, "RO .rodata mutated at 0x{:08x}!", addr);
                (1u64, addr as u64, val as u64, val as u64, ram_ts[&addr] as u64)
            } else {
                (0, 0, 0, 0, 0)
            };
            trace[r0][32] = F(r0_act);
            trace[r0][33] = F(r0_pc);
            trace[r0][34] = F(r0_ctl);
            trace[r0][35] = F(r0_imm);
            trace[r0][36] = F(r1_act);
            trace[r0][37] = F(r1_pc);
            trace[r0][38] = F(r1_ctl);
            trace[r0][39] = F(r1_imm);
            trace[r0][40] = F(e0_act);
            trace[r0][41] = F(e0_addr);
            trace[r0][42] = F(e0_val);
            trace[r0][43] = F(e1_act);
            trace[r0][44] = F(e1_addr);
            trace[r0][45] = F(e1_val);
            trace[r0][46] = F(m_rom0);
            trace[r0][47] = F(m_rom1);
            trace[r0][48] = F(e0_fv);
            trace[r0][49] = F(e0_ft);
            trace[r0][50] = F(e1_fv);
            trace[r0][51] = F(e1_ft);
            let flags = r0_act + 2 * r1_act + 4 * e0_act + 8 * e1_act;
            let abs = [
                F(flags), F(r0_pc), F(r0_ctl), F(r0_imm),
                F(r1_pc), F(r1_ctl), F(r1_imm),
                F(e0_addr), F(e0_val), F(e1_addr), F(e1_val),
            ];
            st_boot = fill_dm_gl16_4row(&mut trace, r0, st_boot, abs);
        }
        assert_eq!(
            [st_boot[0], st_boot[1], st_boot[2], st_boot[3], st_boot[4]],
            stmt.prog_hash_gl16,
            "In-trace chunk BOOT hash mismatch!"
        );

        // 4. P2 precompile blocks (rows 4,096..5,119, 128 × 8)
        let p2_n_blocks = profile.p2_n_blocks();
        let p2_start_row = profile.p2_start_row();
        assert_eq!(p2_call_idx, p2_calls.len());
        assert!(p2_calls.len() <= p2_n_blocks);
        for blk in 0..p2_n_blocks {
            let r_base = p2_start_row + 8 * blk;
            let active = blk < p2_calls.len();
            let mut st_p2 = [F::ZERO; T];
            if active {
                let ev = p2_calls[blk];
                for i in 0..T {
                    st_p2[i] = F(ev.r_vals[i] as u64);
                }
            }
            trace[r_base][32] = DOMAIN_GUEST_P2;
            trace[r_base][46] = F(active as u64);
            let mut abs = [F::ZERO; 11];
            abs[0] = DOMAIN_GUEST_P2;
            let s3 = fill_dm_gl16_4row(&mut trace, r_base, st_p2, abs);
            let s_perm = [s3[0], s3[1], s3[2], s3[3]];
            if active {
                let ev = p2_calls[blk];
                let s_out = [
                    s_perm[0].add(st_p2[0]).add(DOMAIN_GUEST_P2),
                    s_perm[1].add(st_p2[1]),
                    s_perm[2].add(st_p2[2]),
                    s_perm[3].add(st_p2[3]),
                ];
                let ts_call = 4 * ev.clk;
                let ts_r = ts_call + 1;
                let ts_w = ts_call + 2;
                for g in 0..4 {
                    let rg = r_base + 4 + g;
                    trace[rg][0..4].copy_from_slice(&s_perm);
                    trace[rg][4..8].copy_from_slice(&s_out);
                    trace[rg][8] = F((ev.in_ptr + 16 * (g as u32)) as u64);
                    trace[rg][9] = F((ev.out_ptr + 8 * (g as u32)) as u64);
                    trace[rg][10] = F(ts_call as u64);
                    trace[rg][11] = F::ONE;
                    for j in 0..4 {
                        trace[rg][12 + j] = F(ev.r_vals[4 * g + j] as u64);
                        trace[rg][16 + j] = F(ev.r_prev_ts[4 * g + j] as u64);
                        let r_dt = ts_r - ev.r_prev_ts[4 * g + j] - 1;
                        trace[rg][C_X0 + j] = F((r_dt >> 8) as u64);
                    }
                    for j in 0..2 {
                        trace[rg][20 + j] = F(ev.w_prev_ts[2 * g + j] as u64);
                        trace[rg][22 + j] = F(ev.w_old_vals[2 * g + j] as u64);
                        let w_dt = ts_w - ev.w_prev_ts[2 * g + j] - 1;
                        trace[rg][C_U0 + j] = F((w_dt >> 8) as u64);
                    }
                    let lo = ev.out_vals[2 * g];
                    let hi = ev.out_vals[2 * g + 1];
                    set_bytes(&mut trace[rg], C_A0, lo);
                    set_bytes(&mut trace[rg], C_B0, hi);
                    let is_hi_max = hi == 0xFFFF_FFFF;
                    trace[rg][24] = F(is_hi_max as u64);
                    trace[rg][25] = if is_hi_max {
                        F::ZERO
                    } else {
                        F(hi as u64).sub(F(0xFFFF_FFFF)).inv()
                    };
                }
            } else {
                for g in 0..4 {
                    trace[r_base + 4 + g][0..4].copy_from_slice(&s_perm);
                }
            }
        }
    } else if profile.use_boot_hash {
        let elf = elf_opt.expect("non-chunk build_rv32im_trace requires elf");
        let elf_max_addr = stmt.elf_init.last().unwrap().0;
        // Row 32 is the elf_max_addr anchor (ram_active = 1, ram_addr = elf_max_addr);
        // extra zero-init RAM words (> elf_max_addr, strictly ascending) start at row 33!
        trace[32][C_RAM_ACTIVE] = F::ONE;
        trace[32][C_RAM_ADDR] = F(elf_max_addr as u64);
        let mut extra_slots: Vec<(u32, u32, u32)> = Vec::new();
        for (&addr, &val) in &ram_vals {
            if !elf.init_words.contains_key(&addr) {
                assert!(
                    addr > elf_max_addr && (addr & 3) == 0,
                    "Extra RAM word 0x{:08x} must be aligned and > elf_max_addr 0x{:08x}",
                    addr,
                    elf_max_addr
                );
                extra_slots.push((addr, val, ram_ts[&addr]));
            }
        }
        assert!(
            33 + extra_slots.len() <= n_exec,
            "Extra RAM slots {} + 33 exceeds n_exec {}",
            extra_slots.len(),
            n_exec
        );
        for (k, &(addr, fin_v, fin_t)) in extra_slots.iter().enumerate() {
            let r = 33 + k;
            trace[r][C_RAM_ACTIVE] = F::ONE;
            trace[r][C_RAM_ADDR] = F(addr as u64);
            trace[r][C_FIN_VAL] = F(fin_v as u64);
            trace[r][C_FIN_TS] = F(fin_t as u64);
        }
        for r in 32..(n_exec - 1) {
            if trace[r + 1][C_RAM_ACTIVE] == F::ONE {
                let a_cur = trace[r][C_RAM_ADDR].0;
                let a_nxt = trace[r + 1][C_RAM_ADDR].0;
                assert!(a_nxt > a_cur && (a_nxt - a_cur) % 4 == 0);
                let step = (a_nxt - a_cur) / 4 - 1;
                assert!(
                    step < 65536,
                    "Extra RAM address jump {} words exceeds 16-bit step bound (0x{:x} -> 0x{:x})",
                    step, a_cur, a_nxt
                );
                trace[r][C_RAM_STEP_HI] = F(step >> 8);
                add_u8_fn(&mut cnt_u8, (step & 0xff) as u32);
                add_u8_fn(&mut cnt_u8, (step >> 8) as u32);
            }
        }
        // Populate `boot_n_perms × 4` in-trace DM-GL16 boot-hash rows!
        // Critic 1 Fix #1: metadata loaded into capacity lanes st[11..16] (rate st[0..11] == 0).
        let boot_n_perms = profile.boot_n_perms();
        let boot_start_row = profile.boot_start_row();
        let mut st = [F::ZERO; T];
        st[11] = DOMAIN_ELF_META;
        st[12] = F(stmt.pc_init as u64);
        st[13] = F(elf_max_addr as u64);
        st[14] = F(stmt.elf_init.len() as u64);
        st[15] = F::ZERO;

        for blk in 0..boot_n_perms {
            let r0 = boot_start_row + 4 * blk;
            let r1 = r0 + 1;
            let r2 = r0 + 2;
            let r3 = r0 + 3;
            let i0 = 2 * blk;
            let i1 = i0 + 1;

            let (r0_act, r0_pc, r0_ctl, r0_imm, m_rom0) = if i0 < stmt.rom.len() {
                let e = stmt.rom[i0];
                (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64, cnt_rom[i0])
            } else {
                (0, 0, 0, 0, 0)
            };
            let (r1_act, r1_pc, r1_ctl, r1_imm, m_rom1) = if i1 < stmt.rom.len() {
                let e = stmt.rom[i1];
                (1u64, e.pc as u64, e.ctl_reg_pack(), e.imm as u64, cnt_rom[i1])
            } else {
                (0, 0, 0, 0, 0)
            };
            let (e0_act, e0_addr, e0_val, e0_fv, e0_ft) = if i0 < stmt.elf_init.len() {
                let (addr, val) = stmt.elf_init[i0];
                (1u64, addr as u64, val as u64, ram_vals[&addr] as u64, ram_ts[&addr] as u64)
            } else {
                (0, 0, 0, 0, 0)
            };
            let (e1_act, e1_addr, e1_val, e1_fv, e1_ft) = if i1 < stmt.elf_init.len() {
                let (addr, val) = stmt.elf_init[i1];
                (1u64, addr as u64, val as u64, ram_vals[&addr] as u64, ram_ts[&addr] as u64)
            } else {
                (0, 0, 0, 0, 0)
            };

            // sub 0: S_in, payload, FR0 -> T0, FR1 -> st_r1
            trace[r0][0..T].copy_from_slice(&st);
            trace[r0][32] = F(r0_act);
            trace[r0][33] = F(r0_pc);
            trace[r0][34] = F(r0_ctl);
            trace[r0][35] = F(r0_imm);
            trace[r0][36] = F(r1_act);
            trace[r0][37] = F(r1_pc);
            trace[r0][38] = F(r1_ctl);
            trace[r0][39] = F(r1_imm);
            trace[r0][40] = F(e0_act);
            trace[r0][41] = F(e0_addr);
            trace[r0][42] = F(e0_val);
            trace[r0][43] = F(e1_act);
            trace[r0][44] = F(e1_addr);
            trace[r0][45] = F(e1_val);
            trace[r0][46] = F(m_rom0);
            trace[r0][47] = F(m_rom1);
            trace[r0][48] = F(e0_fv);
            trace[r0][49] = F(e0_ft);
            trace[r0][50] = F(e1_fv);
            trace[r0][51] = F(e1_ft);

            let mut s0 = st;
            let flags = r0_act + 2 * r1_act + 4 * e0_act + 8 * e1_act;
            let abs = [
                F(flags),
                F(r0_pc),
                F(r0_ctl),
                F(r0_imm),
                F(r1_pc),
                F(r1_ctl),
                F(r1_imm),
                F(e0_addr),
                F(e0_val),
                F(e1_addr),
                F(e1_val),
            ];
            for j in 0..11 {
                s0[j] = s0[j].add(abs[j]);
            }
            apply_me(&mut s0);
            for j in 0..T {
                s0[j] = sbox7(s0[j].add(RC_INIT[0][j]));
            }
            apply_me(&mut s0);
            trace[r0][16..32].copy_from_slice(&s0);
            for j in 0..T {
                s0[j] = sbox7(s0[j].add(RC_INIT[1][j]));
            }
            apply_me(&mut s0);
            let st_r1 = s0;

            // sub 1: S_in = st_r1, FR2 -> T0, FR3 -> T1, PR0..12 -> st_r2
            trace[r1][0..T].copy_from_slice(&st_r1);
            let mut s1 = st_r1;
            for j in 0..T {
                s1[j] = sbox7(s1[j].add(RC_INIT[2][j]));
            }
            apply_me(&mut s1);
            trace[r1][16..32].copy_from_slice(&s1);
            for j in 0..T {
                s1[j] = sbox7(s1[j].add(RC_INIT[3][j]));
            }
            apply_me(&mut s1);
            trace[r1][32..48].copy_from_slice(&s1);
            for k in 0..13 {
                let y = sbox7(s1[0].add(RC_INT[k]));
                trace[r1][48 + k] = y;
                s1[0] = y;
                apply_mi(&mut s1);
            }
            let st_r2 = s1;

            // sub 2: S_in = st_r2, T1 = st_r2, PR13..25 -> pr_st, FR4 -> T0, FR5 -> st_r3
            trace[r2][0..T].copy_from_slice(&st_r2);
            trace[r2][32..48].copy_from_slice(&st_r2);
            let mut s2 = st_r2;
            for k in 0..13 {
                let y = sbox7(s2[0].add(RC_INT[13 + k]));
                trace[r2][48 + k] = y;
                s2[0] = y;
                apply_mi(&mut s2);
            }
            for j in 0..T {
                s2[j] = sbox7(s2[j].add(RC_FINAL[0][j]));
            }
            apply_me(&mut s2);
            trace[r2][16..32].copy_from_slice(&s2);
            for j in 0..T {
                s2[j] = sbox7(s2[j].add(RC_FINAL[1][j]));
            }
            apply_me(&mut s2);
            let st_r3 = s2;

            // sub 3: S_in = st_r3, FR6 -> T0, FR7 -> st (next block or PROG_HASH_GL16)
            trace[r3][0..T].copy_from_slice(&st_r3);
            let mut s3 = st_r3;
            for j in 0..T {
                s3[j] = sbox7(s3[j].add(RC_FINAL[2][j]));
            }
            apply_me(&mut s3);
            trace[r3][16..32].copy_from_slice(&s3);
            for j in 0..T {
                s3[j] = sbox7(s3[j].add(RC_FINAL[3][j]));
            }
            apply_me(&mut s3);
            st = s3;
        }
        assert_eq!(
            [st[0], st[1], st[2], st[3], st[4]],
            stmt.prog_hash_gl16,
            "In-trace boot-hash output mismatch with stmt.prog_hash_gl16!"
        );

        if profile.use_p2 {
            let p2_n_blocks = profile.p2_n_blocks();
            let p2_start_row = profile.p2_start_row();
            assert_eq!(p2_call_idx, p2_calls.len());
            assert!(
                p2_calls.len() <= p2_n_blocks,
                "P2 calls {} > p2_n_blocks {}",
                p2_calls.len(),
                p2_n_blocks
            );
            for blk in 0..p2_n_blocks {
                let r_base = p2_start_row + 8 * blk;
                let r0 = r_base;
                let r1 = r_base + 1;
                let r2 = r_base + 2;
                let r3 = r_base + 3;
                let active = blk < p2_calls.len();

                let mut st_in = [F::ZERO; T];
                if active {
                    let ev = p2_calls[blk];
                    for i in 0..T {
                        st_in[i] = F(ev.r_vals[i] as u64);
                    }
                }
                trace[r0][0..T].copy_from_slice(&st_in);
                trace[r0][32] = DOMAIN_GUEST_P2;
                trace[r0][46] = F(active as u64);

                // sub 0: M_E(st_in + [DOMAIN_GUEST_P2, 0..0]), FR0 -> T0, FR1 -> st_r1
                let mut s0 = st_in;
                s0[0] = s0[0].add(DOMAIN_GUEST_P2);
                apply_me(&mut s0);
                for j in 0..T {
                    s0[j] = sbox7(s0[j].add(RC_INIT[0][j]));
                }
                apply_me(&mut s0);
                trace[r0][16..32].copy_from_slice(&s0);
                for j in 0..T {
                    s0[j] = sbox7(s0[j].add(RC_INIT[1][j]));
                }
                apply_me(&mut s0);
                let st_r1 = s0;

                // sub 1: FR2 -> T0, FR3 -> T1, PR0..12 -> st_r2
                trace[r1][0..T].copy_from_slice(&st_r1);
                let mut s1 = st_r1;
                for j in 0..T {
                    s1[j] = sbox7(s1[j].add(RC_INIT[2][j]));
                }
                apply_me(&mut s1);
                trace[r1][16..32].copy_from_slice(&s1);
                for j in 0..T {
                    s1[j] = sbox7(s1[j].add(RC_INIT[3][j]));
                }
                apply_me(&mut s1);
                trace[r1][32..48].copy_from_slice(&s1);
                for k in 0..13 {
                    let y = sbox7(s1[0].add(RC_INT[k]));
                    trace[r1][48 + k] = y;
                    s1[0] = y;
                    apply_mi(&mut s1);
                }
                let st_r2 = s1;

                // sub 2: PR13..25, FR4 -> T0, FR5 -> st_r3
                trace[r2][0..T].copy_from_slice(&st_r2);
                trace[r2][32..48].copy_from_slice(&st_r2);
                let mut s2 = st_r2;
                for k in 0..13 {
                    let y = sbox7(s2[0].add(RC_INT[13 + k]));
                    trace[r2][48 + k] = y;
                    s2[0] = y;
                    apply_mi(&mut s2);
                }
                for j in 0..T {
                    s2[j] = sbox7(s2[j].add(RC_FINAL[0][j]));
                }
                apply_me(&mut s2);
                trace[r2][16..32].copy_from_slice(&s2);
                for j in 0..T {
                    s2[j] = sbox7(s2[j].add(RC_FINAL[1][j]));
                }
                apply_me(&mut s2);
                let st_r3 = s2;

                // sub 3: FR6 -> T0, FR7 -> s_perm
                trace[r3][0..T].copy_from_slice(&st_r3);
                let mut s3 = st_r3;
                for j in 0..T {
                    s3[j] = sbox7(s3[j].add(RC_FINAL[2][j]));
                }
                apply_me(&mut s3);
                trace[r3][16..32].copy_from_slice(&s3);
                for j in 0..T {
                    s3[j] = sbox7(s3[j].add(RC_FINAL[3][j]));
                }
                apply_me(&mut s3);
                let s_perm = [s3[0], s3[1], s3[2], s3[3]];

                if active {
                    let ev = p2_calls[blk];
                    let s_out = [
                        s_perm[0].add(st_in[0]).add(DOMAIN_GUEST_P2),
                        s_perm[1].add(st_in[1]),
                        s_perm[2].add(st_in[2]),
                        s_perm[3].add(st_in[3]),
                    ];
                    let ts_call = 4 * ev.clk;
                    let ts_r = ts_call + 1;
                    let ts_w = ts_call + 2;
                    for g in 0..4 {
                        let rg = r_base + 4 + g;
                        trace[rg][0..4].copy_from_slice(&s_perm);
                        trace[rg][4..8].copy_from_slice(&s_out);
                        trace[rg][8] = F((ev.in_ptr + 16 * (g as u32)) as u64);
                        trace[rg][9] = F((ev.out_ptr + 8 * (g as u32)) as u64);
                        trace[rg][10] = F(ts_call as u64);
                        trace[rg][11] = F::ONE;
                        for j in 0..4 {
                            trace[rg][12 + j] = F(ev.r_vals[4 * g + j] as u64);
                            trace[rg][16 + j] = F(ev.r_prev_ts[4 * g + j] as u64);
                            let r_dt = ts_r - ev.r_prev_ts[4 * g + j] - 1;
                            trace[rg][C_X0 + j] = F((r_dt >> 8) as u64);
                        }
                        for j in 0..2 {
                            trace[rg][20 + j] = F(ev.w_prev_ts[2 * g + j] as u64);
                            trace[rg][22 + j] = F(ev.w_old_vals[2 * g + j] as u64);
                            let w_dt = ts_w - ev.w_prev_ts[2 * g + j] - 1;
                            trace[rg][C_U0 + j] = F((w_dt >> 8) as u64);
                        }
                        let lo = ev.out_vals[2 * g];
                        let hi = ev.out_vals[2 * g + 1];
                        debug_assert_eq!(s_out[g].0, (lo as u64) | ((hi as u64) << 32));
                        set_bytes(&mut trace[rg], C_A0, lo);
                        set_bytes(&mut trace[rg], C_B0, hi);
                        let is_hi_max = hi == 0xFFFF_FFFF;
                        trace[rg][24] = F(is_hi_max as u64);
                        trace[rg][25] = if is_hi_max {
                            F::ZERO
                        } else {
                            F(hi as u64).sub(F(0xFFFF_FFFF)).inv()
                        };
                    }
                } else {
                    for g in 0..4 {
                        let rg = r_base + 4 + g;
                        trace[rg][0..4].copy_from_slice(&s_perm);
                    }
                }
            }
        }
    } else {
        let elf = elf_opt.expect("non-chunk build_rv32im_trace requires elf");
        let elf_max_addr = stmt.elf_init.last().unwrap().0;
        // Legacy / rt_elf mode: all ELF init words on rows 32..32+n_elf_init-1, then extra RAM
        let mut ram_slots: Vec<(u32, u32, u32)> = Vec::new();
        for &(addr, _init_val) in &stmt.elf_init {
            ram_slots.push((addr, ram_vals[&addr], ram_ts[&addr]));
        }
        for (&addr, &val) in &ram_vals {
            if !elf.init_words.contains_key(&addr) {
                assert!(
                    addr > elf_max_addr && (addr & 3) == 0,
                    "Extra RAM word 0x{:08x} must be aligned and > elf_max_addr 0x{:08x}",
                    addr,
                    elf_max_addr
                );
                ram_slots.push((addr, val, ram_ts[&addr]));
            }
        }
        assert!(
            32 + ram_slots.len() <= n_exec,
            "RAM slots {} + 32 exceeds n_exec {}",
            ram_slots.len(),
            n_exec
        );
        for (k, &(addr, fin_v, fin_t)) in ram_slots.iter().enumerate() {
            let r = 32 + k;
            trace[r][C_RAM_ACTIVE] = F::ONE;
            trace[r][C_RAM_ADDR] = F(addr as u64);
            trace[r][C_FIN_VAL] = F(fin_v as u64);
            trace[r][C_FIN_TS] = F(fin_t as u64);
        }

        // Compute ram_step_hi & count T_U8 for ram_step_lo/hi on active extra-RAM transitions
        let first_extra = 32 + stmt.elf_init.len();
        for r in (first_extra - 1)..(n_exec - 1) {
            if trace[r + 1][C_RAM_ACTIVE] == F::ONE {
                let a_cur = trace[r][C_RAM_ADDR].0;
                let a_nxt = trace[r + 1][C_RAM_ADDR].0;
                assert!(a_nxt > a_cur && (a_nxt - a_cur) % 4 == 0);
                let step = (a_nxt - a_cur) / 4 - 1;
                assert!(
                    step < 65536,
                    "Extra RAM address jump {} words exceeds 16-bit step bound (0x{:x} -> 0x{:x})",
                    step, a_cur, a_nxt
                );
                trace[r][C_RAM_STEP_HI] = F(step >> 8);
                add_u8_fn(&mut cnt_u8, (step & 0xff) as u32);
                add_u8_fn(&mut cnt_u8, (step >> 8) as u32);
            }
        }
    }

    // Write table supply multiplicities
    for i in 0..256 {
        trace[i][C_M_U8] = F(cnt_u8[i]);
        trace[i][C_M_XOR4] = F(cnt_xor4[i]);
        trace[i][C_M_SHAMT] = F(cnt_shamt[i]);
    }
    if !profile.use_boot_hash {
        for (i, &c_rom) in cnt_rom.iter().enumerate() {
            trace[i][C_M_ROM] = F(c_rom);
        }
    }
    if profile.use_boot_hash && profile.use_p2 && profile.is_zk() {
        // Initialize unblinded Pair C address offset (`col[47] = col[9] + 4 = 4`) on `is_blind_gkr` rows
        // so even an unblinded trace passes `verify_trace_direct` before `apply_b2_blinding` randomizes it.
        let blind_start = profile.blind_start_row();
        for r in blind_start..(blind_start + profile.n_blind() / 2) {
            trace[r][47] = F(4);
        }
    }

    trace
}

/// Apply Critic 1's Full Dual-Half B2 Zero-Knowledge blinding to the top `N_BLIND` rows (`N_EXEC .. N_ROWS - 1`):
/// - First `N_BLIND / 2` rows (`is_blind_gkr == 1`): copy `(A0, A1, A2) -> (B0, B1, B2)` so Group 3 (left half)
///   emits `+1 / d_r` and Group 15 (right half) emits `-1 / d_r` with identical fresh uniform random `d_r in EF`!
///   Exact cancellation `+1/d_r - 1/d_r == 0`, while blinding BOTH `pl0/ql0` and `pr0/qr0` uniformly over `EF`!
/// - Last `N_BLIND / 2` rows (`is_blind_gkr == 0`): keep ALL 64 columns (including `(A0..A2)` and `(B0..B2)`)
///   independent fresh uniform random, emitting `0 / d_L` in Group 3 and `0 / d_R` in Group 15 so `ql0`, `qr0`,
///   and `ql0 / qr0` are ALL independently uniform over `EF \ {0}`!
pub fn apply_b2_blinding(trace: &mut [[F; N_COLS]], profile: Rv32Profile, rand_vals: &[F]) {
    if !profile.is_zk() {
        return;
    }
    let blind_start = profile.blind_start_row();
    let n_blind = profile.n_blind();
    let gkr_blind_rows = n_blind / 2;
    assert!(rand_vals.len() >= n_blind * N_COLS);

    let mut cursor = 0usize;
    for r in blind_start..(blind_start + n_blind) {
        for c in 0..N_COLS {
            trace[r][c] = rand_vals[cursor];
            cursor += 1;
        }
    }
    if profile.use_boot_hash && profile.use_p2 {
        // Stage 5 4-Quadrant B2 Blinding (Pairs A, B, C spanning Q0..Q3, ZERO new tags, ZERO degree increase!):
        //   Pair A (Q0 <-> Q1, TAG_ROM): G0[1] (+, col[33..36]) <-> G6[0] (-, col[37..40])
        //   Pair B (Q2 <-> Q3, TAG_RAM): G10[0] (+, col[44,50,51]) <-> G15[0] (-, col[9,22,20])
        //   Pair C (Q0 <-> Q3, TAG_RAM): G1[3] (+, col[47], a_word(27..31), col[48]) <-> G15[1] (-, col[9]+4, col[23], col[21])
        for r in blind_start..(blind_start + gkr_blind_rows) {
            // Pair A
            trace[r][37] = trace[r][33];
            trace[r][38] = trace[r][34];
            trace[r][39] = trace[r][35];
            // Pair B
            trace[r][44] = trace[r][9];
            trace[r][50] = trace[r][22];
            trace[r][51] = trace[r][20];
            // Pair C
            trace[r][47] = trace[r][9].add(F(4));
            trace[r][48] = trace[r][21];
            let a_word = trace[r][C_A0]
                .add(trace[r][C_A0 + 1].mul(F(256)))
                .add(trace[r][C_A0 + 2].mul(F(65536)))
                .add(trace[r][C_A0 + 3].mul(F(16777216)));
            trace[r][23] = a_word;
        }
    } else {
        // Legacy Stage 3 Dual-Half B2 Blinding: Group 3 (A0..A2) <-> Group 15 (B0..B2)
        for r in blind_start..(blind_start + gkr_blind_rows) {
            trace[r][C_B0] = trace[r][C_A0];
            trace[r][C_B0 + 1] = trace[r][C_A0 + 1];
            trace[r][C_B0 + 2] = trace[r][C_A0 + 2];
        }
    }
}

// ===================================================================== Direct Verifier & Degree Audit

/// Verify EVERY row's AIR constraints (== 0) AND GKR-LogUp grand sum (== 0, all denoms != 0).
pub fn verify_trace_direct(trace: &[[F; N_COLS]], stmt: &PublicStatement) -> Result<(), String> {
    let profile = stmt.profile;
    let n_rows = profile.n_rows();
    let l = profile.log_rows;
    if trace.len() != n_rows {
        return Err(format!("trace len {} != {}", trace.len(), n_rows));
    }

    let gamma = EF([F(0x1111_2222_3333_4444), F(0x5555_6666_7777_8888), F(0x9999_AAAA_BBBB_CCCC)]);
    let beta = EF([F(0x1357_9BDF_2468_ACE0), F(0x0FED_CBA9_8765_4321), F(0xCAFE_BABE_DEAD_BEEF)]);
    let alpha = EF([F(0x0123_4567_89AB_CDEF), F(0x2468_ACE0_1357_9BDF), F(0xDEAD_C0DE_1234_5678)]);

    let pub_tabs = PublicRowTables::build(stmt, gamma);

    // 1. Row-by-row AIR check
    for r in 0..n_rows {
        let mut xb = vec![EF::ZERO; l];
        for b in 0..l {
            if (r >> b) & 1 == 1 {
                xb[b] = EF::ONE;
            }
        }
        let rc = eval_row_coords_ext(&xb, profile.use_boot_hash, profile.use_p2, profile.use_chunk);
        let mut col_ef = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col_ef[c] = EF::from_base(trace[r][c]);
        }
        let nr = shift_row(r, n_rows);
        let mut next_full = [EF::ZERO; N_NEXT_BOOT];
        for j in 0..N_NEXT_BOOT {
            next_full[j] = EF::from_base(trace[nr][NEXT_COLS_BOOT[j]]);
        }
        let pr = pub_tabs.at_row(r);
        let v = eval_rv32im_air_ext(
            &rc,
            &col_ef,
            &next_full,
            &pr,
            stmt.pc_init,
            stmt.exit_code,
            stmt.elf_max_addr,
            stmt.elf_init.len() as u32,
            &stmt.prog_hash_gl16,
            alpha,
            profile.forbid_trap(),
            profile.use_boot_hash,
            profile.use_p2,
            stmt.chunk.as_ref(),
        );
        if v != EF::ZERO {
            return Err(format!("AIR constraint failed at row {} (pc=0x{:08x})", r, trace[r][C_PC].0));
        }
    }

    // 2. GKR-LogUp grand sum check
    let (p_leaves, q_leaves) = build_gkr_leaves(trace, &pub_tabs, profile, gamma, beta);
    let mut grand = EF::ZERO;
    for i in 0..p_leaves.len() {
        if q_leaves[i] == EF::ZERO {
            return Err(format!("GKR leaf {} has zero denominator", i));
        }
        grand = grand.add(p_leaves[i].mul(q_leaves[i].inv()));
    }
    if grand != EF::ZERO {
        return Err("GKR-LogUp grand sum != 0".into());
    }

    Ok(())
}

/// Empirically verify that the batched Zerocheck integrand `eq_tau * AIR + kappa * eq_lu * LEAF`
/// has individual degree `<= DEG_ZC` (8) in EVERY row variable `x_b` (9th finite difference == 0!).
pub fn verify_zerocheck_degree(trace: &[[F; N_COLS]], stmt: &PublicStatement) -> Result<(), String> {
    let profile = stmt.profile;
    let l = profile.log_rows;
    let n = profile.n_rows();

    let gamma = EF([F(11), F(22), F(33)]);
    let beta = EF([F(44), F(55), F(66)]);
    let alpha = EF([F(77), F(88), F(99)]);
    let lambda = EF([F(101), F(202), F(303)]);
    let kappa = EF([F(404), F(505), F(606)]);
    let r_group = [EF::from_base(F(3)), EF::from_base(F(5)), EF::from_base(F(7)), EF::from_base(F(11))];
    let tau: Vec<EF> = (0..l).map(|i| EF([F(13 + i as u64), F(29), F(41)])).collect();
    let r_lu: Vec<EF> = (0..l).map(|i| EF([F(53 + i as u64), F(67), F(71)])).collect();
    let base_pt: Vec<EF> = (0..l).map(|i| EF([F(83 + i as u64), F(97), F(103)])).collect();

    // Precompute column & next MLEs
    let deg_zc = profile.deg_zc();
    let eval_at = |pt: &[EF]| -> EF {
        let eq_pt = build_eq_table(pt);
        let mut col = [EF::ZERO; N_COLS];
        let mut next_full = [EF::ZERO; N_NEXT_BOOT];
        for r in 0..n {
            let w = eq_pt[r];
            for c in 0..N_COLS {
                col[c] = col[c].add(w.scale(trace[r][c]));
            }
            let nr = shift_row(r, n);
            for j in 0..N_NEXT_BOOT {
                next_full[j] = next_full[j].add(w.scale(trace[nr][NEXT_COLS_BOOT[j]]));
            }
        }
        let next4 = [next_full[0], next_full[1], next_full[16], next_full[17]];
        let rc = eval_row_coords_ext(pt, profile.use_boot_hash, profile.use_p2, profile.use_chunk);
        let pr = eval_pub_row_at_point(stmt, pt, gamma);
        let eq_t = crate::gkr4_logup::eval_eq(&tau, pt);
        let eq_l = crate::gkr4_logup::eval_eq(&r_lu, pt);
        let air_v = eval_rv32im_air_ext(
            &rc,
            &col,
            &next_full,
            &pr,
            stmt.pc_init,
            stmt.exit_code,
            stmt.elf_max_addr,
            stmt.elf_init.len() as u32,
            &stmt.prog_hash_gl16,
            alpha,
            profile.forbid_trap(),
            profile.use_boot_hash,
            profile.use_p2,
            stmt.chunk.as_ref(),
        );
        let leaf_v = eval_rv32im_leaf_combined_ext(
            &rc,
            &col,
            &next4,
            &pr,
            gamma,
            beta,
            &r_group,
            lambda,
            profile.use_rt_elf,
            profile.use_boot_hash,
            profile.use_p2,
            profile.use_chunk,
        );
        eq_t.mul(air_v).add(kappa.mul(eq_l.mul(leaf_v)))
    };

    // Check (deg_zc + 1)-th finite difference along EVERY row variable x_0..x_{l-1}!
    for b in 0..l {
        let mut ys = vec![EF::ZERO; deg_zc + 2];
        for t in 0..(deg_zc + 2) {
            let mut pt = base_pt.clone();
            pt[b] = EF::from_base(F(t as u64));
            ys[t] = eval_at(&pt);
        }
        let mut d = ys;
        for _ in 0..(deg_zc + 1) {
            let mut nd = Vec::with_capacity(d.len() - 1);
            for i in 0..(d.len() - 1) {
                nd.push(d[i + 1].sub(d[i]));
            }
            d = nd;
        }
        if d[0] != EF::ZERO {
            return Err(format!("Zerocheck degree exceeded DEG_ZC={} in var x_{}", deg_zc, b));
        }
    }
    Ok(())
}

pub fn self_test() {
    assert_eq!(F(4).mul(F(INV_4)), F::ONE);
    assert_eq!(F(16).mul(F(INV_16)), F::ONE);
}
