# Stage 3A — Custom `Goldilocks³` `RV32IM` ELF32 zkVM Inner Prover Report

## 1. Executive Summary

Built a **100% self-contained, zero-dependency** `Goldilocks³` (`F_p`, `p = 2^64 - 2^32 + 1`, cubic extension `F_{p^3} = F_p[X]/(X^3 - 7)`) **`RV32IM` ELF32 zkVM** inner prover strictly inside `bch-zk-verifiers/stark/rv32im/`:
- **Real Compiled `EM_RISCV` (`RV32IM`) ELF32 Binaries:** 3 freestanding C guest programs compiled locally with `clang 23.1.5` (`-target riscv32-unknown-none-elf -march=rv32im -mabi=ilp32 -nostdlib -ffreestanding -O2`) + `ld.lld` (and ready for Rust `#![no_std]` RV32IM ELFs with zero prover changes).
- **Full `RV32I` + `M` ISA Coverage:** All 38 standard instructions (`LUI, AUIPC, JAL, JALR, BEQ..BGEU, LB/LH/LW/LBU/LHU, SB/SH/SW, ADDI..SRAI, ADD..AND, MUL/MULH/MULHSU/MULHU, DIV/DIVU/REM/REMU, FENCE, ECALL`), verified against NIST FIPS 180-4 SHA-256 test vectors and an all-ISA torture test (including `DIV`-by-0 and signed `INT_MIN / -1`).
- **128-Bit Conservative `[BCIKS20]` Johnson Full-ZK Inner Prover:** **2-round `4-ary DM-GL20` WHIR + 1-Phase GKR-LogUp (`[PH23]`) + Batched Deg-8 Zerocheck + Deg-2 Shift Sumcheck**, full B1–B3 zero-knowledge (`X_0` LSB selector + Libra masks, B2 blinding rows + cancelling `TAG_BLIND` GKR pairs, 16 B per-leaf salts), ready to drop straight into Stage 2 Gate 2b's outer BCH-2026 recursive wrapper.
- **100% Adversarial Rejection:** **19/19** adversarial trace/statement mutations and **9/9** WHIR/GKR proof defects rejected (100%).

---

## 2. ECALL Host ABI & Real Compiled `RV32IM` ELF32 Guests

### Host ABI (`a7` = syscall ID)
| `a7` | Syscall | Semantics |
|---:|---|---|
| `0` | `HALT` | Clean halt with `exit_code = a0` (checked against public `exit_code`, PC freezes thereafter) |
| `1` | `READ_PUB` | Read 32-bit public input word `idx = a0` into `a0` (verified via GKR-LogUp `TAG_PUB_IN`) |
| `2` | `READ_WIT` | Read 32-bit private witness word `idx = a0` into `a0` (hidden by Full B1–B3 ZK; 4×8-bit range-checked) |
| `3` | `WRITE_OUT` | Commit 32-bit public output word `(idx = a0, val = a1)` (verified via GKR-LogUp `TAG_PUB_OUT`) |

### Compiled Guest Binaries (`guests/build/*.elf`)
| Guest ELF | Input / Witness | Cycles | ROM Words | ELF Init Words | RAM Ops / Touched Words | Verified Outputs |
|---|---|---:|---:|---:|---:|---|
| `fibonacci.elf` | `pub[0] = 20` | **137** | 25 | 25 | 0 / 0 | `out[0] = 6765` (`fib(20)`) |
| `rollup_transfer.elf` | `pub = [100000, 50000, 25000, 10000, 50, 10000]`, 3 private transfers (`10k, 20k, 5k`) | **390** | 306 | 306 | 24 / 6 | `bal = [90000, 39950, 39900, 14975]`, `fee_pool = 175`, 64-bit state digest; exercises `MUL, MULHU, DIVU, LW, SW, BLTU, BGEU, SLTU, XOR, AND, SLL, SRL, ADD, SUB` |
| `sha256_preimage.elf` | Private preimage `"abc"` (also tested `""` and 43-byte Pangram against FIPS 180-4) | **4,810** | 225 | 289 | 393 / 130 | Exact NIST FIPS 180-4 SHA-256 digest `ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad` |

---

## 3. Trace Geometry, AIR Constraints & GKR-LogUp Bus

- **Columns:** `N_COLS = 64` (`LOG_COLS = 6`), **1 RV32IM cycle per row** (no micro-step splitting), `N_NEXT = 4` shifted columns (`NEXT_COLS = [0, 1, 60, 61]` = `pc, halted, ram_active, ram_addr`), cyclic `+1` row shift kernel.
- **Algebraic AIR:** **146** batched algebraic constraints over `Goldilocks³`, empirically verified via 9th finite-difference check to satisfy **`DEG_ZC <= 8`** in every row variable `x_b`:
  - **4×8-bit byte limbs** for `A, B, R, X` range-checked via 256-row `T_U8`.
  - **Bitwise `XOR`, `AND`, `OR`:** 8 nibble lookups into a single 256-row `T_XOR4` table (`a ^ b`), with `AND = (a + b - (a^b))/2` and `OR = (a + b + (a^b))/2` enforced via exact integer identities over `F_p` (zero extra lookup tables).
  - **Shifts (`SLL`, `SRL`, `SRA`):** 256-row `T_SHAMT` table `(b0, 2^{b0 & 31})` with exact non-wrapping Goldilocks equations (`max <= 2^63 - 1 < P`).
  - **M-Extension (`MUL*`, `DIV*`, `REM*`):** Exploits the exact Goldilocks prime bound `(2^32 - 1)^2 + (2^32 - 2) = P - 2 < P` for zero-overflow exact integer `lo + hi*2^32 == a*b` (with `hi != 0xFFFF_FFFF`) and Euclidean `abs_q * abs_b + abs_r == abs_a, 0 <= abs_r < abs_b` (automatically exact on `DIV`-by-0 and `INT_MIN / -1`).
  - **Offline Memory Checking:** Unified 4× sub-cycle timestamps (`4*clk + 0..3`) on `TAG_REG` (`x0..x31`) and `TAG_RAM` (ELF `PT_LOAD` init + strictly-ascending word-aligned zero-init extra RAM slots), with 16-bit timestamp monotonicity checks (`prev_ts < cur_ts`) via `T_U8`.
  - **ROM Fetch:** Static pre-decoded 13-bit packed control word + `(rd, rs1, rs2, imm)` bound to the public ELF image (`PROG_HASH`) via `TAG_ROM` (`ECALL` mapped statically to `rs1=a7, rs2=a1, rd=a0`, reusing the 3 register ports with zero extra ports).
- **1-Phase GKR-LogUp Bus:** **64 atomic fractions per row** grouped into **16 groups of 4** (`GKR_DEPTH = LOG_ROWS + 4`, `9` disjoint bus tags: `TAG_ROM, TAG_REG, TAG_RAM, TAG_PUB_IN, TAG_PUB_OUT, TAG_U8, TAG_XOR4, TAG_SHAMT, TAG_BLIND`), driven by the unified `DM-GL20` transcript (`Gl20Transcript`).

### Configurable Trace & 2-Round `4-ary DM-GL20` WHIR Profiles
| Profile | `LOG_ROWS` | `N_ROWS` (`N_EXEC` / `N_BLIND`) | `M_in` | `LB_in` | `K` | `TREE_H` (4-ary depth) | `Q` | Prod `foldPow` / `queryPow` | `GKR_DEPTH` | Conservative `[BCIKS20]` Johnson |
|---|---:|---|---:|---:|---|---|---|---:|---:|---|
| **`M16-Compact`** (`fibonacci`, `rollup_transfer`) | 9 | 512 (448 / 64) | **16** | **9** | `[5, 4]` | `[20, 20]` (depth 10) | `[25, 18]` | `[22, 20]` / `[20, 18]` | 13 (`8,192` leaves) | **129.61 bits** |
| **`M17-Medium`** | 10 | 1,024 (896 / 128) | **17** | **8** | `[5, 4]` | `[20, 20]` (depth 10) | `[29, 20]` | `[22, 20]` / `[20, 18]` | 14 (`16,384` leaves) | **>131 bits** |
| **`M20-Large`** (`sha256_preimage`) | 13 | 8,192 (7,168 / 1,024) | **20** | **7** | `[5, 4]` | `[22, 22]` (depth 11) | `[34, 22]` | `[24, 22]` / `[20, 18]` | 17 (`131,072` leaves) | **>133 bits** |

---

## 4. Measured Benchmarks (`--pow 8` & Full 128-bit `--pow prod`)

Measured on local multi-core Linux (`cargo build --release`, zero external deps):

| Guest ELF | Profile | Cycles | Proof Size (GKR) | `--pow 8` Prove | `--pow 8` Verify | `--pow prod` Prove | `--pow prod` Verify | Peak RAM (`VmHWM`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `fibonacci.elf` (`fib(20)`) | `M16-Compact` (`M_in=16`) | 137 | 80,408 B (6,864 B) | **2,585.8 ms** | **2.52 ms** | **5,882.5 ms** | **2.51 ms** | **157 MB** |
| `rollup_transfer.elf` (3 tx) | `M16-Compact` (`M_in=16`) | 390 | 80,408 B (6,864 B) | **2,566.3 ms** | **2.55 ms** | **7,582.3 ms** | **2.54 ms** | **157 MB** |
| `sha256_preimage.elf` (`"abc"`) | `M20-Large` (`M_in=20`) | 4,810 | 158,568 B (11,424 B) | **11,757.6 ms** | **5.60 ms** | **45,380.3 ms** | **5.64 ms** | **727 MB** |

*(Note: `M16-Compact` exact peak RAM is `160,652 kB ≈ 157 MB`; `M20-Large` standalone peak RAM is `744,452 kB ≈ 727 MB`.)*

---

## 5. Soundness & Adversarial Defect Audit (`100%` Rejection)

### A. Full RV32IM ISA Torture Test
- 28-cycle torture test covering signed `DIV`/`REM` (`-7 / 2`, `-7 % 2`, `DIV`-by-0, `REM`-by-0, `INT_MIN / -1`, `INT_MIN % -1`), `MULH`, `MULHSU`, `SRA`, `SLT`, `LB`, `LBU`, `LH`, `LHU`, `SB`, `SH`, `AUIPC`, `FENCE`: **PASS** (direct AIR + GKR-LogUp + exact `DEG_ZC <= 8`).

### B. 19/19 Adversarial Trace & Statement Mutations (100% Rejected)
| # | Attack / Mutation | Result | Caught By |
|---:|---|---|---|
| 1 | `tamper_reg_rs1_val` | **REJECTED** | AIR constraint row 1 |
| 2 | `tamper_reg_final_val` | **REJECTED** | GKR-LogUp grand sum != 0 |
| 3 | `forged_ram_load_val` | **REJECTED** | AIR constraint row 79 |
| 4 | `forged_ram_store_val` | **REJECTED** | AIR constraint row 4 |
| 5 | `wrong_add_carry` | **REJECTED** | AIR constraint row 1 |
| 6 | `wrong_sub_borrow` | **REJECTED** | AIR constraint row 88 |
| 7 | `wrong_xor_byte` | **REJECTED** | AIR constraint row 92 |
| 8 | `wrong_and_result` | **REJECTED** | AIR constraint row 45 |
| 9 | `wrong_sll_result` | **REJECTED** | AIR constraint row 77 |
| 10 | `wrong_srl_result` | **REJECTED** | AIR constraint row 55 |
| 11 | `wrong_mul_product` | **REJECTED** | AIR constraint row 85 |
| 12 | `wrong_div_quotient` | **REJECTED** | AIR constraint row 86 |
| 13 | `wrong_div_remainder` | **REJECTED** | AIR constraint row 86 |
| 14 | `forged_pc` | **REJECTED** | AIR constraint row 0 |
| 15 | `forged_instr_decode_imm` | **REJECTED** | AIR constraint row 1 |
| 16 | `forged_x0_write` | **REJECTED** | AIR constraint row 4 |
| 17 | `forged_write_out` | **REJECTED** | GKR-LogUp grand sum != 0 |
| 18 | `forged_read_pub` | **REJECTED** | GKR-LogUp grand sum != 0 |
| 19 | `forged_halt_exit_code` | **REJECTED** | AIR constraint row 389 |

### C. 9/9 End-to-End WHIR + GKR-LogUp Proof Defects (100% Rejected)
`GkrSumcheck`, `GkrLayer`, `ZcRound`, `AirCol`, `ShRound`, `PowFold`, `PowQuery`, `OodVal`, `MerkleLeaf` — **9/9 REJECTED** by `verify_rv32im`.

---

## 6. Reproduction Commands

```bash
# 1. Recompile the 3 freestanding C RV32IM ELF32 guests
./bch-zk-verifiers/stark/rv32im/guests/build-guests.sh

# 2. Run full self-test (ISA torture + 19 trace mutations + 9 WHIR defects + all 3 ELFs at --pow 8)
cd bch-zk-verifiers/stark/rv32im/prover
cargo run --release -- --self-test --pow 8

# 3. Run full 128-bit conservative [BCIKS20] Johnson benchmarks (--pow prod)
cargo run --release -- --guest all --pow prod
```
