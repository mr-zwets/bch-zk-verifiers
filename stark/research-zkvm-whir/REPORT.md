# Frontier 3B: 1-Transaction General-Program Post-Quantum zkVM Verifier on BCH-2026 (`MiniVM-v1` / `CashVM-ZKVM`)

> **Headline Result:** Unmodified **Bitcoin Cash 2026 (CashVM)** natively verifies a **128-bit post-quantum, full zero-knowledge proof** of an **arbitrary general-purpose register VM program** (`MiniVM-v1`) in **1 single standard transaction of `38,222 B`** (`5` inputs, `maxUnl = 9,610 B <= 10,000 B`, `maxOp = 96.68% < 98%` on patched BCHN `libauth`, `hashIters = 1,670–1,680`).
>
> The **exact same on-chain CashVM verifier bytecode** (`R.hex` = `70 B` P2S locking script + `blob1.hex` = `9,558 B` compacted code blob — **zero hardcoded program constants**) verifies both a **Multi-Step Rollup Balance-Transfer & State-Transition program** (with private witness amounts, conservation, range checks, and Goldilocks `x^7` state-root folding bound to a CashToken NFT commitment via `CTX`) and an **Iterated Fibonacci + Algebraic Digest program** across all 4 BCH-2026 VMs (`bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched`).

---

## 1. Architecture & `MiniVM-v1` ISA

`MiniVM-v1` is a programmable 8-register Goldilocks (`p = 2^64 - 2^32 + 1`) zkVM arithmetized for **1-round stacked-MLE WHIR** (`Goldilocks^3` + SHA-256, `M0 = 13`, Tree 0 only):

### Public Statement & Cryptographic Program Binding
Every proof binds a 128-byte public statement absorbed directly into the initial domain-separated SHA-256 Fiat-Shamir transcript:
```
STATEMENT (128 B) = PROG_HASH (32 B) || STATE_IN (32 B) || STATE_OUT (32 B) || CTX (32 B)
```
- **`PROG_HASH`** (`32 B`): `SHA256(PROG_BYTES)` committing to an arbitrary 32-instruction program ROM (`PROG_BYTES = PROG_CTL[32 × u16] || PROG_IMM[32 × u64] = 320 B`). Separating `PROG_CTL` (`op + 16*dst + 128*src in [0, 1023]`) from `PROG_IMM` (`< p`) makes instruction decode **100% injective with zero modular wraparound attack** while allowing arbitrary full 64-bit Goldilocks immediates (including `p - 1` for `-1 mod p` and full S-box domain constants).
- **`STATE_IN`** (`4 × F`, `32 B`): Initial architectural registers `r0..r3` at `clk = 0` (`r4..r7 = 0`, `pc = 0`, `halted = 0`).
- **`STATE_OUT`** (`4 × F`, `32 B`): Final halted registers `r0..r3` at `clk = 63` (enforcing `is_op[HALT] == 1`).
- **`CTX`** (`4 × < 2^56`, `32 B`): On-chain BCH-2026 transaction output commitment (`OP_OUTPUTVALUE`, `OP_OUTPUTTOKENCATEGORY`, `OP_OUTPUTTOKENCOMMITMENT`, `OP_OUTPUTTOKENAMOUNT`, `OP_OUTPUTBYTECODE`), cryptographically locking L2 rollup bridge UTXOs / CashToken NFT commitments to `STATE_IN -> STATE_OUT`.

### Opcodes (13 Valid Opcodes, `13..15` Algebraically Forbidden)

| Op | Mnemonic | Semantics | Algebraic Constraints (in `EVAL_MINIVM_AIR`) |
|----|----------|-----------|----------------------------------------------|
| `0` | `HALT` | Freeze VM state (`halted' = 1`, `pc' = pc`, regs frozen) | `res = val_dst`, `pc' = pc`, `halted' = 1` |
| `1` | `ADD dst, src` | `r[dst] = r[dst] + r[src]` | `res = val_dst + val_src` |
| `2` | `SUB dst, src` | `r[dst] = r[dst] - r[src]` | `res = val_dst - val_src` |
| `3` | `MUL dst, src` | `r[dst] = r[dst] * r[src]` | `res = val_dst * val_src` |
| `4` | `ADDI dst, imm` | `r[dst] = r[dst] + imm` | `res = val_dst + imm` |
| `5` | `MOV dst, src` | `r[dst] = r[src]` | `res = val_src` |
| `6` | `MOVI dst, imm` | `r[dst] = imm` | `res = imm` |
| `7` | `EQZ dst, src` | `r[dst] = (r[src] == 0 ? 1 : 0)` | `val_src * is_zero = 0`, `val_src * aux = 1 - is_zero`, `res = is_zero` |
| `8` | `JNZ src, imm` | If `r[src] != 0` jump `pc' = imm`, else `pc + 1` | `val_src * is_zero = 0`, `val_src * aux = 1 - is_zero`, `pc' = is_zero*(pc+1) + (1-is_zero)*imm` |
| `9` | `WIT dst` | Load private witness into `r[dst]` (hidden by ZK!) | `res` free witness (validated by subsequent program checks) |
| `10` | `ASSERT_Z src` | Assert `r[src] == 0` | `val_src = 0`, `res = val_dst` |
| `11` | `SHR2 dst, src` | 2-bit range-check shift `r[dst] = floor(r[src] / 4)` | `d = val_src - 4*res`: `aux = d*(d-1)` and `aux*(d-2)*(d-3) = 0` (`d in {0,1,2,3}`) |
| `12` | `MIX dst, src, imm` | Goldilocks `x^7` S-box sponge round (`gcd(7, p-1) = 1`) | `t = val_dst + val_src + imm`: `aux = t^3`, `res = aux^2 * t + val_dst` |

---

## 2. Execution Trace & 62-Constraint AIR (`M0 = 13`)

- **Trace Geometry:** `N_ROWS = 128` (`LOG_ROWS = 7`: rows `0..63` = 64 active VM cycles, rows `64..127` = 64 uniform random B2 blinding rows) × `N_COLS = 32` (`LOG_COLS = 5`) = `4,096` witness cells + `4,096` randomizer cells on `X_0 = 1` = `2^13 = 8,192` cells (`M0 = 13`).
- **Columns (`0..31`):**
  - `0..7`: `r0..r7` (shifted)
  - `8..10`: `pc`, `clk`, `halted` (shifted -> `N_NEXT = 11`, contiguous `NEXT_COLS = 0..10`)
  - `11..15`: `pc0..pc4` (5 boolean bits for 32-instruction ROM lookup via `eq5`)
  - `16..19`: `op0..op3` (4 boolean opcode bits -> `eq4` selectors `is_op[0..15]`)
  - `20..25`: `dst0..dst2`, `src0..src2` (3-bit register addresses -> `eq3` selectors + `mux8`)
  - `26..31`: `imm`, `val_dst`, `val_src`, `res`, `aux`, `is_zero`
- **Shift Bijection `T`:** `T(row) = (row & 64) | ((row + 1) & 63)` — cyclic on `0..63` and independently cyclic on the B2 blinding half `64..127`. Its MLE `EVAL_SHIFT_T(x, y) = eq(x_6, y_6) * inc6(x[0..6], y[0..6])` evaluates in 6 carry-chain steps (`610,899` op-cost on CashVM).
- **Zerocheck Degree (`DEG_ZC = 8`):** `tau` spans the 6 step bits `r[0..6]`, while `is_wit = 1 - r[6]` gates out B2 blinding rows `64..127`. Because `eq(tau, r[0..6])` and `(1 - r[6])` live on disjoint variables, every non-transition constraint up to witness degree 7 (including `MIX` `t^3`/`aux^2*t` and `SHR2` `aux*(d-2)*(d-3)`) and every transition constraint up to witness degree 6 (`not_last * (pc' - pc_target)`) stays within exact individual degree `DEG_ZC = 8`.
- **Single-Cell Tightness:** Every single non-`WIT` cell across all 64 active rows × 32 columns is uniquely constrained (`2,046 / 2,046` mutations rejected on Program 1; `2,048 / 2,048` mutations rejected on Program 2; **0 unconstrained cells**).

---

## 3. 128-Bit Johnson Soundness & Full B1–B3 ZK (`whir_bits.py`)

Verified via `zk-verifier-bench/stark/calc/whir_bits.py` (published theorems only: `[BCIKS20]` Thm 7.4, `[ACFY25]` Thm 4.8/5.1/5.6, `[BGKTTZ]` Cor. 5):
- **Parameters:** `Goldilocks^3`, SHA-256 (`32 B` digest), `M0 = 13`, `LB0 = 12` (`log_N0 = 25`), `K0 = 6` (`64` base elems/leaf + `16 B` salt = `528 B`/leaf), `TREE0_H = 19`, `M_FINAL = 7` (`128` EFs = `3,072 B`), `Q0 = 18`, `fold_pow = 25` (×6), `query_pow = 25` (×1).
- **Standard Johnson (`calc/minivm-m13-std.system.json`):** `lambda_IOP = 131.21 bits` (`binding = r0_query`, `mus = [7]`, `r0_fold_pg = 132.24`), overall `lambda = 128.00 bits` (`DKT26 = 132.46`).
- **Conservative Johnson (`calc/minivm-m13-cons.system.json`):** `lambda_IOP = 129.94 bits` (`binding = r0_query`, `mus = [4]`, `r0_fold_pg = 131.42`), overall `lambda = 128.00 bits` (`meetsFloor = True`).
- **Zero-Knowledge (`zk.ok = True`):**
  - `B1` (`foldedSelectorLsb = true`): `X_0` at bit 0 folded at R0 step 0; 72 Libra EFs spread across 128 R0 blocks leaving `>= 29` untouched uniform base randomizers per `a_final` coefficient.
  - `B2` (`rowBlindingVar = true`): 64 uniform random Goldilocks rows (`64..127`) across all 32 columns, gated out by `(1 - r_6)` and cyclically shifted independently in Shift Sumcheck.
  - `B3` (`whirFoldLibraMask = true`, `zkMaskSumcheck = true`, `saltBits = 128`, `hidingBudget = true`): 3,880 untouched base randomizers on `X_0 = 1` + 128-bit leaf salts.

---

## 4. End-to-End Benchmarks on Real Patched BCH-2026 CashVM (`pow = 25`, 128-Bit)

Both programs were proved with the standalone zero-dependency Rust prover (`prover/minivm-whir`, also verified compiling cleanly to `wasm32-wasip1`: `prover/minivm-whir.wasm`, `2.7 MB`) and verified on-chain using the **EXACT SAME universal verifier bytecode**:
- Locking bytecode (`onchain/out/R-pow25.hex`): **`70 B`** (`<= 201 B` standard P2S cap)
- Code blob (`onchain/out/blob1-pow25.hex`): **`9,558 B`** (raw `11,380 B`, 51 outlines, `<= 9,920 B`)

### Program Summary (128-Bit Production `pow = 25`)

| Metric | Program 1: `rollup_transfer` | Program 2: `fibonacci_loop` |
|--------|------------------------------|-----------------------------|
| `PROG_HASH` | `f070aa09...fc33bd6b` | `631de153...11aa0022` |
| Active Cycles / Halt | `51` / `64` (`32` instrs) | `60` / `64` (`12` instrs) |
| `STATE_IN` | `[500, 200, 100, 0x123456789abcdef0]` | `[0, 1, 8, 0x4243482032303236]` |
| Private Witness (ZK-hidden) | `amt1 = 150 (A->B)`, `amt2 = 120 (B->C)` | *(none)* |
| `STATE_OUT` | `[350, 230, 220, 1573813268157019329]` | `[21, 34, 714, 14388491770639998956]` |
| Raw Proof Size | **`24,218 B`** (`q0=18`, `sib0=253`) | **`24,282 B`** (`q0=18`, `sib0=255`) |
| Rust Prove Time (`pow=25`) | `2,376.1 ms` (`186.9 ms` at `pow=8`) | `3,185.6 ms` (`183.1 ms` at `pow=8`) |
| Rust Verify Time / Peak RAM | `0.26 ms` / `36.0 MB` | `0.27 ms` / `36.3 MB` |
| **BCH-2026 Tx Bytes (1 tx, 5 in)** | **`38,222 B`** (`38,617 B` incl. funding) | **`38,222 B`** (`38,617 B` incl. funding) |
| **Max Input Unlocking Size** | **`9,610 B`** (`<= 10,000 B`) | **`9,610 B`** (`<= 10,000 B`) |
| **Max Patched Op-Cost %** | **`96.68%`** (`< 98%`) | **`96.57%`** (`< 98%`) |
| **Total Op-Cost / Hash Iters** | `29,087,654` / `1,670` | `29,119,677` / `1,680` |
| `bchStd` / `bchCons` | **PASS / PASS** | **PASS / PASS** |
| `bchStdPatched` / `bchConsPatched` | **PASS / PASS** | **PASS / PASS** |

### Per-Input CashVM Metrics (`bchStdPatched`, `pow = 25`)

| Input | Role | Unlock (B) | P1 Op-Cost (%) | P1 Hash Iters (%) | P2 Op-Cost (%) | P2 Hash Iters (%) |
|-------|------|------------|----------------|-------------------|----------------|-------------------|
| `IN 0` | `HEAD` (PROG_HASH + CTX + ZC + SH + R0/Fin SC + PoW + Final MLE) | `7,910` | `5,962,877` (**93.74%**) | `354 / 3,975` (8.91%) | `5,965,882` (**93.79%**) | `354 / 3,975` (8.91%) |
| `IN 1` | `CODE` (`blob1` + `EVAL_MINIVM_AIR` + `EVAL_W0`) | `9,610` | `7,464,095` (**96.68%**) | `150 / 4,825` (3.11%) | `7,455,668` (**96.57%**) | `150 / 4,825` (3.11%) |
| `IN 2` | `TREE-0p0` (6q Merkle h=19 + `k0=6` fold + `FINAL_EVAL`) | `6,777` | `5,199,952` (**95.33%**) | `374 / 3,409` (10.97%) | `5,232,307` (**95.93%**) | `388 / 3,409` (11.38%) |
| `IN 3` | `TREE-0p1` (6q Merkle h=19 + `k0=6` fold + `FINAL_EVAL`) | `6,777` | `5,226,369` (**95.82%**) | `398 / 3,409` (11.67%) | `5,230,222` (**95.89%**) | `398 / 3,409` (11.67%) |
| `IN 4` | `TREE-0p2` (6q Merkle h=19 + `k0=6` fold + `FINAL_EVAL`) | `6,777` | `5,234,361` (**95.97%**) | `394 / 3,409` (11.56%) | `5,235,598` (**95.99%**) | `390 / 3,409` (11.44%) |

### Security & Tamper Rejection Verification
- **Rust Prover/Verifier Suite:** 2,046/2,046 single-cell mutations rejected (`rollup_transfer`), 2,048/2,048 rejected (`fibonacci_loop`), balance underflow (`amt1 = 600 > bal_A = 500`) rejected, cross-program swap rejected, tampered `PROG_HASH`/`STATE_IN`/`STATE_OUT`/`CTX` and 8 proof byte regions all rejected.
- **On-Chain BCH-2026 CashVM Suite (`bchStdPatched`):** All 11 on-chain tamper vectors rejected (`PROG_HASH`, `PROG_BYTES`, `STATE_IN`, `STATE_OUT`, `CTX` satoshis, `CTX` NFT state commitment, `PHEAD` Zerocheck byte, `AUX48` AIR_V byte, `TREE-0p0` leaf, `TREE-0p1` sibling, and cross-program substitution of P2's `PROG_HASH`+`PROG_BYTES` onto P1's proof).

---

## 5. Scaling to Larger Step Counts & Recursive Rollup Batching (`M0 = 13..16`)

Using `whir_bits.py` (conservative Johnson regime, full B1–B3 ZK, `Goldilocks^3` + SHA-256, `fold_pow = query_pow = 25`):

| Trace Size | WHIR Config | `lambda_IOP` (cons) | Pruned Proof | BCH-2026 Inputs | Est. 1-Tx Size | Fits `< 100 KB`? |
|------------|-------------|---------------------|--------------|-----------------|----------------|------------------|
| **`M0 = 13` (64 steps × 32 cols)** | 1-rd: `LB0=12, K0=6, Q0=18` | **`129.94 bits`** | `24,351 B` | **5** | **`34.4–38.2 KB`** | **YES (Implemented & Verified!)** |
| `M0 = 14` (128 steps × 32 cols) | 1-rd: `LB0=11, K0=7, Q0=20` | `131.60 bits` | `36,114 B` | 7 | `~53.6 KB` | **YES** (single 1-rd tx) |
| `M0 = 15` (256 steps × 32 cols) | 2-rd: `LB0=10, K=(5,3), Q=(22,16)` | `131.97 bits` | `35,413 B` | 6 | `~45.3 KB` | **YES** (2-rd beats 1-rd!) |
| `M0 = 16` (512 steps × 32 cols) | 2-rd: `LB0=10, K=(5,4), Q=(22,16)` | `131.41 bits` | `39,501 B` | 6 | `~49.4 KB` | **YES** (`< 50 KB`!) |

- **2-Round Crossover (`M0 >= 15`):** At `M0 = 15..16` (256–512 VM cycles), adding a second WHIR fold round (`K = (5, 3)` / `(5, 4)`, 1 OOD sample) keeps leaf openings compact (`32` base elems/leaf) so even **512-step general VM proofs fit inside `< 50 KB` in 1 single BCH-2026 transaction**.
- **Unbounded Computation via IVC / Recursive Rollup Batching:** For millions of L2 rollup transactions or arbitrary-length execution traces, an off-chain prover recursively folds arbitrary execution chunks (or verifies a general RISC-V zkVM proof inside a single Poseidon2/WHIR recursion circuit) down to a constant-size `M0 = 13..16` terminal proof — verified on Bitcoin Cash in **1 standard `< 50 KB` transaction** with **128-bit post-quantum soundness**.

---

## 6. Reproducing Everything

```bash
# 1. Verify 128-bit Johnson soundness (std & conservative) via whir_bits.py
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-zkvm-whir/calc/minivm-m13-std.system.json --text
python3 zk-verifier-bench/stark/calc/whir_bits.py --system bch-zk-verifiers/stark/research-zkvm-whir/calc/minivm-m13-cons.system.json --text

# 2. Compile standalone Rust prover + run single-cell mutation & tamper suite
rustc --edition 2021 -O bch-zk-verifiers/stark/research-zkvm-whir/prover/src/main.rs -o bch-zk-verifiers/stark/research-zkvm-whir/prover/minivm-whir
bch-zk-verifiers/stark/research-zkvm-whir/prover/minivm-whir test --pow 8

# 3. Run full 128-bit (pow=25) BCH-2026 on-chain verification for BOTH programs + 11 tamper tests
node bch-zk-verifiers/stark/research-zkvm-whir/onchain/test-tx.mjs --pow 25
```
