# Stage 3 v2.1 & Stage 3B Phase 1 (`L1_PLONK` / `bch-reccpu`) — 1-Tx `96.0 KB` Program-Pinned Post-Quantum Universal RISC-V Verifier on Bitcoin Cash (BCH-2026)

**Status:** **PASSED — 100% Verified End-to-End on Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` + All 4 Strict `libauth` BCH-2026 VMs (`PROG_HASH_GL16` Pinned in `R`, `4,014 B` Headroom Under `100 KB`, Now Settling Compiled C & Safe Rust `#![no_std]` Binaries up to `6,143` Cycles)**

This report records our hardened **128-bit provably sound (`128.21` bits conservative `[BCIKS20]` Johnson, `pow <= 28`), program-pinned universal RISC-V (`RV32IM`) ELF32 recursive STARK** settling **real compiled C and safe Rust `#![no_std]` binaries** with **0 ELF bytes on chain** natively in **ONE SINGLE standard Bitcoin Cash (BCH-2026) transaction (`95,986 B <= 100,000 B` — `4,014 B` of real byte headroom)** across **`11` inputs** on unmodified **Bitcoin Cash Node `v29.2.0-07576013c`** — with **zero `TCAT` chaining**, **zero dummy padding**, **zero malleability** (`sizeConstant: true`), **on-chain `PROG_HASH_GL16` pinning** in a single **`120 B <= 201 B` bare-P2S locking script `R`** (while keeping `blob1` 100% universal across all guest ELFs), and **on-chain `exit_code == 0` enforcement**.

Two inner guest modes use the same on-chain source and script template (`onchain/tx.mjs`) with the same sizes (`95,986 B`). The deployed code differs only in the 64 bytes of `blob1` that depend on the mode's `RT_PRE`, so each mode has its own `blob1` hash (`86027825...` for Stage 3a, `559e8c95...` for Stage 3B) and its own locking scripts. Within one mode `blob1` is the same for every program:
1. **Stage 3B Phase 1 (`L0B_1TREE_LB9_2R`, up to `6,143` cycles — Verifiable Compute, Non-ZK, `128.212 b`):** Settles real compiled C FIPS 180-4 SHA-256 (`sha256_preimage.elf`, `4,810` cycles), compiled safe Rust `#![no_std]` SHA-256 (`rust_sha256.elf`, `5,267` cycles), and compiled safe Rust `#![no_std]` 4-account/4-transfer rollup batches (`rust_rollup_compact.elf`, `1,539` cycles) in **`19.14–20.37 ms`** median single-thread block connect on unmodified BCHN `v29.2.0` (`11/11` live tampers rejected, incl. cross-program attacks).
2. **Stage 3a / v2.1 (`L0A_M16`, up to `447` cycles — Full B1–B3 Zero-Knowledge, `128.21 b`):** Settles compiled C `rollup_transfer.elf` (`390` cycles) and `fibonacci.elf` (`77` cycles) with full witness hiding in **`22.53–25.23 ms`** on unmodified BCHN `v29.2.0` (`11/11` live tampers rejected).

## Scope and duties of a contract that uses this verifier

- All node runs are on a local regtest network. No independent review has been done; the security-level figures are calculated (protocol error only, hash digest not included) and unreviewed.
- The script checks which program ran, exit code 0, the proof, and the binding to the transaction outputs. It does **not** compare the program's I/O counts or I/O hash with expected values, and it does not restrict the outputs. The contract using it must do that; this prototype is not ready to guard funds.
- `R` requires exactly 11 inputs with the same script, so no separate vault or fee input can join the transaction.
- Whoever relies on a locking script must recompute `PROG_HASH_GL16` from the ELF with the reference loader (`ElfImage::parse` + `from_elf_and_io`). The circuit binds the hashed data but does not check that entries are sorted, distinct, aligned, decoded correctly and `u32`; the loader provides this, except that it accepts overlapping segments. The same holds for the I/O hash.
- Usable limits: Stage 3a 447 cycles; Stage 3B 6,143 cycles including the final `ECALL`, 1,024 ROM words, 1,024 initial words, 6,111 further RAM words above the ELF with gaps of at most 65,536 words. Code is fixed at load time.
- The `55/55` offline tampers use Stage 3a proofs; Stage 3B transactions are covered by the 11 node cases per program. Tampers edit finished transactions; the encoder verifies a proof before encoding, so defective proofs do not reach the scripts in these tests. The 14 Stage 3B circuit tamper cases stop in the trace builder and do not exercise the compiled constraints.
- `rust_rollup_compact.elf` is a small demo: 4 accounts, a non-cryptographic state root and no signatures.
- The `wcpu128` files are not used by this verifier.
- Open findings: the Stage 3a circuit has no constraint that forbids `EBREAK`/`UNIMP` (Stage 3B has it; none of the shipped programs contains these instructions), and the script does not range-check `sigma_shift_pre`.

---

## 1. Evolution: Stage 3 v1 → Stage 3 v2 → **Stage 3 v2.1 (Hardened & Shrunk)**

| Metric | Stage 3 v1 (`recursive-rv32im`) | Stage 3 v2 (`bch-reccpu` initial) | **Stage 3 v2.1 (Hardened + Shrunk)** | Improvement vs. v2 |
|---|---:|---:|---:|---:|
| **Standard BCH-2026 Txs** | `3` chained txs (`TCAT`) | `1` single standard tx | **`1` single standard tx** | Same (`0` chaining) |
| **Inputs** | `29` | `12` | **`11`** | **`-1` input** |
| **Total On-Chain Size (`--token`)** | `225,438 B` | `99,547 B` (`453 B` headroom) | **`95,986 B`** (**`4,014 B` headroom!**) | **`-3,561 B` (`8.86×` headroom)** |
| **Total CashVM Op-Cost (`bchStdPatched`)** | `172.5M` ops (`max 99.1%`) | `63.2M` ops (`max 90.3%`) | **`64.8M–64.9M` ops (`max 90.88%–91.18%`)** | `< 91.6%` on all 11 inputs |
| **Total CashVM Verifier Code** | `69.2 KB` | `13,232 B` (`7,778 + 811 + 4,643`) | **`12,155 B`** (`6,817 + 811 + 4,527 B`) | **`-1,077 B`** |
| **Merkle Sibling Payload (4 Trees)** | — | `48,096 B` (2-shard/tree) | **`45,824 B`** (unsharded 0-dup!) | **`-2,272 B`** |
| **Bare-P2S Locking Bytecode (`R`)** | `3 × 70 B` (unpinned) | `1 × 70 B` (unpinned!) | **`1 × 120 B`** (`<= 201 B`, **pins `PROG_HASH_GL16`**!) | **Program-pinned** |
| **Same `blob1` for every ELF of one mode** | No | Yes | **Yes** (`h0` bit-identical for all ELFs!) | 1 `blob1` per mode |
| **`exit_code == 0` Enforced On-Chain** | No | No | **Yes** (`ROLE_HEAD` checks `pub96[48..52] == 0`) | Closes error-exit bypass |
| **Dummy Padding / Malleability** | `0 B / 0 B` | `0 B / 0 B` (`sizeConstant: true`) | **`0 B / 0 B`** (`sizeConstant: true`) | Zero malleability |
| **Conservative `[BCIKS20]` Johnson** | `128.63 bits` | `128.21 bits` | **`128.21 bits`** (`pow <= 28`, Full B1–B3 ZK) | Unchanged (`>= 128.00 b`) |

### Key Architectural Upgrades in Stage 3 v2.1
1. **On-Chain `PROG_HASH_GL16` Pinning in `R` (`120 B <= 201 B`) + `exit_code == 0`:**
   - Every covenant UTXO pins its exact 40-byte `PROG_HASH_GL16` directly in `R` via one single `EQUALVERIFY` against `IN 0` push 0 (`0 INPUTBYTECODE 42 SPLIT DROP <0x4c 0x60 || PROG_HASH_GL16> EQUALVERIFY`).
   - Because `R` also verifies `TXINPUTCOUNT == 11` and `UTXOBYTECODE == ACTIVEBYTECODE` on all 11 inputs, **no proof of any other RISC-V program can spend the UTXO** (verified live on unmodified BCHN `v29.2.0`: a 100% valid `fibonacci.elf` proof is rejected against `rollup_transfer.elf`-pinned UTXOs under both mempool policy and block consensus, and vice versa!).
   - **`blob1` (`CODE_CORE`, `6,817 B`) is the same** for all guest ELFs of one mode — one `blob1` (`h0`) per mode serves every program while each covenant UTXO only changes its 40-byte `PROG_HASH_GL16` inside `R`.
   - `ROLE_HEAD` (`IN 0`) additionally enforces `pub96[48..52] == 0x00000000` (`exit_code == 0`), preventing failed guest executions from settling.
2. **Zero-Duplication Unsharded 4-Tree Merkle Multiproofs (`-2,272 B`) & 11-Input Collapse:**
   - Extending post-order DFS `MERKLE_PRUNED` by 1 byte (`SWAP -> ROT ROT`) enables seamless 2-buffer sibling streaming (`sibsA || sibsB`) across two inputs with zero sibling duplication (`HFN_UNPACK_SIBS2` verifies exact fixed lengths and all-zero padding tails across both buffers, preserving `sizeConstant: true` and `0 B` malleability).
   - Eliminated sharding duplication across all 4 trees (`Tree_w`: `452 -> 431` sibs = `-672 B`; `Tree_pre`: `452 -> 431` sibs = `-672 B`; `Tree1`: `336 -> 320` sibs = `-512 B`; `Tree2`: `263 -> 250` sibs = `-416 B`) and consolidated all 21 `Tree_pre` leaves onto a single input (`IN 6`), collapsing the transaction from `12` inputs to **`11` inputs**.
3. **CashVM Code & `SHARED` Compaction (`-1,197 B`):**
   - Removed redundant `rtW`, `rt1`, `rt2` (`96 B`, read directly from `IN 0`'s `proofHead` via `HFN_READ_RT`) and `betaPre` (`24 B`, kept local on altstack in `IN 0`) from `SHARED` (`1,765 B -> 1,645 B`).
   - Added compact `looped8` `FINAL_EVAL(128)` (`456 B -> 134 B`), extracted shared `HFN_READ_END` / `HFN_READ_FIRST` / `HFN_ADD_SHARD` / `HFN_VERIFY_Q` / `HFN_PUSH_YBI` / `HFN_SLICE_LEAVES` / `HFN_HASH_LEAVES` helpers, and relaxed non-inner-loop freeze sets in `blob1` (`7,778 B -> 6,817 B`) and `blob_air` (`4,643 B -> 4,527 B`).

---

## 2. Cryptographic Architecture & Full B1–B3 Zero-Knowledge (Unchanged from v2)

1. **Inner Proof (`L0a` `RV32IM M16`, Full B1–B3 ZK, `130.96 b` conservative `[BCIKS20]` Johnson):**
   - Real compiled C `EM_RISCV` (`RV32IM`) ELF32 binaries (`rollup_transfer.elf` 390 cycles, `fibonacci.elf` 77 cycles; `<= 448` cycles, `0` ELF bytes on chain via `40 B` `PROG_HASH_GL16`).
   - Hardened `3-ary DM-GL16` Poseidon2 (`t = 16, r = 9` EF-aligned overwrite-mode sponge, `c = 7` = `448`-bit capacity, **`R_P = 26`** hardened against 2026 wide-state GSR attacks, `R_F = 8`, 8-lane AVX-512F PoW grinder).
   - **Full B1–B3 ZK:** Dual-half `TAG_BLIND` (`leaf_idx = (g << log_rows) | r`) + independent denominator scaling + Libra-masked inner `4-ary GKR-LogUp` sumchecks + 128-bit per-leaf salts.
   - `whir_bits.py` (`multifold_conservative = True`): `M0 = 16, LB0 = 12, K = [6, 4], ds = [2], Q = [18, 14], fp = qp = [28, 28], mf = 6` → **`130.96 bits`**.
2. **Outer Proof (`L1_PLONK`, Non-ZK, `128.44 b` conservative `[BCIKS20]` Johnson):**
   - `32,768` rows (`LOG_ROWS = 15`), `32` witness cols (`M_w = 20`, `N_NEXT_W = 16`) + `8` preprocessed cols (`M_pre = 18`, `N_NEXT_PRE = 0`), `160` constraints (`DEG_ZC = 9`, `Δ^10 == 0` verified across all 15 variables), 29 `SBOX7`s (16 full + 13 partial), `0` `M_E^{-1}` / `M_I^{-1}`.
   - **Universal `RT_PRE`:** `0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee` — **100% bit-for-bit identical** for `rollup_transfer.elf`, `fibonacci.elf`, and any other `RV32IM M16` ELF.
   - 2-tree batched `SHA256-WHIR`: `LB0 = 10, K = [5, 4, 4]` (`K_pre = 3`, shared `H = [25, 24, 23]`), `ds = [2, 1], Q = [21, 16, 13], fp = qp = [28, 28, 28], mf = 7` (`a_final = 128` EFs = `3,072 B`) + direct CashVM `4-ary GKR-LogUp` (`7,344 B` proof, `128 B` `PubStmtBytes` binding `PROG_HASH_GL16`, `pc_init`, `exit_code`, `io_hash_gl16`, and CashToken `CTX` hash `ctx32`).
   - **End-to-End Union Bound:** `-log2(2^-130.96 + 2^-128.44)` = **`128.21 bits >= 128.00 bits`** (`pow <= 28`, unreviewed prototype).

---

## 3. Live Unmodified Bitcoin Cash Node `v29.2.0` Measurements (`--prod --token --reps 5`)

| Guest ELF | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`sizeConstant`) | Headroom `< 100 KB` | `bchStdPatched` Max / Total Op | BCHN Mempool RPC | BCHN `par=1` Block Connect (`5/5` median) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---:|---:|---:|---:|---|---|
| **`rollup_transfer.elf`** (`390` cyc) | `b482a5539baf7951...` | **`95,986 B`** (`11` in) | **`4,014 B`** | **`91.18%`** / `64,891,625` | `ALLOWED` (`47.65 ms`) | **`22.53 ms`** (`21.95–24.46 ms`) | **`11/11` REJECTED** (incl. cross-ELF!) | `f5d629baf136090c...` |
| **`fibonacci.elf`** (`77` cyc) | `e51db4ae603b7588...` | **`95,986 B`** (`11` in) | **`4,014 B`** | **`90.88%`** / `64,843,924` | `ALLOWED` (`50.24 ms`) | **`25.23 ms`** (`21.61–34.19 ms`) | **`11/11` REJECTED** (incl. cross-ELF!) | `471fb158c1637d2d...` |

### 11-Input Breakdown (`bchStdPatched`, Prod Proofs)

| Input | Role | Unlocking B (static-CTX / live-CTX) | `rollup_prod` Op Cost (%) | `fib_prod` Op Cost (%) |
|---:|---|---:|---:|---:|
| `IN 0` | `HEAD` (`PubStmt + ZC + SH + WHIR SC + T0w0_La`) | `8,448 B` | `6,114,396` (`90.03%`) | `6,116,307` (`90.06%`) |
| `IN 1` | `CODE_CORE` (`blob1 = 6,817 B` + `AUX_OUT` + `T0w0_Lb` + `T0p_All`) | `8,753 B` / `8,804 B` | `5,087,906` (`72.32%`) | `5,086,486` (`72.30%`) |
| `IN 2` | `GKR4(L=15)` (`blob_gkr4 = 811 B` + `7,344 B` proof + `GKR_OUT` + `T1_0_La`) | `9,375 B` | `6,733,261` (`89.39%`) | `6,735,822` (`89.42%`) |
| `IN 3` | `L1_PLONK_AIR` (`blob_air = 4,527 B` + `outEvals 1,344 B` + `AIR_OUT` + `a_final`) | `9,001 B` | `6,329,136` (`87.50%`) | `6,333,163` (`87.55%`) |
| `IN 4` | `TREE_W_0(8+M)` (unsharded 21-leaf Merkle + fold `8` + `T2_0_All`) | `9,914 B` | `7,250,986` (`91.05%`) | `7,291,223` (`91.55%`) |
| `IN 5` | `TREE_W_1(13)` (`sibs_w_B` + fold `13`, 0 Merkle) | `9,239 B` | `6,711,597` (`90.40%`) | `6,710,440` (`90.39%`) |
| `IN 6` | `TREE_PRE(21+M)` (unsharded 21-leaf `RT_PRE` Merkle + fold all `21`) | `7,711 B` | `5,209,568` (`84.00%`) | `5,224,428` (`84.24%`) |
| `IN 7` | `TREE1_0(6+M)` (unsharded 16-leaf Merkle + fold `6` + `T1_0_Lb`) | `7,738 B` | `5,433,433` (`87.31%`) | `5,445,173` (`87.50%`) |
| `IN 8` | `TREE1_1(10)` (`sibs_t1_B` + fold `10`, 0 Merkle) | `7,991 B` | `5,117,408` (`79.64%`) | `5,114,837` (`79.60%`) |
| `IN 9` | `TREE2_0(5+M)` (unsharded 13-leaf Merkle `8,000 B` + fold/eval `5`) | `8,006 B` | `5,428,617` (`84.33%`) | `5,442,016` (`84.53%`) |
| `IN 10` | `TREE2_1(8)` (`sibs_pre_B` + fold/eval `8`, 0 Merkle) | `9,190 B` | `5,400,063` (`73.12%`) | `5,397,600` (`73.09%`) |

### Offline & Prover Verification Summary
- **Rust Test Suite (`cargo test --release`):** `14/14` PASS (`0` warnings, prover untouched — 100% proof-compatible with v2!), including `16/16` `L1_PLONK` mutations, `Δ^10 == 0` on all 15 variables, `14/14` outer WHIR defect rejections, and `8/8` inner `L0a`/`L0b` + Dual-Half/Libra ZK blinding tests.
- **On-Chain Test Suite (`test-tx.mjs`):** `4/4` Rust parity bit-exact + universal `blob1` / `R` pinning assertions, `20/20` 4-VM real-proof runs PASS (`bchStdPatched`, `bchConsPatched`, `bchStd`, `bchCons`), **`55/55` adversarial tampers REJECTED** on both patched VMs (including **2/2 cross-program valid-proof attacks** rejected on all 11 inputs, `exit_code != 0`, 2-buffer `sibPadB` tampers, and `sibPadB` zero-pad malleability).
- **Live BCHN `v29.2.0` Tampers (`node-smoke.mjs`):** **`11/11` REJECTED** under both mempool policy (`testmempoolaccept`) and block consensus (`validateblocktemplate`) for BOTH `rollup` and `fib`, including **Tamper 11: live cross-program attack** (100% valid `fibonacci.elf` proof rejected against `rollup_transfer.elf`-pinned UTXOs, and 100% valid `rollup_transfer.elf` proof rejected against `fibonacci.elf`-pinned UTXOs).

---

## 4. Pinned Artifact Checksums (`--prod`, `onchain/out/`)

| Artifact | Bytes | SHA-256 / Notes |
|---|---:|---|
| `R.hex` (`rollup`) | `120 B` | Bare-P2S locking script (`<= 201 B`) pinning `PROG_HASH_GL16` (`b482a5539baf7951...`) + universal `h0` |
| `blob1.hex` (`CODE_CORE`) | `6,817 B` | `86027825c51684eb11db156a58302644b2bf17c404c69798a33c75c86b18d3f5` (Stage 3a; the same for all its ELFs) |
| `blob_gkr4.hex` (`GKR4`) | `811 B` | `f8671d09ee027384c39e464c4b25ae748cea55a8e282d5bbf42852198682e56e` |
| `blob_air.hex` (`L1_PLONK_AIR`) | `4,527 B` | `612befed9e5b7d46a3e62d14bf10657a7b5b156d36cc258a2e25176e70bae0d9` |

---

## 5. Reproduction Commands

```bash
cd bch-zk-verifiers/stark/bch-reccpu

# 1. Rust unit, ZK, degree & mutation test suite (14/14 PASS)
cargo test --release --manifest-path prover/Cargo.toml

# 2. Export prod program-pinned bare-P2S locking script (120 B) & compacted CashVM blobs
node onchain/encode.mjs --prod --program rollup

# 3. Full kernel parity + 4-VM E2E matrix (20/20) + 55 adversarial tampers (55/55, incl. 2/2 cross-program)
node onchain/test-tx.mjs

# 4. Live unmodified Bitcoin Cash Node v29.2.0 regtest smoke checks — Stage 3a (447-cycle Full-ZK)
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --program rollup --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --program fib    --prod --token --reps 5

# 5. Live unmodified Bitcoin Cash Node v29.2.0 regtest smoke checks — Stage 3B Phase 1 (up to 6,143 cycles, C & safe Rust #![no_std], Verifiable Compute Non-ZK)
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program sha256              --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program rust_sha256         --prod --token --reps 5
BCHN_BIN=~/BCH-infra/bchn/bin node onchain/node-smoke.mjs --stage 3b --program rust_rollup_compact --prod --token --reps 5
```

---

## 6. Stage 3B Phase 1: Compiled C & Safe Rust `#![no_std]` Settlement (Same Verifier Design, `95,986 B`)

Stage 3B Phase 1 breaks the `447`-cycle ceiling nearly **14×** (to **`6,143` execution cycles**, in `6,144` rows, `MAX_ROM = 1,024`, `MAX_INIT = 1,024`) while leaving **`prover/src/l1_plonk.rs`, `prover/src/outer_whir_plonk.rs`, `prover/src/l1_plonk_l0a.rs`, and `onchain/tx.mjs` 100% byte-for-byte unchanged (`0 B` on-chain growth!)**.

### Architecture & Honest Privacy Classification
- **Inner Prover (`L0B_1TREE_LB9_2R`, `8,192 × 64`, `m0 = 19`, Verifiable Compute / Non-ZK):**
  - Execution window `rows 0..6,143` (`6,144` rows, at most `6,143` cycles) + deterministic `512 × 4 = 2,048`-row in-trace `DM-GL16` boot-hash window (`rows 6,144..8,191`, `is_boot = x[12] * x[11]`), eliminating both `ELF_STREAM` and a separate `Tree_elf` Merkle tree.
  - Row `6,144` (`eq_first_boot`) initializes **capacity lanes `st[11..16] = [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]`** with rate lanes `st[0..11] = 0` before adding Block-0's `RATE = 11` payload into `st[0..11]` (making additive metadata/ROM cancellation mathematically impossible), hashes all `1,024` ROM + `1,024` RAM init entries across `512` `DM-GL16` permutations, and enforces `t_b[0..5] == PROG_HASH_GL16` on row `8,191`.
  - Adds **`SYSCALL_READ_CTX`** (`ctx[0..4] < 2^56` range-checked & split into 8 `u32` words on `READ_PUB` slots `8..15`) and **`forbid_trap = true`** (`fsys * s1 == 0`, rejecting `UNIMP`/`EBREAK`).
  - 2-round 3-ary `DM-GL16` WHIR: `m0 = 19, lb0 = 10, K = [6, 5], ds = [2], ood = [1], Q = [22, 16], fp = qp = [28, 28], mf = 8` (`a_final[256]`), `cap_d3 = 2` (`cap0[6]` & `cap1[8]` folded up to `rt0`/`rt1` via in-circuit `compress3`, `caps = [0, 0]`, `1,153` verifier perms).
  - **`whir_bits.py` (`zk = False`, `multifold_conservative = True`, `pow <= 28`):** inner `130.9800 b` (`r1_fold_pg`) + outer `L1_PLONK_32K` `128.4413 b` + `2^-188` `fin_sc` batching = **`128.212 bits >= 128.00 bits`** E2E conservative `[BCIKS20]` Johnson.
  - **Honest Privacy Note:** Because `m0 = 19` omits `X_0` trace doubling to fit directly inside the unchanged `32,768`-row `L1_PLONK_32K` circuit (`31,309 / 32,768` prod rows = `95.5%`, `+1,459` spare rows), Stage 3B Phase 1 is **public verifiable compute (Non-ZK)** — ideal for Layer-2 validity rollups, bridges, and verifiable C/Rust software, not private witnesses. Stage 3a (`L0a`, `447` cycles) remains **Full B1–B3 Zero-Knowledge**.
- **Universal On-Chain Artifacts (100% Bit-Identical Across All 3 Binaries):**
  - Universal `RT_PRE`: `0b2dfce01baa2210e0214a6b5bbe0cc42c4b59fe13e52c4452c9e872f74a56d0`
  - Universal `blob1` (`6,817 B`, `h0 = SHA256(blob1)`): `559e8c952a296aded7e840d5eaf1de81f1c740156012cf6bed74e4aae9574cb2`

### Live Unmodified Bitcoin Cash Node `v29.2.0-07576013c` Results (`--stage 3b --prod --token --reps 5`)

| Guest ELF (`guests/` & `guests-rs/`) | Lang / Shape | Prod Prove (`pow=28`) | Pinned `PROG_HASH_GL16` (in `120 B` `R`) | Tx Size (`11` in) | `bchStdPatched` Max Op | BCHN `par=1` Block Connect (`5/5` median) | Live Tampers (Policy + Consensus) | Regtest Spending `txid` |
|---|---|---:|---|---:|---:|---:|---|---|
| **`sha256_preimage.elf`** | Compiled C (`4,810` cyc, `225` ROM, `289` init) | `60.13 s` | `f8b2ad09534ce262...` | **`95,986 B`** | `91.36%` | **`19.14 ms`** (`19.06–20.50 ms`) | **`11/11` REJECTED** (incl. `rust_sha256` cross-ELF) | `4f306b9e0d4569c7...` |
| **`rust_sha256.elf`** | Safe `#![no_std]` Rust (`5,267` cyc, `296` ROM, `360` init) | `79.14 s` | `046596e11fef5405...` | **`95,986 B`** | `91.85%` | **`20.37 ms`** (`19.28–20.84 ms`) | **`11/11` REJECTED** (incl. `sha256` cross-ELF) | `a9b97f1220b58ead...` |
| **`rust_rollup_compact.elf`** | Safe `#![no_std]` Rust 4-acct/4-tx (`1,539` cyc, `372` ROM/init) | `85.97 s` | `402b0a58b7891d94...` | **`95,986 B`** | `90.95%` | **`20.12 ms`** (`19.46–20.14 ms`) | **`11/11` REJECTED** (incl. `sha256` cross-ELF) | `20f593769f127771...` |

### Internal 2-Critic Adversarial Code Review & Regression Coverage
Before finalizing Stage 3B Phase 1, two independent internal audit passes checked `rv32im_air.rs`, `inner_rv32im.rs`, `l1_plonk_l0b.rs`, `guests-rs/`, `main.rs`, and `node-smoke.mjs`, catching and closing:
1. **Block-0 metadata capacity-lane separation:** Moved `[DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]` from rate lanes `st[0..4]` to capacity lanes `st[11..16]` and added wrap-free range checks (`elf_max_addr < 2^32`, `n_elf_init <= 1,024`), defeating additive Block-0 cancellation exploits (`test_boot_hash_block0_capacity_defeats_exploits_a_and_b`).
2. **Honest Non-ZK labeling:** Removed dead pseudo-ZK blinding machinery from `m0 = 19` (reclaiming `+256` cycles and `+1,182` spare `L1_PLONK_32K` rows) and labeled `L0B_1TREE_LB9_2R` explicitly as Non-ZK verifiable compute.
3. **Circuit & CLI hardening:** Pinned all 8 trailing zero-pad lanes of `io_hash_gl16` to `b.zero`, bounded top limbs in 6-limb `dev8` PoW checks (`1 <= bits <= 8`), and threaded `--ctx` into emulation before trace generation.
4. **Full suite:** `25/25` Rust unit & integration tests (`cargo test --release`, `0` warnings) + `55/55` `test-tx.mjs` tampers (Stage 3a proofs) + `33/33` live BCHN `v29.2.0` tampers across all 3 binaries PASS. *(No independent review yet.)*
