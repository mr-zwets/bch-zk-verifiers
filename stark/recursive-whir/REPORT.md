# Gate 2a Report — Native 128-Bit Post-Quantum Recursive STARK on Bitcoin Cash (BCH-2026)

**Status:** **PASSED — 100% Verified End-to-End on Live Unmodified Bitcoin Cash Node `v29.1.0` + All 4 Strict `libauth` BCH-2026 VMs**

This report records the first real **128-bit provably sound post-quantum recursive STARK proof** (an outer Non-ZK WHIR STARK proving full verification of an inner MiniVM WHIR STARK) verified natively in **one standard Bitcoin Cash (BCH-2026) transaction** (`99,884 B` single CashToken output / `99,918 B` two outputs, both `<= 100,000 B`), accepted by mempool policy, mined, and block-connected on unmodified **Bitcoin Cash Node `v29.1.0-b31ed10b4`** in **~24 ms** single-threaded, with **zero dummy padding**, **zero dropped constraints**, and **zero malleability**.

---

## 1. Executive Summary (Measured Production 128-Bit Numbers)

| Metric | Measured Result | BCH-2026 Limit | Margin / Status |
|---|---|---|---|
| **Transactions** | **1 standard transaction** (`12` inputs) | 1 tx | PASS |
| **Shared P2S Locking Bytecode (`R`)** | **`70 B`** (identical across all 12 inputs) | `<= 201 B` | **131 B spare** |
| **Total Transaction Size (PROD 128-bit)** | **`99,918 B`** (`sizeConstant: true`) | `<= 100,000 B` | **82 B spare** |
| **Total Transaction Size (DEV8)** | **`99,790 B`** (`sizeConstant: true`) | `<= 100,000 B` | **210 B spare** |
| **Max Per-Input Unlocking Script** | **`9,210 B`** (`IN 9`) | `<= 10,000 B` | **790 B spare** |
| **Dummy Padding / Malleability** | **`0 B` / `0 B`** | `0 B` | Strict exact lengths |
| **Max Per-Input Op-Cost (`bchStdPatched`)** | **`99.33%`** (rollup) / **`99.32%`** (fib) | `< 100.00%` | **12/12 PASS** |
| **Max Per-Input Op-Cost (`bchConsPatched`)** | **`98.86%`** (rollup) / **`98.85%`** (fib) | `< 100.00%` | **12/12 PASS** |
| **Total Op-Cost Across Tx (`bchStdPatched`)** | **`78.135M / 79.811M`** (`97.90%`) | `<= 79.811M` | **1.68M ops spare** |
| **Strict Conservative Soundness `[BCIKS20]`** | **`128.67 bits`** (Outer `128.84`, Inner `131.84`) | `>= 128.00 bits` | **+0.67 bits** |
| **End-to-End Prover (`rollup_transfer`)** | **`10.27 s`** (`1,652.7 MB` peak RSS, `54,702 B` proof) | — | `0.36 ms` Rust verify |
| **End-to-End Prover (`fibonacci_loop`)** | **`12.60 s`** (`1,652.5 MB` peak RSS, `54,958 B` proof) | — | `0.37 ms` Rust verify |
| **Real-Proof 4-VM Matrix** | **`192 / 192` input executions PASS** | 100% | 4 proofs × 4 VMs × 12 in |
| **Adversarial Tamper Suite (PROD Tx)** | **`36 / 36` REJECTED** (`test-tx.mjs`) + **`6 / 6` BCHN live** | 100% | Zero bypasses |
| **Live Unmodified BCHN `v29.1.0` (`--prod --token`)** | **`99,884 B` ACCEPTED & MINED**, **`24.10 ms`** (rollup) / **`23.85 ms`** (fib) | `<= 100,000 B` | `par=1`, `6/6` tampers rejected |
| **Rust Prover & AIR Mutation Suite** | **`9 / 9` PASS** (52/52 defects rejected) | 100% | Bit-exact `air_v` |

### Live Unmodified Bitcoin Cash Node `v29.1.0` Regtest Verification

Verified on stock `Bitcoin Cash Node Daemon version v29.1.0-b31ed10b4` with mainnet relay policy (`-acceptnonstdtxn=0`, `upgrade12activationheight=0`, `par=1`, `maxscriptcachesize=0`, CashToken NFT+FT output):

| Program (`--prod --token`) | E2E Prove | Spending Tx | Mempool & Mining | Block Connect (`par=1`, 5 reps) | Live Tampers (Policy + Consensus) |
|---|---:|---:|---|---|---|
| `rollup_transfer` | `9.89 s` (`1,652 MB`) | `99,884 B` (`1.20 sat/B`, `txid=2d6dadf1...`) | `ALLOWED` & `MINED` | **`24.10 ms`** median (`23.69–26.34 ms`) | **`6 / 6` REJECTED** (`OP_EQUALVERIFY` / `blk-bad-inputs`) |
| `fibonacci_loop` | `9.61 s` (`1,641 MB`) | `99,884 B` (`1.20 sat/B`, `txid=343ada4b...`) | `ALLOWED` & `MINED` | **`23.85 ms`** median (`23.17–24.28 ms`) | **`6 / 6` REJECTED** (`OP_EQUALVERIFY` / `blk-bad-inputs`) |

---

## 2. Cryptographic Parameters & Soundness

Both inner and outer proofs operate over the Goldilocks cubic extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ with $p = 2^{64} - 2^{32} + 1$, using **SHA-256** (outer Fiat-Shamir & Merkle trees) and **DM-GL20** (inner sponge/Merkle inside the outer recursive AIR).

- **Inner STARK (`inner_minivm.rs`):** MiniVM trace (`128 × 16`, 8-round `DM-GL20`, `M0 = 11`, `K = [4, 3]`, `m_fin = 4`, `Q = [18, 12]`, `H = [13, 12]`, production PoW `fold = [21, 19]`, `query = [20, 18]`) -> strict conservative `[BCIKS20]` Johnson soundness **`131.84` bits**.
- **Outer Recursive STARK (`outer_air.rs` + `outer_whir.rs`):** Non-ZK recursive verifier AIR (`8,192 × 64`, `N_NEXT = 32`, `DEG_ZC = 8`, `M0 = 19`, `LB0 = 9`, `K = [5, 4, 4]`, `m_fin = 6`, `Q = [23, 16, 13]`, `H = [23, 23, 22]`, production PoW `fold = [27, 27, 26]`, `query = [28, 28, 28]`) -> strict conservative `[BCIKS20]` Johnson soundness **`128.84` bits**.
- **Combined Recursive E2E Soundness:** Union-bound conservative soundness **`128.67` bits** (`> 128.00` bits, zero heuristic conjectures, zero dropped constraints, full CashToken NFT+FT `CTX` output commitment via `ctxOf(outputs)`).

---

## 3. Real 128-Bit Production Prover Benchmarks

Measured with `target/release/recursive-whir-prover prove-recursive --pow prod` binding the real CashToken NFT+FT output context `CTX = f3c756ea14124d91a0765111bcc53d66ca2fc61d7041ef5d8c9cb24f164641df`:

| Program | Halt Cycle | Inner Prove | Outer Trace | Outer Prove | **Total E2E** | Rust Verify | Peak RSS | Outer Proof |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `rollup_transfer` | 51 | `3,852.6 ms` | `9.2 ms` | `6,411.2 ms` | **`10.27 s`** | `0.36 ms` | `1,652.7 MB` | `54,702 B` |
| `fibonacci_loop` | 60 | `5,790.7 ms` | `9.2 ms` | `6,802.2 ms` | **`12.60 s`** | `0.37 ms` | `1,652.5 MB` | `54,958 B` |

---

## 4. On-Chain BCH-2026 Architecture & Per-Input Footprint

All 12 inputs share one identical **`70 B`** P2S locking bytecode `R` (`SHA256(blob1) == h0`, `TXINPUTCOUNT == 12`, dispatch via `OP_INPUTINDEX`). `blob1` (`8,433 B` in PROD, `8,440 B` in DEV8) defines all shared field/WHIR/Merkle/recursive kernels and role dispatchers (`HEAD`, `CODE_CORE`, `AIR_PART`, `TREE-0/1` unified, `TREE-2`), while the 8 outer recursive AIR & inner public-check sub-blobs (`28,195 B` total) are SHA-256-pinned inside `blob1` and verified across `IN 1..IN 6`.

### Per-Input Sizes & Patched Op-Cost (`PROD rollup_transfer`, `txBytes = 99,918 B`)

| Input | Role | Unlocking Size | `bchStdPatched` Op-Cost | Budget (`800*(41+len)`) | Utilization | Status |
|---:|---|---:|---:|---:|---:|:---:|
| `IN 0` | `HEAD + CHK_IC + INPUB_B` | `8,437 B` | `6,399,000` | `6,782,400` | `94.34%` | **PASS** |
| `IN 1` | `CODE_CORE + AIR_IN` | `8,728 B` | `6,933,000` | `7,015,200` | `98.83%` | **PASS** |
| `IN 2` | `AIR_A0` (Next-20 + DM-GL20 Rd) | `8,523 B` | `6,716,000` | `6,851,200` | `98.02%` | **PASS** |
| `IN 3` | `AIR_A1a + INPUB_A` | `9,105 B` | `7,136,000` | `7,316,800` | `97.53%` | **PASS** |
| `IN 4` | `AIR_A1b` (Inner WHIR Folds) | `8,900 B` | `7,028,000` | `7,152,800` | `98.26%` | **PASS** |
| `IN 5` | `AIR_B0a + AIR_B1` (SVR + Pub) | `8,816 B` | `7,038,000` | `7,085,600` | `99.33%` | **PASS** |
| `IN 6` | `AIR_B0b` (ZC + Shift + Copy) | `8,297 B` | `6,495,000` | `6,670,400` | `97.37%` | **PASS** |
| `IN 7` | `TREE-0p0` (12 leaves, K0=5) | `9,018 B` | `6,991,000` | `7,247,200` | `96.47%` | **PASS** |
| `IN 8` | `TREE-0p1` (11 leaves, K0=5) | `8,442 B` | `6,741,000` | `6,786,400` | `99.33%` | **PASS** |
| `IN 9` | `TREE-1p0` (13 leaves, K1=4) | `9,210 B` | `7,337,000` | `7,400,800` | `99.14%` | **PASS** |
| `IN 10` | `TREE-1p1` (3 leaves, K1=4) | `2,874 B` | `2,310,000` | `2,332,000` | `99.04%` | **PASS** |
| `IN 11` | `TREE-2` (13 leaves, K2=4) | `8,922 B` | `7,011,000` | `7,170,400` | `97.78%` | **PASS** |
| **Total** | **12 Inputs + 2 Outputs (NFT+FT)** | **`99,918 B`** | **`78.135M`** | **`79.811M`** | **`97.90%`** | **12/12 PASS** |

### Cross-VM & Cross-Program Summary (`192 / 192` Executions PASS)

| Proof Profile | Program | `txBytes` | `bchStd` | `bchCons` | `bchStdPatched` | `bchConsPatched` |
|---|---|---:|---|---|---|---|
| **PROD 128-bit** | `rollup_transfer` | `99,918 B` | 12/12 (`99.09%`) | 12/12 (`98.41%`) | 12/12 (`99.33%`) | 12/12 (`98.86%`) |
| **PROD 128-bit** | `fibonacci_loop` | `99,918 B` | 12/12 (`98.87%`) | 12/12 (`98.40%`) | 12/12 (`99.32%`) | 12/12 (`98.85%`) |
| **DEV8** | `rollup_transfer` | `99,790 B` | 12/12 (`98.62%`) | 12/12 (`98.10%`) | 12/12 (`98.99%`) | 12/12 (`98.53%`) |
| **DEV8** | `fibonacci_loop` | `99,790 B` | 12/12 (`98.57%`) | 12/12 (`98.12%`) | 12/12 (`99.09%`) | 12/12 (`98.56%`) |

### Key CashVM Engineering & Algebraic Optimizations

1. **Disjoint-Row Factored Horner & Tensor-Product Algebra (100% Bit-Exact):** Factored constant row selectors (`el9`, `el15`, `sTrP0`, `sPresSt`, `sExCopyMe`, `sT11`, `sSw1`, `sSt01`, `nSelBase`, `dmeZ5_14`, `notLast`, `isFirst`, `isLast`) outside Horner batches, compressed `Next-20` into 2 raw EF muls per lane, rewrote `zcR` as a 3-factor tensor product `(omZ6+z6*r)(omZ7+z7*r^2)(omZ8+z8*r^4)`, and precomputed shared `a^2..a^64` powers in `HEAD`.
2. **Deferred-`CANON17` Raw Kronecker Arithmetic & Zero-Loop Outlining:** Eliminated redundant `CANON17` reductions inside `TREE-0/1` `sumW`/`sumS`, SVR flushes, and `AIR` sub-loops; added `skipLoops: true` in `compact.mjs` to avoid outlining overhead inside `BEGIN..UNTIL` loops (`> 500k` ops saved).
3. **Unified `ROLE_T01` & Optimal `T1 = 13 + 3` Leaf Sharding:** Shared one role body across `IN 7..IN 10` (`-280 B` in `blob1`), split Tree-1 into `13 + 3` leaves (`-192 B` worst-case pruned Merkle sibling bound), and packed all proof chunks with `0 B` dummy padding and exact length checks on every single push (`sizeConstant: true`).

---

## 5. Compiled Production Artifacts (`onchain/out/`)

Generated by `node bch-zk-verifiers/stark/recursive-whir/onchain/encode.mjs --prod`:

| Artifact | Size | SHA-256 Digest |
|---|---:|---|
| `R.hex` | `70 B` | P2S Locking Bytecode (`h0 = c6b7c6fa257d5778e602e59bf9c1108964bdb6cea43c6e083da261347511c656`) |
| `blob1.hex` | `8,433 B` | `c6b7c6fa257d5778e602e59bf9c1108964bdb6cea43c6e083da261347511c656` |
| `blob_airK.hex` | `1,861 B` | `07831addf87960ba32ff5bf7e038b7e0bbeca6cd674c7cd5c872ee4b0ed1046f` |
| `blob_a0.hex` | `3,512 B` | `5b1694a611246e9e34a817ac9a32efaff01503af30d686fc1919efb1c0a40ed5` |
| `blob_a1a.hex` | `3,984 B` | `32bfff23e733a0abcf9f6c4e4085975960bb730c7c450f1d5f06ddc91876f52c` |
| `blob_a1b.hex` | `4,982 B` | `7abaf20193716af7758047b5ab2b3ae365970b84be9ccdec485c263d265f0759` |
| `blob_b0ab1.hex` | `6,112 B` | `9f4e59ffdb9fbdf2f68340ddb118ef96a95ef3ccbf026d8a4d388f4230e42ccd` |
| `blob_b0b.hex` | `4,488 B` | `28bdba3555eccce365996bdfb8824cf3ef83ab45703f457ef62b0a8b4a1cb582` |
| `blob_airIn.hex` | `1,927 B` | `f48083484b3fdc3492fd2dc125612b089225be63633f509b413aa15df1f0170f` |
| `blob_inpubA.hex` | `1,329 B` | `91f71dc747d224800589de6fcabf9b8cb241209699363331d95dcc9b09064b99` |

---

## 6. Verification & Adversarial Test Suites

Reproduce every result in this report with two commands:

```bash
# 1. Rust prover, inner/outer AIR degree checks & 52-defect mutation suite (9/9 PASS)
cargo test --release --manifest-path bch-zk-verifiers/stark/recursive-whir/prover/Cargo.toml

# 2. CashVM 7 kernel unit tests + 4-VM real-proof E2E suite (192/192 PASS) + 36 adversarial tampers (36/36 REJECTED)
node bch-zk-verifiers/stark/recursive-whir/onchain/test-tx.mjs

# 3. Live unmodified Bitcoin Cash Node v29.1.0 regtest smoke check (mempool + mining + par=1 block connect + 6/6 live tampers)
cd bch-zk-verifiers/stark/recursive-whir
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program rollup --prod --token
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node onchain/node-smoke.mjs --program fib --prod --token
```

- **Kernel Unit Tests (`7 / 7` PASS):** `FOLD_T0_BASE_K5`, `FOLD_EXT_K4`, `PACK_FP + FINAL_EVAL`, `EVAL_FINAL_MLE`, `EVAL_W0_REC`, `EVAL_SHIFT_T_13`, `HORNER_BLOB_CANON` verified against full-entropy Goldilocks EF reference outputs.
- **Rust AIR & WHIR Mutation Suite (`9 / 9` PASS):** Rejects 12/12 inner verifier defects, 24/24 outer trace mutations, 9/9 `INNER_CHAL` mutations, and 7/7 outer WHIR defects.
- **On-Chain Adversarial Tamper Suite (`36 / 36` REJECTED):** Covers `PUB96` (`PROG_HASH`, `STATE_IN`, `STATE_OUT`), `PROG320` control/immediate words, `CTX` output satoshis / CashToken NFT commitment / CashToken FT amount, `INNER_CHAL` values & non-canonical `>= P` limbs, all 9 pinned bytecode blobs (`blob1` + 8 AIR/INPUB blobs), all 6 `AUX_AIR6` partial sums, `AUX_INPUB`, `AUX_OUT`, `outEvals`, `a_final`, PoW nonce, Tree-0/1/2 leaves & Merkle siblings, zero-pad malleability, and `TXINPUTCOUNT != 12`.
