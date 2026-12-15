# `whir-m2-blake3`: 100% Hash-Only (Zero Poseidon2) Post-Quantum Private-Spend STARK on BCH-2026

A complete, end-to-end, zero-dependency Rust prover (native + `wasm32-wasip1` SIMD128) and BCH-2026 CashVM on-chain verifier for a **100% standard unmodified BLAKE3** depth-20 Merkle private-spend statement (`M2-BLAKE3`) — **zero Poseidon2, zero algebraic hash assumptions, full B1–B3 zero-knowledge, 128-bit conservative & standard Johnson soundness**, verifying inside **ONE single standard BCH-2026 transaction (`93,362 B <= 100,000 B`)**.

---

## 1. Executive Summary (Verified Measurements)

| Metric | 128-Bit Production (`fold=27, query=28`) | Fast Dev (`pow=8`) | BCH-2026 Limit / Target |
|---|---|---|---|
| **Statement** | Depth-20 standard 64-byte **BLAKE3** private-spend (`22` compressions: note commitment + nullifier `NF` + 20-level Merkle path to `ROOT`, bound to CashToken `CTX`) | Same | Zero Poseidon2 |
| **Soundness (`whir_bits.py`)** | **`128.31` bits** conservative / **`128.80` bits** standard (`129.41` DKT26; `meetsFloor: True`) | Dev mode (`pow=8`) | `>= 128.0` bits both |
| **Zero-Knowledge** | Full **B1–B3** (16 B leaf salts, independent AIR/Shift & unforgeable `TAG_BLIND=4` GKR-LogUp row blinding, Libra fold masks) | Same | Full B1–B3 ZK |
| **Total BCH-2026 Transaction** | **`93,362 B`** (`91.17 KB`) | `92,827 B` (`90.65 KB`) | `<= 100,000 B` (1 std tx) |
| **Benchmark Score (`tx + 12·|R|`)** | **`94,202 B`** | `93,667 B` | 1 standard BCH tx |
| **Inputs** | **`12`** (all sharing identical `70 B` P2S locking bytecode `R`) | `12` | Standard P2S |
| **Locking Bytecode `R`** | **`70 B`** | `70 B` | `<= 201 B` |
| **Code Blobs (`IN 1` / `IN 2`)** | `CODE_CORE = 9,259 B` (raw `11,390 B`) / `CODE_AIR = 5,516 B` | `9,268 B` / `5,516 B` | `<= 10,000 B` each |
| **Max Input Unlocking Size** | **`9,551 B`** (`IN 0 HEAD`) | `9,551 B` | `<= 10,000 B` |
| **Max Op-Cost (`bchStdPatched`)** | **`98.64%`** (`IN 0 HEAD`; BCHN 29.1.0 `OP_DEFINE` billing) | `98.60%` | `<= 100.00%` |
| **Max Hash Iterations** | **`15.9%`** (`IN 10 TREE-2p0`, `429 / 2,703`) | `16.0%` | `<= 100.0%` |
| **Transaction Malleability** | **`0 B`** (every zero-pad & stack item exact-checked) | `0 B` | `0 B` |
| **Proof Size (raw binary)** | **`64,846 B`** (`gkr=9,000`, `outer=3,480`, `whir_meta=1,144`, `fp=3,072`, `trees=48,150`) | `64,142 B` | — |
| **Native Rust Prover (1-thread / 8-core PoW)** | **`45.08 s`** (incl. 12×27b + 3×28b PoW); **`0.80 ms`** native verify | **`3.70–5.05 s`** prove; **`0.74–1.28 ms`** verify | — |
| **Prover Peak RSS** | **`700.7 MB`** (streaming Merkle Drop-Tree-0) | **`700.7 MB`** | `<= 3,000 MB` |
| **WASM (`wasm32-wasip1` SIMD128)** | Binary **`1,227,606 B`** (`1.17 MB`), zero external crates | **`64.97 s`** prove / **`8.92 ms`** verify (`node:wasi`, **bit-exact match with native**) | Clean WASM build |
| **All 4 BCH-2026 VMs** | **`bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched`: ALL PASS** | ALL PASS | 4/4 VMs |
| **Unmodified BCHN v29.1.0 Regtest** | **PASS (`-acceptnonstdtxn=0`, `upgrade12=0`, `par=1`)** — mempool accepted, mined & block-connected; **median `40.91 ms`** single-thread verify (`min 28.44 ms`, `max 46.73 ms`, 5 reps); **5/5** tampers rejected | Verified via `--dry-run` | Real BCHN v29.1.0 |
| **Adversarial Tamper Suites** | **12/12** Rust native + **34/34** CashVM + **5/5** real BCHN v29.1.0 (policy & consensus) | **100% REJECTED** | 0 false accepts |

---

## 2. Protocol & Architecture

### 2.1 Zero-Poseidon2 Standard BLAKE3 Private-Spend AIR (`8,192 × 32`)
- **22 standard unmodified single-chunk 64-byte BLAKE3 compressions** (`c = 0`: note commitment `BLAKE3(sk || value_tag)`, `c = 1`: nullifier `NF = BLAKE3(sk || domain_nf)`, `c = 2..21`: 20-level Merkle inclusion proof up to public `ROOT`), bound in Fiat-Shamir to BCH transaction output commitment `CTX` (including CashToken NFT commitments & FT amounts).
- **256 rows per compression (`22 × 256 = 5,632 <= 6,144`):** padding each compression from 232 to 256 rows makes **every** selector, G-index, message schedule, IV, and `T_XOR4` table **100% analytic** (zero preprocessed Merkle commitment!).
- **Cyclic `+1 mod 8` shift bijection on bits 0..2:** only `4` shifted columns (`c4, c5, c6, c7`), giving an ultra-compact `EVAL_SHIFT_T_M2` on CashVM.
- **38 analytic AIR constraints** + **16 degree-1-denominator LogUp slots** (batched into 4 groups of 4 fractions per row = `32,768` GKR leaves, `d = 15`).
- **Full Unforgeable Zero-Knowledge (`B1–B3`):**
  - `c = 24..27` and cross-half `(c = 15, local 248..255)` vs `(c = 31, local 248..255)` inject random cancelling LogUp fractions under an unforgeable dedicated bus tag `TAG_BLIND = 4` (never emitted by `c = 0..23`), blinding every GKR layer including layer 0 without allowing `T_XOR4` table forgery.
  - `c = 28..31` provide independent row blinding for outer AIR and Shift evaluations.
  - 16-byte leaf salts (`B1`) + Libra fold masks (`B3`) on `z[12..19]`.

### 2.2 1-Phase `d = 15` GKR-LogUp + Batched Degree-6 Zerocheck
- **Zero Tree 0b:** Instead of committing a second LogUp running-sum trace, a 15-layer GKR-LogUp binary tree (`105` deg-3 sumcheck rounds = `9,000 B`) proves `P_0 / Q_0 = 0` with `Q_0 ≠ 0` (proving all `131,072` atomic denominators nonzero).
- **Batched Leaf Verification:** The GKR leaf claim `(P_leaf, Q_leaf)` at `r_leaf` is batched directly into the existing 13-round outer Zerocheck at degree 6 (`SC_DEG6`), saving a separate `1,608 B` sumcheck and requiring **zero** extra WHIR opening points.

### 2.3 3-Round `Goldilocks³` WHIR (`M0 = 19, LB0 = 8, K = [5, 4, 3]`)
- Base field `p = 2^64 - 2^32 + 1`, cubic extension `F_{p^3} = F_p[X]/(X^3 - 7)` (`~192`-bit challenges).
- `M0 = 19` (`2^19 = 524,288` base-field slots = `8,192 × 32 × 2` with B2 blinding half), `LB0 = 8` (`N0 = 2^27`), `foldFactors = [5, 4, 3]`, `domainShrink = [1, 1]`, `oodSamples = [1, 1]`, `queries = [26, 17, 14]`, `treeHeights = [22, 22, 22]`, `M_FINAL = 7` (`128` final-poly coefficients = `3,072 B`).
- **Production PoW:** `fold = [27, 27, 27]` (12 fold sumcheck rounds) + `query = [28, 28, 28]` (3 query draws), `<= 28`-bit per-site cap.

### 2.4 12-Input 2-Blob BCH-2026 CashVM Architecture
- **Shared Locking Bytecode `R` (`70 B <= 201 B`):** enforces `TXINPUTCOUNT == 12`, identical `UTXOBYTECODE == ACTIVEBYTECODE` on all 12 inputs, loads `CODE_CORE` from `IN 1` push 0 after checking `SHA256 == h0`, defines `-1` and invokes `-1`.
- **Clean 2-Blob Split (`CODE_CORE` + `CODE_AIR`):**
  - `IN 1` (`CODE_CORE = 9,259 B`): core CashIR Lean-4-certified `Goldilocks³` arithmetic, GKR, WHIR kernels, `EVAL_W0_M2`, `EVAL_FINAL_MLE`, and role dispatch (`IN 1` also computes `a_final(r_fin) * W_FINAL_V` so `IN 0` stays under 100% op-cost!).
  - `IN 2` (`CODE_AIR = 5,516 B`): `EVAL_M2_AIR_AND_LEAF` (all 38 BLAKE3 AIR constraints + 16 LogUp leaf slots), SHA256-verified against `hAir` and loaded **only** on `IN 2`, keeping every blob well under `10,000 B` and eliminating `EVAL_AIR` `OP_DEFINE` baseline cost on all 11 other inputs.

---

## 3. Exact Per-Input BCH-2026 Metrics (128-Bit Production PoW Proof)

Measured on `bchStdPatched` (stock BCHN 29.1.0 `OP_DEFINE` billing) with real CashToken `CTX` binding (`tx = 93,362 B`, `score = 94,202 B`):

| Input | Role | Unlocking (B) | Zero-Pad (B) | Op-Cost | Budget % | Hash Iters | 4 VMs (`bchStd`/`bchCons`/Patched) |
|---:|---|---:|---:|---:|---:|---:|:---:|
| `IN 0` | `HEAD` (CTX + Outer ZC/Shift + 3-rd WHIR + PoW) | `9,551` | `0` | `7,568,964` | `98.64%` | `428 / 4,796` (`8.9%`) | PASS |
| `IN 1` | `CODE_CORE` + `EVAL_W0_M2` + `EVAL_FINAL_MLE` | `9,287` | `0` | `6,716,316` | `90.00%` | `145 / 4,664` (`3.1%`) | PASS |
| `IN 2` | `CODE_AIR` + `EVAL_M2_AIR_AND_LEAF` | `5,820` | `250` | `4,547,478` | `96.99%` | `232 / 2,930` (`7.9%`) | PASS |
| `IN 3` | `GKR-p0` (Layers 0..10 + `Q0 != 0` check) | `8,646` | `3,250` | `6,652,460` | `95.72%` | `365 / 4,343` (`8.4%`) | PASS |
| `IN 4` | `GKR-p1` (Layers 11..14 -> `HANDOFF_1`) | `6,892` | `2,450` | `5,318,039` | `95.88%` | `314 / 3,466` (`9.1%`) | PASS |
| `IN 5` | `TREE-0p0` (9 leaves, base `K=5` fold + `EQ_POW`) | `8,684` | `1,250` | `6,364,142` | `91.18%` | `514 / 4,362` (`11.8%`) | PASS |
| `IN 6` | `TREE-0p1` (9 leaves, base `K=5` fold + `EQ_POW`) | `8,748` | `1,250` | `6,444,774` | `91.66%` | `518 / 4,394` (`11.8%`) | PASS |
| `IN 7` | `TREE-0p2` (8 leaves, base `K=5` fold + `EQ_POW`) | `7,932` | `1,250` | `5,897,179` | `92.46%` | `477 / 3,986` (`12.0%`) | PASS |
| `IN 8` | `TREE-1p0` (9 leaves, EF `K=4` fold + `EQ_POW`) | `8,679` | `0` | `6,014,517` | `86.22%` | `538 / 4,360` (`12.3%`) | PASS |
| `IN 9` | `TREE-1p1` (8 leaves, EF `K=4` fold + `EQ_POW`) | `7,703` | `0` | `5,478,220` | `88.43%` | `493 / 3,872` (`12.7%`) | PASS |
| `IN 10` | `TREE-2p0` (7 leaves, EF `K=3` fold + `FINAL_EVAL`) | `5,366` | `0` | `4,029,397` | `93.15%` | `429 / 2,703` (`15.9%`) | PASS |
| `IN 11` | `TREE-2p1` (7 leaves, EF `K=3` fold + `FINAL_EVAL`) | `5,494` | `0` | `4,041,268` | `91.27%` | `437 / 2,767` (`15.8%`) | PASS |
| **Total** | **12 inputs, 1 standard BCH-2026 tx** | **`93,362 B` tx** | **`9,700 B`** | **`69,072,754`** | **max `98.64%`** | **`4,890` iters** | **48 / 48 PASS** |

---

## 4. Security Verification (`whir_bits.py`)

Verified directly against [`zk-verifier-bench/stark/calc/whir_bits.py`](../../../../zk-verifier-bench/stark/calc/whir_bits.py) using [`calc/m2-blake3-cons.system.json`](calc/m2-blake3-cons.system.json) and [`calc/m2-blake3-std.system.json`](calc/m2-blake3-std.system.json):

- **Conservative Johnson (`multifoldConservative: true`):**
  - `lambda_IOP = 128.31` bits (binding `r1_query`, `mus = [5, 7, 3]`), `lambda = 128.00` bits, DKT26 = `129.41` bits, **`meetsFloor: True`**
- **Standard Johnson (`multifoldConservative: false`):**
  - `lambda_IOP = 128.80` bits (binding `r1_query`, `mus = [6, 10, 3]`), `lambda = 128.00` bits, DKT26 = `129.41` bits, **`meetsFloor: True`**
- **GKR-LogUp Soundness (`Goldilocks³`, `|F| ≈ 2^192`):**
  - LogUp RLC (`131,072` atomic terms): `> 175` bits
  - 15-layer GKR sumcheck (`105` deg-3 rounds): `> 183` bits
  - Outer ZC/Shift/Batching (`>= 176.21` bits per `whir_bits.py`)

---

## 5. Verification & Adversarial Test Results

### 5.1 Rust Native & WASM Suite (`prover/`)
- `cargo build --release`: clean native binary (`1.1 MB`, zero external crates).
- `cargo build --release --target wasm32-wasip1`: clean WASM SIMD128 binary (`1,227,606 B`), verified under Node `node:wasi` with **bit-exact identical proof bytes** to native (`64,142 B`).
- `whir-m2-blake3-prover self-test`: **ALL PASSED** — BLAKE3 `""` standard test vector, 8,192-row AIR, 32,768-leaf LogUp, 15-layer GKR-LogUp, end-to-end 3-round WHIR proof, multi-seed B1/B2/B3 + GKR layer-0 ZK check, and **12/12 adversarial/defect rejections** (wrong Merkle path, wrong nullifier, wrong BLAKE3 round, wrong `T_XOR4` lookup, wrong GKR sumcheck coeff, wrong WHIR fold/query/Merkle sibling, wrong PoW, tampered `CTX`, tampered `ROOT`, non-canonical field limb).

### 5.2 BCH-2026 CashVM End-to-End Suite (`onchain/test-tx.mjs`)
- **3/3 Distinct Real Proofs Accepted across ALL 4 BCH-2026 VMs (`144 / 144` input evaluations):**
  1. Fast (`tree=0, note=318, pow=8`, `vec0` outputs): `92,827 B` tx, `maxOp = 98.60%`, 4/4 VMs PASS
  2. **128-bit Prod PoW** (`tree=0, note=318, fold=27/query=28`, `vec0` outputs): **`93,362 B`** tx, `maxOp = 98.64%`, 4/4 VMs PASS
  3. Custom Witness & CashToken NFT+FT `CTX` (`tree=1, note=777, pow=8`): `93,583 B` tx, `maxOp = 98.68%`, 4/4 VMs PASS
- **34/34 On-Chain Adversarial Tampers Rejected (`100%` rejection on BOTH `bchStdPatched` AND `bchConsPatched`):**
  - Output `CTX` satoshis (`+1 sat`), CashToken NFT commitment bit flip, CashToken FT amount (`+1`)
  - Nullifier `NF`, Merkle `ROOT`, `CODE_CORE` blob, `CODE_AIR` blob
  - `AUX24_W`, `AUX48_AL` (`AIR_V` & `LEAF_V`)
  - GKR layer 0 boundary, GKR layer 5 & 13 sumcheck coeffs, `HANDOFF_0`, `HANDOFF_1` (`P_leaf`)
  - Outer Zerocheck deg-6 coeff, `col_eval`, Outer Shift deg-2 coeff
  - WHIR R0 fold sumcheck coeff, R0 fold PoW nonce, R0 query PoW nonce, `final_poly` coeff, `SHARED` challenge
  - Tree 0/1/2 leaves, Merkle siblings, and `OUT48` (`S` and `W` partial sums)
  - Zero-pad byte flips (`0x00 -> 0x01`) on `IN 2`, `IN 3`, `IN 4`, and `IN 5` (proving **0 B malleability**)

### 5.3 Unmodified BCHN v29.1.0 Regtest Smoke Check (`onchain/node-smoke.mjs`)
Verified end-to-end against stock **`Bitcoin Cash Node Daemon version v29.1.0-b31ed10b4`** (`regtest=1`, `upgrade12activationheight=0`, `acceptnonstdtxn=0`, `maxscriptcachesize=0`, `maxsigcachesize=0`, `par=1`, `debug=bench`):
- **Policy Sanity Probe:** `201 B` bare-P2S ALLOWED, `202 B` bare-P2S REJECTED (`64: scriptpubkey`), `minrelaytxfee = 1000 sat/kB` (`1.0 sat/B`).
- **128-Bit Production Proof (`fold=27, query=28`, P2PKH output, `92,786 B` tx, `12` inputs, `R = 70 B`, fee `120,000 sats = 1.293 sat/B`, `maxOp = 98.61%`, `totalOp = 69,021,962`):**
  - **Funding Tx (`1,133 B`, `12 × 70 B` bare-P2S UTXOs):** `testmempoolaccept` ALLOWED, `sendrawtransaction` OK, mined via `generatetoaddress`.
  - **Relay Policy & Mining:** `testmempoolaccept` **ALLOWED** (`81.35 ms` RPC), `sendrawtransaction` **OK**, mined into block via `generatetoaddress` (mempool drained to 0).
  - **Block-Connect Consensus (fresh UTXOs, never in mempool):** `submitblock` **ACCEPTED**; single-threaded BCHN `Verify 12 txins` (`debug=bench`, 5/5 reps of `validateblocktemplate`): **median `40.91 ms`** (`min = 28.44 ms`, `max = 46.73 ms`; wall-clock median `44.75 ms`).
- **Adversarial Tampers on Live Unspent UTXOs (5/5 REJECTED by BOTH policy & consensus):**
  1. Tampered `CTX` output value (`+1 sat` on output 0) -> policy `16: mandatory-script-verify-flag-failed`, consensus `blk-bad-inputs`
  2. Tampered `NF` (`IN 0` push 0 bit flip) -> policy `16: mandatory-script-verify-flag-failed`, consensus `blk-bad-inputs`
  3. Tampered `blob1` / `CODE_CORE` (`IN 1` push 0 bit flip) -> policy `16: mandatory-script-verify-flag-failed`, consensus `blk-bad-inputs`
  4. Tampered Tree 0 Merkle sibling (`IN 6` push 2 bit flip) -> policy `16: mandatory-script-verify-flag-failed`, consensus `blk-bad-inputs`
  5. Tampered zero-pad byte (`IN 3` `GKR-p0` pad, 0 B malleability) -> policy `16: mandatory-script-verify-flag-failed`, consensus `blk-bad-inputs`

---

## 6. Reproducing Everything

```bash
# 1. Build native & WASM provers (zero external crates)
cd bch-zk-verifiers/stark/whir-m2-blake3/prover
cargo build --release
RUSTFLAGS="-C target-feature=+simd128" cargo build --release --target wasm32-wasip1

# 2. Run native Rust self-test (honest + ZK + 12 adversarial rejections)
./target/release/whir-m2-blake3-prover self-test

# 3. Compile R.hex (70 B), blob1.hex (9,259 B), blob2.hex (5,516 B)
cd ../..
node whir-m2-blake3/onchain/encode.mjs --meta /tmp/m2-prod-00.json

# 4. Run full end-to-end BCH-2026 CashVM test suite (3 real proofs x 4 VMs + 34 tampers)
node whir-m2-blake3/onchain/test-tx.mjs

# 5. Run unmodified BCHN v29.1.0 regtest smoke check (128-bit prod PoW, mainnet policy -acceptnonstdtxn=0)
BCHN_BIN=~/BCH-infra/bitcoin-cash-node-29.1.0/bin node whir-m2-blake3/onchain/node-smoke.mjs --prod
# (Add --fast for ~4s dev proof, --token for real on-chain CashToken NFT+FT, or --dry-run without bitcoind)

# 6. Verify 128-bit conservative & standard soundness
python3 ../../zk-verifier-bench/stark/calc/whir_bits.py --system whir-m2-blake3/calc/m2-blake3-cons.system.json --text
python3 ../../zk-verifier-bench/stark/calc/whir_bits.py --system whir-m2-blake3/calc/m2-blake3-std.system.json --text
```
