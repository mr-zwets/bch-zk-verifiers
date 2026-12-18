# Engineering Decision Record: Stage 3 (`REC3-RV32IM-v1`) — 1-Tx vs. 2-Tx Chained Settlement on BCH-2026

**Date:** 2026-12-18  
**Status:** **Adopted — Path A (Balanced 2-Tx Chained Settlement in 1 Block via Stateless `TCAT` CashToken Verification Ticket)**  
**Reviewed by:** 3 independent audits (CashVM Op-Cost Surgeon, BCH Protocol & Covenant Architect, ZK Ecosystem & Benchmark Strategy Critic)

---

## 1. Executive Decision

We adopt **Path A**: freeze the audited `128.63`-bit conservative `[BCIKS20]` Johnson Rust prover (`prover/`, `9/9` tests PASS, `41/41` mutations rejected, `0` ELF bytes on L1) and settle compiled `RV32IM` ELF32 proofs (`fibonacci.elf`, `rollup_transfer.elf`) atomically in **1 block via 2 balanced chained standard BCH-2026 transactions** (`TX 1 ~80–85 KB` + `TX 2 ~72–78 KB`, both `< 90%` op-cost, `0 B` dummy padding, `0 B` malleability) linked by a **stateless `TCAT` CashToken verification ticket** on unmodified **Bitcoin Cash Node `v29.1.0`**.

**Why Path B (1-tx prover redesign) and Path C (1-tx CashVM-only optimization) were rejected:**
- **Path C (pure CashVM, zero prover changes)** is **mathematically impossible**: the audited irreducible CashVM floor is **`99.1M–104.6M` ops** vs. BCH-2026's hard `79.96M`-op 1-tx ceiling (`+19–25M` over) and `~105–110 KB > 100,000 B`.
- **Path B (prover + outer AIR redesign for 1 tx)** is a **mathematical dead end under strict `>= 128.00`-bit conservative `[BCIKS20]` Johnson**:
  - Reverting `5`-row `DM-GL16` to `10`-row perms overflows `M0 = 19` (`1,272 × 10 = 12,720 > 8,192` rows).
  - Even the *best-case* `5`-row merged-S-box + stride-8 ELF + aligned transcript redesign still hits **`82.6M–84.1M` ops > `79.96M`** and `33 > 32` super-blocks — AND even if a `99.5 KB` squeeze were possible, it would leave `< 500 B` for a Stage 4 CashTokens rollup vault + batch DA, forcing 2 transactions in Stage 4 anyway.

---

## 2. The BCH-2026 1-Tx Op-Cost Conservation Law

Under BCH-2026 consensus (Upgrade 12 / May 2026 CashVM) and stock BCHN `v29.1.0` standard relay policy (`-acceptnonstdtxn=0`):
- Per-input op-cost limit: $\text{budget}_i = 800 \times (41 + \text{len}(\text{scriptSig}_i))$
- Standard transaction byte limit: $\text{txBytes} \le 100{,}000\text{ B}$

Summing across all $N$ inputs of any standard transaction (`41 B` per input header + `scriptSig` + `~50+ B` tx framing and outputs):

$$\sum_{i=0}^{N-1} \text{opCost}_i \le 800 \times \sum_{i=0}^{N-1} (41 + \text{len}(\text{scriptSig}_i)) \le 800 \times (\text{txBytes} - 50) \le \mathbf{79{,}960{,}000\text{ ops}}$$

**Key Corollary (Strict Conservation):** Adding more inputs to a `<= 100 KB` transaction does **not** increase its transaction-wide op-cost budget — every `+41 B` input header grants `+32,800` ops while consuming `41 B` (`-32,800` ops) of `scriptSig` capacity (net `<= 0`). For reference, Stage 2 (`recursive-whir`, tiny `128 × 16` MiniVM, `99,918 B`) already consumed **`78.135M / 79.811M` ops (`97.90%`)**, leaving only `1.68M` ops spare.

---

## 3. Audited Component Op-Cost Breakdown (`REC3-RV32IM-v1`, `bchStdPatched`)

Measured directly against the on-disk CashVM modules (`VMS.looseStdPatched`, full-entropy `51 B` `pk17` inputs):

| Component | Measured On Disk | Blob Size | Audited CashVM Floor (Prover Untouched) | Notes |
|---|---:|---:|---:|---|
| Outer WHIR `TREES` (`T0+T1+T2`, 52 SHA-256 leaves) | `30.39M` | — | **`29.8M`** | Identical to Stage 2 `IN 7..11` |
| `HEAD + CHK_IC` (`SC_DEG9` × 13, `CHK_IC` `5,069 B`) | `6.50M` | — | **`6.1M`** | `1.86M` ZC + `0.81M` IC canon |
| `CODE_CORE + EVAL_W0_REC + HORNER(64+32)` | `2.30M` | `5,615 B` | **`2.1M`** | `0.88M` `W0` + `1.15M` Horner |
| Direct `RV32IM_EVAL` (`AIR + LEAF + PUB_ROW`) | `6.55M` | `6,366 B` | **`5.8M`** | `3.38M + 2.56M + 0.61M`, 100% bit-exact |
| `INPUB_A` (`3.63M`) + `INPUB_B` (`4.96M`) | `8.59M` | `1,998 B` | **`7.2M`** | `23×` `EVAL_EQ_POW_BASE` (`2.16M`) + `45`-var GKR `eq` |
| Outer AIR `P0` (`DM-GL16` 5-row, `150 × x^7`, 197c) | `14.15M` | `3,679 B` | **`9.8M`** | `150 × 25.7k = 3.85M` irreducible `SBOX7_PK`s |
| Outer AIR `P1` (`Tree 0/1`, `K=[6,5]` 3-CRT folds, 92c) | `14.65M` | `3,157 B` | **`11.0M`** | `BF_K5 -> PAIRK/COLSK` saves `~1.8M` |
| Outer AIR `P2a` (Tree 1 Merkle + `acc_s0` + ELF hdr, 160c) | `6.68M` | `2,205 B` | **`5.3M`** | 100% bit-exact |
| Outer AIR `P2bc` (`320` ROM + `320` INIT stream, 24c) | `50.48M` *(pre-rewrite)* | `4,584 B` | **`9.5M–12.0M`** | `640` entries misaligned mod `11` (`gcd(7,11)=gcd(3,11)=1`) |
| Outer AIR `P3a + P3b` (Transcript, 4-ary GKR, PoW, qIdx, 297c) | `70.45M` *(pre-rewrite)* | `12,986 B` | **`12.5M–15.5M`** | Disjoint `SUM_ROWS` + `ic` pre-slice + Karatsuba `E3_MUL` |
| **TOTAL (Prover Untouched)** | **`210.7M`** | `43.4 KB` | **`99.1M–104.6M`** | **`+19.1M to +24.6M` OVER `79.96M` 1-Tx Ceiling!** |

---

## 4. Comparison of Alternatives

| Variant | Txs / Blocks | Total Size | Total Ops vs. Budget | Max Input Op% | Stage 4 Vault Headroom | Prover Rewrite? | Unmodified BCHN `v29.1.0`? |
|---|---|---:|---:|---:|---|---|---|
| Stage 1 (`minivm-v2`, 64-cyc VM) | `1 tx / 1 blk` | `35.6 KB` | `~27M / 28.5M` | `~95%` | `~64 KB` | No | Yes (`9.6 ms`) |
| Stage 2 (`recursive-whir`, MiniVM) | `1 tx / 1 blk` | `99.9 KB` | `78.1M / 79.8M` | `99.35%` | `< 120 B` | No | Yes (`24.1 ms`) |
| **Stage 3 — Path A (Adopted)** | **`2 txs / 1 blk`** | **`~155 KB`** (`~82 + ~75`) | **`~110M / 124M`** | **`< 90%`** | **`~22–28 KB` FREE in `TX 2`** | **No** | **Yes (`~35–40 ms`)** |
| Stage 3 — Path C (CashVM only, 1 tx) | `1 tx` | `~105–110 KB` | `99.1M+ / 79.96M` | `> 124%` | Impossible | No | **NO (fails)** |
| Stage 3 — Path B (Prover redesign, 1 tx) | `1 tx` | `~102–105 KB` | `82.6M+ / 79.96M` | `> 103%` | Impossible (`< 500 B`) | Full rewrite | **NO (still over!)** |
| Stage 3 @ `200 KB` Relay Policy (2028) | `1 tx / 1 blk` | `~140–150 KB` | `~110M / 115M` | `< 95%` | `~50 KB` | No | Relay-policy only (0 fork) |

---

## 5. Exact Adopted Path A Protocol: Balanced 2-Tx + Unforgeable `TCAT` Ticket

### 5.1 Critical Security Invariant — Why Bare-P2S Alone Is Forgeable
CashVM has **no `OP_PARENTTX` introspection**. Passing `H_bridge` inside a plain bare-P2S locking script without a CashToken would allow any attacker to fund `R_tx2` from an ordinary P2PKH wallet with a forged `H_bridge`, bypassing `TX 1` completely.

### 5.2 Unforgeable Stateless CashToken Verification Ticket (`TCAT`)
We use a separate, stateless **CashToken minting-baton (`TCAT`)** (zero hash cycle, zero `OP_*HASNFT` ambiguity, zero Rollup Vault contention during `TX 1`):

1. **One-Time Genesis (`T`):**
   - Choose an unspent genesis outpoint `(txid_G, vout=0)` → **`TCAT = txid_G`** (fixed `32 B` constant).
   - Compile `R_tx2(TCAT)` (`~70 B` bare-P2S `<= 201 B`; `TCAT` and checks live in SHA-256-pinned `CODE_CORE_TX2`).
   - Compile `R_tx1(TCAT, R_tx2)` (`~70 B` bare-P2S `<= 201 B`; `TCAT` and `R_tx2` live in SHA-256-pinned `CODE_CORE_TX1`).
   - Genesis TX mints `K >= 1` minting NFTs (`TCAT || 0x02`, empty commitment, `0` FT) locked **exclusively to `R_tx1`**. No other `TCAT` tokens exist.

2. **`TX 1` (`~80–85 KB`, `10–11` inputs, `~55–62M` ops `< 90%`) — Balanced First Half + Stateless Ticket Mint:**
   - **Inputs:** `IN 0` holds the `TCAT || 0x02` minting baton (`UTXOTOKENCATEGORY(0) == TCAT || 0x02`, `amount == 0`, `commitment == 0x`); `IN 1..M1-1` are `R_tx1` worker UTXOs with **no tokens** (`UTXOTOKENCATEGORY(i) == 0x`). **Never touches the Stage 4 Rollup Vault.**
   - **Work (Byte-to-Op Balanced — Zero Dummy Padding!):** Runs `TREE-0` (`23` leaves, `~22 KB` real proof bytes, `~13.7M` ops) + `CHK_IC` + `RV32IM_EVAL` (`rv32Air + rv32Leaf + pubRow`) + `INPUB_A/B` + `P2a` + rewritten `P2bc` + rewritten `P3`, producing `partialAir_TX1 (24 B)` and `T0_sumW_sumS (48 B)`.
   - **Bridge Digest (`32 B <= 40 B` CashToken NFT commitment):**
     ```
     H_bridge = SHA256("rec3-bridge-v1" || pubStmt_180B || ctx32_32B || SHA256(innerChal)_32B
                       || SHA256(outEvals)_32B || rZc_312B || alphaAir_24B
                       || partialAir_TX1_24B || T0_sumW_sumS_48B)
     ```
   - **Enforced Outputs (`CODE_CORE_TX1`):**
     - `OUT 0` (Self-preserving baton): `OUTPUTBYTECODE(0) == UTXOBYTECODE(0)` (`R_tx1`), `OUTPUTTOKENCATEGORY(0) == TCAT || 0x02`, `amount == 0`, `commitment == 0x`, `OUTPUTVALUE(0) == UTXOVALUE(0)`.
     - `OUT 1` (Single-use immutable ticket): `OUTPUTBYTECODE(1) == R_tx2`, `OUTPUTTOKENCATEGORY(1) == TCAT` (exact `32 B` immutable NFT), `amount == 0`, `commitment == H_bridge` (`32 B`), `OUTPUTVALUE(1) >= 1,000` sats.
     - `OUT k >= 2` (optional fee change): MUST NOT carry category `TCAT`.

3. **`TX 2` (`~72–78 KB`, `9–10` inputs, `~50–53M` ops `< 90%`) — Atomic WHIR Finalization + Settlement:**
   - **Inputs:** `IN 0` (`HEAD`) spends `TX 1`'s `OUT 1` ticket (`UTXOTOKENCATEGORY(0) == TCAT` [exact `32 B`], `amount == 0`, `commitment == H_bridge`); `IN 1..M2-1` are `R_tx2` worker UTXOs (`UTXOTOKENCATEGORY(i) != TCAT`). *(In Stage 4, the Rollup Vault UTXO `VCAT` joins `TX 2` with `~22–28 KB` of free headroom for vault state, DA, and withdrawals!)*
   - **Work:** Runs `HEAD` (outer FS + `SC_DEG9/2` + `EVAL_W0_REC` + `HORNER`) + `TREE-1 + TREE-2` (`29` leaves, `~24 KB`, `~16.7M` ops) + `P0a/P0b` + `P1a/P1b` (`partialAir_TX2`), combines `airV = partialAir_TX1 + partialAir_TX2`, checks `H_bridge_tx2 == UTXOTOKENCOMMITMENT(0)`, checks `eq(tau, rZc) * airV == zc_claim`, checks `T0_sumW_sumS` in outer WHIR, **burns `TCAT`** (enforces ZERO outputs carry category `TCAT`), and binds `CTX` (including CashToken NFT+FT settlement output)!

### 5.3 Stock BCHN `v29.1.0` Same-Block Chaining & Live Tamper Gate
- BCHN removed unconfirmed ancestor/descendant chain limits in `v23.0.0`, so `TX 1 -> TX 2` relays 0-conf under `-acceptnonstdtxn=0` and mines in **1 block** (`generatetoaddress` / `submitblock`).
- Live BCHN `v29.1.0` adversarial tamper suite MUST reject (both policy & consensus):
  1. Forged P2PKH-funded ticket at `R_tx2` (missing `TCAT` — proves unforgeability!)
  2. Unburned `TCAT` carried into a `TX 2` output
  3. Baton drain / downgrade on `TX 1 OUT 0`
  4. `H_bridge` mismatch between `TX 1` and `TX 2`
  5. Tampered `PROG_HASH_GL16` / `pub_out` / `CTX` output value
  6. Tampered `INNER_CHAL`, `blob1`, Merkle sibling, and zero-pad byte (`0 B` malleability)

---

## 6. Value for 2028 BCH Upgrade Discussions & Explicit Re-Evaluation Gate

- **Empirical BCH-2028 data point:** Consensus already permits `1 MB` transactions; raising BCHN's **non-consensus** default standard relay limit from `100 KB` to **`200–256 KB`** (zero consensus fork!) immediately collapses Stage 3 + Stage 4 from a 2-tx `TCAT` chain (`~155 KB`) into **1 single atomic transaction (`~140–150 KB`)**, executing in `~35–40 ms` single-threaded while preserving the linear `opCost ∝ bytes` DoS bound.
- **Explicit re-evaluation gate for 1-tx packing on 100 KB:** Only revisit 1-tx compression if either (a) a new algebraic/proof construction drops total CashVM ops to **`<= 65M` ops** (preserving `>= 15 KB` of vault headroom inside `100 KB`), or (b) default BCHN standard relay size rises to `>= 200 KB`.

---

## 7. Empirical Addendum (Measured After Full 770-Constraint Bit-Exact CashVM Implementation)

Once all 770 outer AIR constraints were implemented and verified **100% bit-exact against Rust `parity.air_v`** across all 4 real proofs (`{fibonacci.elf, rollup_transfer.elf} × {DEV8, PROD}`), exact `bchStdPatched` measurements revealed two empirical floors higher than the pre-implementation audit estimate:
- `P2bc` (640 ROM+INIT entries misaligned mod `11`, `gcd(7,11) = gcd(3,11) = 1`): **`31.8M` ops** (down from `50.48M`, empirical floor `~25–27M` vs. projected `9.5–12.0M`).
- `P3` (`216` GKR SC + `90` ZC SC ring updates + `300+` `EQ_ROW_D` + `86` `PubSqz` + `430` `PubAbs`): **`41.31M` ops** (down from `70.45M`, empirical floor `~35–37M` vs. projected `12.5–15.5M`).
- Total measured system ops: **`161.9M` ops** (`107.3M` outer AIR + `54.6M` WHIR/HEAD/RV32/INPUB), exceeding the hard 2-tx absolute conservation ceiling (`2 × 79.96M = 159.9M` ops; real 2-tx byte budget without dummy padding is only `~131–147M` ops).

**Adopted Implementation (3 Balanced Chained Standard Txs in 1 Single Block via Capability-Typed `TCAT` Ticket):**
- **`TX 1` (`~85 KB`, `~59M` ops, `~86%`):** Spends `TCAT || 0x02` minting baton (`R_tx1`) → preserves `TCAT || 0x02` at `OUT 0` (`R_tx1`), mints **`TCAT || 0x01`** (mutable NFT, `commitment = H_1`, locked to `R_tx2`) at `OUT 1`. Runs `TREE-0 + CHK_IC + RV32_EVAL + INPUB + P3_PREP + PRE_EQ8/W/SP + ROM0 + P2a`.
- **`TX 2` (`~81 KB`, `~58M` ops, `~88%`):** Spends `TCAT || 0x01` (`R_tx2`, reads `H_1`) → downgrades to **`TCAT`** (exact 32 B immutable NFT, `commitment = H_2`, locked to `R_tx3`) at `OUT 0`. Runs `TREE-1 + ROM1 + INIT + P3_1..P3_6`.
- **`TX 3` (`~77 KB`, `~51M` ops, `~83%`, `~23 KB` FREE for Stage 4 Vault!):** Spends immutable 32 B `TCAT` (`R_tx3`, reads `H_2`) → **burns `TCAT`** (zero `TCAT` outputs!), checks `H_2`, combines `partialAir_TX1 + partialAir_TX2 + partialAir_TX3 == airV`, finishes WHIR (`HEAD + CODE_CORE + TREE-2 + P0 + P1 + P3_7..8`), and settles `CTX` atomically in the **same single block** on unmodified BCHN `v29.1.0`.
- **Capability Progression Security (`0x02 -> 0x01 -> immutable -> burn`):** Makes skipping `TX 2`, forging `H_1`/`H_2`, or looping back mathematically impossible under CashTokens consensus, with zero hash cycles (`R_tx3 -> R_tx2 -> R_tx1`), zero dummy padding (`0 B`), zero malleability, and zero Vault contention during `TX 1` & `TX 2`.
- **Updated 2028 BCH Upgrade Implication:** Under today's `800 × bytes` linear op-cost model, collapsing the entire `~162M`-op universal RISC-V recursive STARK + vault into 1 single transaction requires a **non-consensus relay bump to `256 KB`** (or `TXv5` global function tables + `200–256 KB` standard tx size), still well inside BCH's existing `1 MB` consensus tx limit and verifying in `~40–50 ms` single-threaded!
