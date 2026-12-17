# BLS12-381 Groth16 BCH-Native v2 — Engineering & Benchmark Report

**Headline Result:** We designed, built, formally backed in Lean 4, and verified on unmodified BCHN v29.1.0 a **100% sound, sub-33 KB BLS12-381 BCH-native Groth16 verifier** (`research-bls12381-v2`) at **`32,967 B`** (`4` inputs, `1` standard transaction, **`0 B` zero-padding**, `68 B` Bare-P2S locking):

- **`-1,262 B` (`-3.69%`) smaller** than the current reviewed BCH-2026 record (`bch-groth16-bls12381-sound-native` at `34,229 B` in [results.json](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/results.json)).
- **`-16,433 B` (`-33.27%`) smaller** than the earlier `49,400 B` BCH-2026 BLS12-381 record.
- **`0 B` (`0.00%`) zero-padding** (eliminated all `317 B` of filler from the `34,229 B` record and `~19%` from `49,400 B`).
- **`-607k` to `-656k` lower op-cost** than `34,229 B`, running cleanly on **unmodified BCHN v29.1.0** in **`0.84 ms`** median block-template validation (`par=1`).

---

## 1. Side-by-Side Comparison vs. Baselines

| Metric | Earlier BLS12-381 Record | Current Reviewed Record (`bch-groth16-bls12381-sound-native`) | **BLS12-381 v2 (`research-bls12381-v2`)** | Delta vs. `34,229 B` |
|---|---:|---:|---:|---:|
| **Benchmark Score (`committed`)** | `49,400 B` | `34,229 B` | **`32,967 B`** | **`-1,262 B` (`-3.69%`)** |
| Script bytes (`locking + unlocking`) | — | `34,037 B` | **`32,775 B`** | `-1,262 B` |
| Tx overhead (`4 in, 1 out`) | — | `192 B` | **`192 B`** | `0 B` |
| Transactions / Inputs | — | `1 tx / 4 inputs` | **`1 tx / 4 inputs`** | Same (provable min) |
| Packaging / Locking script | P2SH32 | P2SH32 (`35 B` lock + `83 B` redeem) | **Bare P2S (`68 B` ≤ `201 B`)** | **`-196 B` total** |
| Shared program (`BLOB`) | — | `6,423 B` | **`5,817 B`** | **`-606 B` (`-9.43%`)** |
| Zero-padding (`PAD`) | `~19%` | `317 B` (`0.93%`) | **`0 B` (`0.00%`)** | **`-317 B` (100% eliminated)** |
| Max input unlocking (`committed` / `ALL15`) | `≤ 10,000 B` | `9,913 B / 9,913 B` | **`9,670 B / 9,670 B`** | `-243 B` |
| Consensus op-cost (`committed`) | — | `24,091,590` (`88.4%` of `27.25M`) | **`23,484,092`** (`89.86%` of `26.13M`) | **`-607,498 op`** |
| Standard op-cost (`committed`) | — | `24,203,600` | **`23,584,188`** (`90.24%` of `26.13M`) | **`-619,412 op`** |
| Consensus op-cost (`ALL15`, `n_q=116`) | — | `26,060,194` | **`25,404,303`** (`88.03%` of `28.86M`) | **`-655,891 op`** |
| Standard op-cost (`ALL15`, `n_q=116`) | — | `26,154,100` | **`25,511,311`** (`88.40%` of `28.86M`) | **`-642,789 op`** |
| Min margin across liveness sweep (std / cons) | — | `6.18%` std (667 proofs) | **`4.22%` std / `4.43%` cons** (`247/247` pass) | `> 216k–329k op` spare |
| Soundness error ($\varepsilon$) | — | `< 2^-247.9` | **`< 2^-247.9`** | Identical (~248-bit) |
| Layout malleability | — | `0 B` | **`0 B`** (`144/144` rejected) | Identical |
| Red-team suite | — | `57/57` rejected | **`71/71` PASS (`69/69` rejected)** | `+12` new checks (`-0`, `(0,0)`, etc.) |
| Live BCHN v29.1.0 regtest (`-acceptnonstdtxn=0`) | — | Compatible | **PASS (`0.84 ms` med, `6/6` tampers rejected)** | Verified live |
| Lean 4.20.0 Formal Foundation | — | None | **22/22 theorems, 0 `sorry`, 0 custom axioms** | New deliverable |

> **Baseline Note:** The prompt referenced the earlier `49,400 B` BLS12-381 record; our inspection of [results.json](file:///home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/results.json) revealed that `bch-groth16-bls12381-sound-native` had already improved the reviewed record to **`34,229 B`** (4 P2SH32 inputs, `317 B` zero-padding). We targeted and beat the true `34,229 B` record by **`-1,262 B`** (and beat `49,400 B` by **`-16,433 B`**).

---

## 2. Key Breakthroughs Driving the `-1,262 B` Reduction

1. **`c`-Recursion Affine $B$-Walk (`-790k op` across 63 doublings + 5 additions):**
   Replaced direct `(X, Y)` tracking in `AFFDBL_L` and `AFFADD_L` with `(X, C, L)` carrying invariant $Y \equiv C - L \cdot X \pmod{p}$, checking the exact tangent identity $(2 X_{\text{new}} + X)X - 2\ell c_{\text{new}} \equiv 2\ell Y - 3X^2 \equiv 0 \pmod{p}$ and chord identity $\ell x_B - y_B - c_{\text{new}} \equiv \ell(x_B - X) - (y_B - Y) \equiv 0 \pmod{p}$, and recovering $Y = C - L X$ once at loop exit (`kRecoverY`). Cuts `AFFDBL_L` by `-11.45k op/doubling` (`122.7k` vs `134.1k` kernel op) with zero soundness loss (formally proved in Lean 4).
2. **`OP_LSHIFTNUM` / `OP_RSHIFTNUM` CashVM Arithmetic:**
   Replaced `DUP ADD` doublings (`344 op` on 48B, `488 op` on 96B) with native BCH-2026 `OP_LSHIFTNUM` (`249 op` on 48B, `297 op` on 96B) inside `asm.mjs` (`k.small(x, 2)` and `k.small(x, 4)`), and used `OP_RSHIFTNUM` for bit/nibble extraction in `LOOP` and `ROLE0`.
3. **Zero-Padding Elimination + Bare-P2S Packaging (`-513 B` combined):**
   Cutting op-cost by `~650k op` pushed all 4 inputs below the op-budget wall (`0 B` zero-padding, saving `-317 B`). Once byte-bound rather than op-bound, switching from P2SH32 (`35 B` locking + `83 B` redeem push per input) to **Bare P2S** (`68 B` locking `≤ 201 B`, `0 B` redeem push) saves `-49 B/input = -196 B`. Our `68 B` locking script `R` further uses:
   - `TXINPUTCOUNT DUP 4 NUMEQUALVERIFY` + countdown loop `3..0` + `OVER DEFINE INVOKE` (`-8 B` total),
   - Tail-slicing `BLOB` (the last push of carriers IN 3 and IN 1) without `len SPLIT DROP` (`-40 B` total, while `SHA256` rejects any appended byte).
4. **Compact Wire Encoding (`-96 B` witness + `-14 B` tag):**
   - Packed 4-bit GLS nibbles `NB[j] = N0[j] | (N1[j] << 4)`: `128 B → 64 B` (`STMT_SIZE = 800 B`, `-64 B`).
   - Compact Fiat–Shamir challenges `ZR = zRaw(32 B) || rhoRaw(32 B)`: `96 B → 64 B` (`-32 B`).
   - 32-byte domain-separated VK tag `TAG = SHA256("SIGLS-BLS-V2/1" || VK_ENCODING)` (`46 B → 32 B`, `-14 B`).
5. **Aggressive Shared-Program Compaction (`6,423 B → 5,817 B`, `-606 B`):**
   - Moved `toLoop` and `ENDLOOP` (empty-buffer checks + `kRecoverY`) inside a single shared `LOOP`, aligned `FRAME` and `WSTART`/`ROLE0` stack orders (`ROLE0` dropped `-328 B`, `WORK` dropped `-228 B`, `FINW` dropped `-104 B`, `ROLE3` dropped `-100 B`).
   - Shared `RD4K` (K-block hash + 4-coord decode), `F2MUL` (shared across `AFFADD_L`, twist check, `GSTEP`, and `ROLE3` endpoint checks), `GSTEP`, `CVAL`, `ZMOD`, `RSLICE`, and looped `CLEAN`.

---

## 3. Provable Structural Lower Bounds on `bch-2026`

During design exploration we also proved why several tempting alternatives cannot beat `32,967 B` on `bch-2026`:

1. **3 inputs is infeasible on `bch-2026`:** Mandatory bytes at `ALL15` (`9,216 B` states + `6,912 B` $\delta$-slopes + `5,568 B` `WQ` + `5,817 B` `BLOB` + `3,264 B` min 48B $B$-witness + `~2,540 B` stmt/CL = `33,317 B > 30,000 B` max 3-input unlocking). Hence **4 inputs is the provable minimum**.
2. **Length-3 chunks are infeasible at `ALL15`:** Even one length-3 doubling chunk increases `NQ_MAX` from `116` (`5,568 B`) to `245` (`11,760 B`), pushing 4-input `ALL15` unlocking above `40,000 B`.
3. **48-byte inverse-norm $B$-witness (`t`-mode) loses to `c`-recursion (`l`-mode):** Measured `kADblNS` (`171.5k op` + `3.2k` decode) vs `kAffDblCRec` (`122.7k op` + `5.7k` decode) costs `+46.3k op` to save `48 B` (`965 op/B > 750–765 op/B` budget rate at `4.5–6.2%` margin), making `t`-mode net larger once op-budgeted.
4. **Kronecker packing for `Fp2` is slower:** CashVM `OP_MUL` is quadratic in byte length (`148 × 148 = 21,904 op >> 3 × 48 × 48 = 6,912 op`).

---

## 4. Verification & Reproducibility Matrix

All artifacts live cleanly inside [research-bls12381-v2/](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/research-bls12381-v2/):

| Check | Command | Result |
|---|---|---|
| Deterministic double-build | `node onchain/build.mjs` | **PASS** — `R = 68 B` (`sha256: 4343f96a...`), `program = 5,817 B` (`sha256: 57ef7701...`), `score = 32,967 B`, `0 B` pad |
| Protocol & Groth16 relation check | `node onchain/test-protocol.mjs` | **PASS** — 6/6 fixtures + `FE(f') = e(A,B)/(e(α,β)e(vk_x,γ)e(C,δ))` on 3 random non-valid `(A,B,C,n)` |
| Red-team adversarial suite | `node onchain/redteam.mjs onchain/redteam.json onchain/redteam-report.json` | **PASS** — **`71 / 71`** (`69/69` adversarial rejected in both `consensus` & `standard`, `53/53` owner checks matched, `2/2` controls accepted) |
| Bench vector export | `node onchain/export.mjs onchain/vectors.json` | **PASS** — `committed`, `6` extraValid, `worstCase` (`ALL15`), `37/37` invalid vectors verified |
| Layout malleability gate | All pushes across all 4 inputs (144 mutations) | **PASS** — **`0 B` malleability** (`144 / 144` rejected) |
| 247-proof liveness sweep | `SWEEP_N=100 SWEEP_W=20 node onchain/sweep.mjs onchain/sweep-v2.json` | **PASS** — **`247 / 247` accepted** (`0` failed); min std margins `4.65% / 4.22% / 4.42% / 4.41%` (`cons: 5.76% / 4.43% / 4.64% / 4.66%`) |
| Unmodified BCHN v29.1.0 regtest | `node onchain/node-smoke.mjs --reps 5` | **PASS** — Bare-P2S `201/202 B` probe OK; `committed` (`0.84 ms` med wall) & `ALL15` (`0.95 ms` wall) accepted by `-acceptnonstdtxn=0` mempool & mined; **`6 / 6` tampers rejected** by BOTH mempool AND block-connect (`blk-bad-inputs`) |
| Lean 4.20.0 formal foundation | `cd lean && PATH="/tmp/lean4/bin:$PATH" lake build && lake env lean VerifyAxioms.lean` | **PASS** — **`22 / 22` theorems**, **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms** |
