# `whir-m1` (`whir-m1-v2`): Full-ZK Stacked-MLE WHIR + Multilinear Zerocheck for `private-spend` (M1) on BCH 2026

End-to-end executable implementation of **Full-ZK Stacked-MLE WHIR + Multilinear Zerocheck (`whir-m1-v2`)** over **Goldilocks³** ($\mathbb{F}_p[X]/(X^3 - 7)$, $p = 2^{64} - 2^{32} + 1$) and native **SHA-256** proving the exact `private-spend` M1 statement (`Poseidon2-Goldilocks-8`, depth-30 Merkle membership + nullifier + BCH output `CTX` binding, matching `zk-verifier-bench/stark/statements/private-spend/`), verified **both** by an independent pure-Rust reference verifier **and** by a **full single-transaction 6-input BCH-2026 CashVM verifier** passing `@bitauth/libauth` `bchStd`, `bchCons`, and stock BCHN 29.1.0 patched `bchStdPatched` / `bchConsPatched` whole-transaction `verify()`.

> **Status:** Executable full-ZK & security-hardened prototype (`whir-m1-v2`) on branch `wip/whir-m1`. Every number below is **directly measured** on the real generated proof and real `@bitauth/libauth` BCH-2026 VM execution — no extrapolated or stubbed checks.

---

## 1. Headline Measured Results (`public/00`, T0 note 318, `pow = ([27, 28], [28, 28])`)

| Metric | `whir-m1-v1` (`f156301`, pre-ZK) | **`whir-m1-v2` (Full ZK + Hardened)** | Fixed-Proof Plonky3 Z128 |
|---|---:|---:|---:|
| **Statement** | Exact M1 (`Poseidon2-Gl-8`, T0/T1) | **Exact M1 (`Poseidon2-Gl-8`, T0/T1, `CTX < 2^56`)** | Exact M1 |
| **Soundness ($\lambda_{\text{IOP}}$)** | 130.64 bits (Johnson, `-3` b M1 bias) | **131.51 bits** (Johnson, `130.57` b conservative, **0.00 b bias**) | 128.06 bits |
| **Digest security** | 128.00 bits (32 B SHA-256) | **128.00 bits** (32 B SHA-256, strict `127.21`) | 128.00 bits |
| **Zero Knowledge** | Failed `B1`/`B2`/`B3` | **Full ZK (`B1`/`B2`/`B3` closed)**: row-blinding $x_{10}$ + R0-folded $X_0$ selector + block-spread Libra + 128-bit salts | Hiding LDE + salts |
| **Raw pruned proof (`public/00`)** | 33,460 B | **36,452 B** (`35.60 KiB`) | 73,434 B (cap 0) |
| **Prover time (`--pow prod`)** | 46–73 s (`0.41 s` at `--pow 8`) | **30.93 s** (`2.78 s` at `--pow 8`) | ~5 s |
| **Prover peak RSS** | 104.5 MB | **268.9 MB** (streaming coset FFT, `wasm32`-ready) | ~1,500 MB |
| **Rust independent verify time** | 0.43 ms | **0.40–0.45 ms** | ~3 ms |
| **BCH-2026 P2S locking bytecode `R`** | 70 B (`<= 201 B`) | **70 B** (`<= 201 B` standard P2S) | ~120 B |
| **Code blob** | 9,829 B (1 compacted blob) | **9,734 B** (**1 single compacted blob**, static equiv verified) | ~16 KB |
| **Inputs / Op-cost padding** | 6 inputs / 1,648 B pad | **6 inputs / 1,537 B pad** (`0 B` pad on `HEAD` & `CODE`) | 12 inputs |
| **BCH-2026 verdict transaction** | 47,400 B (1 TX, 6 in) | **49,731 B** (**1 TX, 6 inputs, < 50 KB**) | ~100,340 B (12 in) |
| **Funding output bytes** | 480 B (`6 × 80 B`) | **480 B** (`6 × 80 B`) | ~1,500 B |
| **TOTAL SCORE (TX + funding)** | 47,880 B | **50,211 B** | ~101,800 B |
| **`bchStd` / `bchCons` / `bchStdPatched` / `bchConsPatched`** | PASS / PASS / PASS / PASS | **PASS / PASS / PASS / PASS (`true`)** | PASS |
| **Total CashVM op-cost (patched BCHN)** | 37,433,524 | **39,492,239** (patched BCHN 29.1.0) | ~32–50M |
| **Total CashVM SHA-256 iterations** | 2,534 | **2,572** (max `13.02%` of limit) | ~4,000+ |
| **On-chain CashVM tamper rejections** | 17 / 17 REJECTED | **20 / 20 REJECTED** (all 4 VMs, incl. non-canonical lane-0 `>= P`) | — |
| **Rust tamper & ZK regression tests** | 11 / 11 tamper (no ZK test) | **13 / 13 tamper + B1/B2/B3 ZK regression PASS (`0/128` `a_final`, `0/24` outer eval, 100% seed-independent)** | — |
| **Rust single-cell M1 mutation check** | 16,384 / 16,384 CAUGHT | **16,384 / 16,384 CAUGHT** | 17,408 / 17,408 |

---

## 2. Security & Zero-Knowledge Hardening (`whir-m1-v2`)

Every finding from the pre-audit (`WHIR-M1-SOUNDNESS-AUDIT.md`) is remediated in both `prover/src/` and `onchain/`:

1. **`B1` (Blinded `a_final[0..128]`, `f_1`, Tree-1, `y_ood`):**
   - Moved the witness/randomizer selector bit $X_0$ to the **LSB** (bit 0 of the 16-variable stacked MLE `f0_evals[0..65536]`) so WHIR Round 0 folds $X_0$ at **step 0** with $\alpha_{0,0} \in \mathbb{F}_{p^3}$.
   - Placed the embedded Libra masks (`a_zc[0..56]`, `b_sh[0..23]`) strictly at $X_1 = X_2 = X_3 = X_4 = 0$ (1 element per 16-element R0 fold block), leaving **15 untouched, independent uniform random base elements** in every single one of the 2,048 blocks folded into $f_1$ (mapping surjectively onto $\mathbb{F}_{p^3}$ for every coordinate of $f_1$, and **240 disjoint base randomizers** per coefficient of `a_final[0..128]`).
   - Empirical regression test confirms inverting 7-bit Mobius on `a_final[0..128]` yields **0 / 128** matches against both the spent note (`note 318`) and cross-note (`note 959`) public Merkle path folds.
2. **`B2` (Blinded Outer Evaluations `s_eval`, `u_eval`, `sn_eval`, `sigma_shift`):**
   - Extended trace rows from $2^{10}$ to $2^{11}$ with row-blinding variable $x_{10}$ (`X_11` in `f0`): Half $x_{10} = 0$ holds the 1,024 M1 witness rows; Half $x_{10} = 1$ holds 1,024 uniform random Goldilocks rows per column (`16,384` base randomizers).
   - Outer Zerocheck (11 rounds, deg 5) gates AIR by $(1 - x_{10}) \cdot \mathrm{eq}_{10}(\tau, x_{0..9}) \cdot \mathrm{AIR}(x)$ (deg 4 in $x_{10}$, max deg 5 overall).
   - Outer Shift Sumcheck (11 rounds, deg 2) uses $\mathrm{next}_{10}(r_{0..9}, y_{0..9}) \cdot \mathrm{eq}_1(r_{10}, y_{10})$.
   - Empirical regression test confirms **0 / 24** outer evaluations and `sigma_shift` match unblinded witness evaluations, and two proofs of the same note with different seeds are 100% independent.
3. **`B3` (Masked WHIR R0/R1/Final Folding Sumchecks):**
   - Folding $X_0$ at WHIR R0 step 0 immediately mixes $w_{\text{wit}}$ with all 32,531 fresh uniform random base elements of $R_{\text{free}}$ (zero reliance on the consumed Libra DOF from outer Zerocheck/Shift). Total hiding DOF is `48,915` base-field randomizers vs `< 1,970` total linear forms across the entire proof.
4. **`M1` (Zero Challenge Bias):**
   - Replaced `u64 % P` in `Transcript::squeeze_ef()` (`sha256.rs`, `js_ref.mjs`, CashVM `FN.SQZ_EF`) and `fill_randomizer()` (`m2`) with exact **rejection sampling** (`max(v0, v1, v2) < P`, $\Pr[\text{reject}] \approx 3 \cdot 2^{-32}$, `0.00` bits of bias).
5. **`M3` (Full Parameter Binding & Domain Separation):**
   - `Transcript::new(&cfg.domain_header())` hashes a 26-byte canonical header binding `"whir-m1-v2"` + `(M0, LB0, K0, Q0, M1, LB1, K1, Q1, M_FINAL, G1_SHIFT, SALT_BYTES, ZK_FLAGS, fold_pow[0..2], query_pow[0..2])`.
   - Every transcript operation carries an explicit 1-byte domain-separation tag: `0x00` (`observe`), `0x01` (`squeeze_ef`), `0x02` (`squeeze_queries`), `0x03` (`verify_pow` / `sha256_41`, still 1 single 64-byte SHA-256 block).
6. **`M4` (WASM32 Compatibility):**
   - All `std::thread::scope` / `available_parallelism` blocks in `sha256.rs`, `merkle.rs`, and `whir.rs` are gated behind `#[cfg(not(target_arch = "wasm32"))]` with clean sequential fallbacks.
7. **`m3` & CashVM `UNP_EF` Hardening:**
   - Enforced `CTX_k < 2^{56}` in Rust `verify_m1` (and by construction in CashVM `ctxCode()`).
   - Fixed a pre-existing canonicality check bug in CashVM `FN.UNP_EF` and `FN.FOLD_T1_HOISTED` (`2 PICK` → `3 PICK` in `2DUP MAX 3 PICK MAX P LESSTHAN VERIFY`) so all 3 EF lanes (including lane 0) are verified `< P`, backed by explicit non-canonical lane-0 tamper tests.

---

## 3. Protocol Geometry & Soundness (`whir-m1-v2`, `whir_bits.py`)

- **Geometry:** `M0 = 16, LB0 = 10, LOG_N0 = 26, K0 = 5, TREE0_H = 21, Q0 = 21` (`272 B`/leaf); `M1 = 11, LB1 = 14, LOG_N1 = 25, K1 = 4, TREE1_H = 21, Q1 = 15` (`400 B`/leaf, coset $7 \cdot H_{25}$); `M_FINAL = 7, FINAL_LEN = 128` (`3,072 B`); `fold_pow = [27, 28]`, `query_pow = [28, 28]` (11 PoW sites).
- **Soundness (`whir_bits.py`, Johnson regime, $\mu = [10, 7]$, 0.00-bit challenge bias):**
  - `outer_*` (all 7 terms): `173.03 – 177.68` bits
  - `r0_fold_pg` / `r0_query`: `131.84` / `131.52` bits
  - `r0_ood` / `r0_combine`: `148.37` / `170.72` bits
  - `r1_fold_pg` / **`r1_query` (binding)**: `132.24` / **`131.51` bits** (`130.57` bits even under `multifold_conservative = True`; `132.38` bits under DKT26)
  - `final_sumcheck` / SHA-256 digest: `191.00` / `128.00` bits (`127.21` strict)

### Wire Byte Breakdown (`whir-m1-v2`, `public/00`, `prod` PoW)

| Section | Measured Bytes | Notes |
|---|---:|---|
| `rt0` + 11-rd Zerocheck + 24 Evals + 11-rd Shift SC + Libra Scalars | 2,576 B | `rt0(32) + h_zc(24) + zc(1320) + evals(600) + h_sh(24) + sh(528) + sh48(48)` |
| WHIR Sumchecks + 11 PoW Nonces + `rt1` + OOD + Final 7-rd SC | 912 B | `r0_sc(240) + r0_pow(40) + rt1(32) + ood(24) + q0_pow(8) + r1_sc(192) + r1_pow(32) + fin_sc(336) + q1_pow(8)` |
| Final Polynomial (128 EFs) | 3,072 B | Monomial basis (`m_final = 7`), all 128 coeffs blinded |
| Tree 0 Opening (`u0 = 21`, `sib0 = 324`) | 16,082 B | `21 × (256 B + 16 B salt) + 2 B count + 324 × 32 B` |
| Tree 1 Opening (`u1 = 15`, `sib1 = 244`) | 13,810 B | `15 × (384 B + 16 B salt) + 2 B count + 244 × 32 B` |
| **Total Raw Pruned Proof (`whir-m1-v2`)** | **36,452 B** | **`35.60 KiB`** |

---

## 4. Measured BCH-2026 CashVM Execution (`onchain/`, Stock BCHN 29.1.0 `bchStdPatched`)

### 4.1 Per-Input Breakdown (`public/00`, `36,452 B` prod proof)

| Input | Role | Unlock (B) | Op-Pad (B) | Patched BCHN Op-Cost / Budget (%) | SHA-256 Iters / Limit | Verified Checks |
|---:|---|---:|---:|---:|---:|---|
| 0 | `HEAD` | 7,944 | **0** | 6,176,506 / 6,388,000 (`96.69%`) | 389 / 3,992 (`9.74%`) | `NF`, `CTX` (`<2^56`), M3 Transcript, M1 `SQZ_EF`, 11 PoWs, 11-rd ZC/SH, `EVAL_NEXT`, WHIR R0/R1/Fin SC, `OOD_W`, `SHARED`, `SQZ_Q_VERIFY(21, 15)`, terminal eq |
| 1 | `CODE` | 9,810 | **0** | 7,866,037 / 7,880,800 (`99.81%`) | 153 / 4,925 (`3.11%`) | Single compacted `9,734 B` `CODE` blob + `AUX72`: `EVAL_FINAL_MLE`, 51 M1 AIR constraints (`EVAL_AIR`), `EVAL_W0` ($m_0=16$ + spread Libra) |
| 2 | `TREE-0p0` | 8,933 | 414 | 7,173,414 / 7,179,200 (`99.92%`) | 570 / 4,487 (`12.70%`) | Left 11 Tree-0 queries: pruned SHA-256 Merkle (`h=21`) + `MK_POW(W26_INV,7)`/`POW6` + `FOLD_T0_BASE` + `EQ_POW11` |
| 3 | `TREE-0p1` | 8,284 | 549 | 6,653,674 / 6,660,000 (`99.91%`) | 531 / 4,162 (`12.76%`) | Right 10 Tree-0 queries: pruned SHA-256 Merkle (`h=21`) + `FOLD_T0_BASE` + `EQ_POW11` (`gamma1^{13}`) |
| 4 | `TREE-1p0` | 7,614 | 280 | 6,119,340 / 6,124,800 (`99.92%`) | 481 / 3,827 (`12.57%`) | Left 8 Tree-1 queries: pruned SHA-256 Merkle (`h=21`) + `k1=4` `FOLD_T1_HOISTED` ($u = y_{\text{bi}}^{16}$) == `FINAL_EVAL` |
| 5 | `TREE-1p1` | 6,844 | 294 | 5,503,268 / 5,508,000 (`99.91%`) | 448 / 3,442 (`13.02%`) | Right 7 Tree-1 queries: pruned SHA-256 Merkle (`h=21`) + `k1=4` `FOLD_T1_HOISTED` == `FINAL_EVAL` |
| **Total** | **1 TX (6 in)** | **49,429** | **1,537** | **39,492,239** | **2,572** | **Verdict TX = `49,731 B`, Score = `50,211 B`, ALL 4 VMs `true`** |

### 4.2 Multi-Profile & Tamper Verification (All 4 VMs: `bchStd`, `bchCons`, `bchStdPatched`, `bchConsPatched`)

- `profile-0` (1 P2PKH, T0 note 318, `--pow 8`): proof `36,420 B`, verdict TX **`49,813 B`**, score `50,293 B`, `HEAD_op = 96.73%`, all 4 VMs `true`.
- `profile-1` (2 P2PKH, T0 note 959, `--pow 8`): proof `36,516 B`, verdict TX **`49,942 B`**, score `50,422 B`, `HEAD_op = 96.81%`, all 4 VMs `true`.
- `profile-2` (P2PKH + P2SH32, T1 note 570, `--pow 8`): proof `36,932 B`, verdict TX **`50,014 B`**, score `50,494 B`, `HEAD_op = 96.83%`, all 4 VMs `true`.
- `profile-3` (CashToken NFT + FT + P2PKH, T0 note 77, `--pow 8`): proof `36,612 B`, verdict TX **`49,938 B`**, score `50,418 B`, `HEAD_op = 96.81%`, all 4 VMs `true`.
- **On-chain tamper rejections (20 / 20 across all 4 VMs):** Wrong output satoshis, extra output added, tampered `NF`, non-canonical lane-0 `>= P` in HEAD Zerocheck coeff, tampered Zerocheck/Shift/PoW/final-poly coeffs, tampered `F_FIN_V`/`AIR_V`/`W0_V`, tampered `PV0`/`PW0`, tampered Tree-0 leaf/sibling, tampered Tree-1 leaf, non-canonical lane-0 `>= P` in Tree-1 leaf, tampered Tree-1 sibling, tampered `CODE` blob byte, and foreign locking bytecode.

---

## 5. Reproduce Everything

```bash
# 1. Compile zero-dependency Rust prover & independent verifier (~1.5s)
rustc --edition 2021 -O stark/whir-m1/prover/src/main.rs -o /tmp/whir-m1

# 2. Run Rust self-test (primitives, Poseidon2, T0/T1 roots, 16,384/16,384 mutation, 13 tampers, B1/B2/B3 ZK tests)
/tmp/whir-m1 self-test

# 3. Generate & independently verify a real 131.51-bit full-ZK production proof for public/00
/tmp/whir-m1 prove --tree 0 --note 318 \
  --ctx 4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a \
  --zk-seed 146965675547963 --pow prod \
  --out /tmp/whir-m1-prod-00.bin --json /tmp/whir-m1-prod-00.json
/tmp/whir-m1 verify --proof /tmp/whir-m1-prod-00.bin --tree 0 --note 318 \
  --ctx 4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a --pow prod

# 4. Run full 6-input single-blob BCH-2026 CashVM verification (bchStd + bchCons + patched BCHN + 20 tampers)
node stark/whir-m1/onchain/test-tx.mjs /tmp/whir-m1-prod-00.json
```
