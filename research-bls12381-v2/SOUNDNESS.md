# Soundness Argument — BLS12-381 Groth16 BCH-Native v2 (`research-bls12381-v2`)

This document specifies the complete soundness argument and value-ownership table for the 4-input Bare-P2S BLS12-381 Groth16 BCH-native v2 verifier (`32,967 B` benchmark score, `0 B` zero-padding, `68 B` Bare-P2S locking script, `5,817 B` shared CashVM program).

Every single design decision adheres strictly to the post-October 2026 Groth16 calibration rules: **zero unpinned witnesses**, **zero unverified hints**, **canonical range checks (`< p`, `< r`) with `-0` rejection on every decoded word**, **exact on-chain verification of the full Groth16 pairing equation**, and **`0 B` layout malleability**.

---

## 1. Relation Verified

Given a fixed Groth16 verifying key $\text{VK} = (\alpha, \beta, \gamma, \delta, \text{IC}_0, \text{IC}_1, \text{IC}_2)$ baked into the hash-pinned program (`program.hex`, SHA-256 `57ef7701838ccaaaa1466a7be0ba63ad6765a26f8a0207c70322bfd344428598`) and public inputs $(n_0, n_1) \in [0, r)^2$ plus proof points $(A, B, C) \in G_1 \times G_2 \times G_1$, the 4-input transaction accepts if and only if:

$$e(A, B) = e(\alpha, \beta) \cdot e(\text{IC}_0 + n_0 \cdot \text{IC}_1 + n_1 \cdot \text{IC}_2, \gamma) \cdot e(C, \delta).$$

Via the Schwartz–Zippel SI-GLS reduction over $\mathbb{F}_{p^{12}} \cong \mathbb{F}_p[z]/(M(z))$ where $M(z) = z^{12} - 2z^6 + 2$ is irreducible over $\mathbb{F}_p$:

1. **Multi-pairing product:** The verifier chains two Miller loops — the runtime affine $B$-walk ($e(A, B)$) and the fixed $\delta$-walk ($e(C, \delta)^{-1}$ via $\text{VK}$-baked slopes in $K_0..K_3$) — together with the fixed precomputed residue $R_{\text{const}}'$ (combining $e(\alpha, \beta)^{-1} \cdot e(\text{IC}_0, \gamma)^{-1}$) and the base-$|x|$ GT-GLS factors selected by the canonical 4-bit nibbles of $(n_0, n_1)$ (encoding $e(n_0 \text{IC}_1 + n_1 \text{IC}_2, \gamma)^{-1}$).
2. **Exact relation check (`test-protocol.mjs`):** For arbitrary non-valid tuples $(A, B, C, n_0, n_1)$, the chained polynomial product $f'$ satisfies $\text{FE}(f') = e(A, B) / \big(e(\alpha, \beta) \cdot e(\text{vk}_x, \gamma) \cdot e(C, \delta)\big)$, where $\text{FE}(f') = 1 \iff f' = c^{p - |x|} = c^{h_1 r}$ for a Frobenius-quotient residue witness $s^c \in \mathbb{F}_{p^{12}}^\times$ checked across all $K_{\text{IDS}} = 33$ chunk identities.
3. **Final identity:** All 33 chunk polynomial identities $D_k(z) \equiv 0 \pmod{M(z)}$ are batched into a single polynomial $D(z) = \sum_{k=0}^{32} \rho^{32 - k} D_k(z)$ with $\deg(D) \le 243$, proved divisible by $M(z)$ via the quotient witness $W_Q(z)$ ($\deg(Q) \le 231$, $n_q \in [44, 116]$ odd-degree coefficients):
   $$R_3 \equiv z \cdot Q(z^2) \cdot M(z) \pmod{p}.$$
   With $\deg(D) \le 243$, batch degree $32$ in $\rho$, and 256-bit Fiat–Shamir challenges $(z, \rho)$, the Schwartz–Zippel soundness error is bounded by:
   $$\varepsilon \le \frac{243 + 32}{2^{256}} < 2^{-247.9}.$$

---

## 2. Complete Value-Ownership Table

Every single byte in the 4-input transaction (`locking` + every push in `unlocking[0..3]`) has an explicit on-chain verifier owner.

| Value / Push | Location | Size (B) | Exact On-Chain Owner & Verification Rule |
|---|---|---|---|
| **Transaction shape** (`TXINPUTCOUNT = 4`) | `R` (all 4 inputs) | — | `TXINPUTCOUNT DUP 4 NUMEQUALVERIFY` on every input. Rejects any 5th input or fewer inputs. |
| **Uniform Bare-P2S locking** (`R`) | `UTXOBYTECODE[0..3]` | `68 B × 4` | Countdown loop `3, 2, 1, 0`: `UTXOBYTECODE(i) == UTXOBYTECODE(self)` on every input. Proved in Lean 4 (`four_input_uniform_pinning`). |
| **Shared program** `BLOB` (`part 0` on IN 3, `part 1` on IN 1) | Last push of IN 3 (`3,982 B`) & IN 1 (`1,835 B`) | `5,817 B` | Loaded in `R` via tail-slice (`carrier INPUTBYTECODE off SPLIT NIP`, no trailing bytes possible) and verified against 32-byte `SHA256(part0 \|\| part1) == 57ef7701...` before `OVER DEFINE INVOKE`. Push count (`DEPTH == ps.length`) and exact push `SIZE` also checked by carriers IN 3 & IN 1. |
| **Role push count & sizes** | Every input `h ∈ {0,1,2,3}` | — | `DEPTH == ps.length` and exact `SIZE` check on every fixed push (`ZR`, `G`, `CL`, `K*`, `BLOB`). Variable `WQ` length checked to be `≡ 0 (mod 48)` and in `[48·44, 48·116]`. |
| **Fiat–Shamir challenges** `ZR` (`z \|\| rho`) | IN 0 push 0 | `64 B` | **Owner: IN 0 (`head`).** Recomputes `h0 = SHA256(TAG \|\| H0 \|\| H1 \|\| H2 \|\| H3)` where `TAG = SHA256("SIGLS-BLS-V2/1" \|\| VK_ENCODING)` (32 B) and `H_h = SHA256(G_h)`, then `rhoRaw = SHA256(h0 \|\| "rho")`, `zRaw = SHA256(h0 \|\| rhoRaw \|\| WQ)`, and checks `zRaw \|\| rhoRaw == ZR` (byte-exact) and `z != 0`. Workers IN 1–3 slice `ZR` from `INPUTBYTECODE(0)`. |
| **Proof points** `xA, yA, xB0, xB1, yB0, yB1, xC, yC` | IN 0 `G[0..383]` | `384 B` | **Owner: IN 0 (`head`) + IN 3 (`terminal`).** Decoded via `RD6`/`RD2` (`0x00 CAT BIN2NUM` + `< p`). Curve checks: `G1C(xA, yA)` (`yA² ≡ xA³ + 4`), `G1C(xC, yC)` (`yC² ≡ xC³ + 4`), and G2 sextic twist check `yB² ≡ xB³ + 4(1+u) (mod p)`. Point-at-infinity `(0, 0)` is rejected by all three (`-4 ≢ 0 mod p`, proved in Lean 4). G2 subgroup membership (`[|x|]B = ψ(B)`) is proved by the exact affine $B$-walk endpoint check in IN 3 (`X_end · γ_2 = conj(x_B)`, `Y_end · γ_3 = -conj(y_B)`). |
| **Public inputs** `n0, n1` | IN 0 `G[384..447]` | `64 B` | **Owner: IN 0 (`head`).** Unsigned-decoded (`0x00 CAT BIN2NUM`) and range-checked `< r` (`r_BLS12`). Bound to packed GLS nibbles `NB` via exact base-$|x|$ reconstruction loop (`acc0 == n0`, `acc1 == n1`). |
| **Packed GLS nibbles** `NB` | IN 0 `G[448..511]` | `64 B` | **Owner: IN 0 (`head`) + all 4 inputs (`LOOP`).** Each byte `b = NB[j]` is unsigned-decoded (`0x00 CAT BIN2NUM`, handling `0x80..0xff` cleanly as `128..255`) into `n0_j = b % 16 ∈ [0,15]` and `n1_j = b >> 4 ∈ [0,15]`. Bound to `n0, n1` in IN 0 (`acc = 2*acc + TB[n_j]` across all 64 bytes; proved injective & canonical in Lean 4 `packed_nibble_sound`). Every worker reads its exact slice from `INPUTBYTECODE(0)`. |
| **Residue witness** `s^c` (`sc0..sc5`) | IN 0 `G[512..799]` | `288 B` | **Owner: IN 0 (`head`) + IN 1–3 (`READ0`).** Committed in `H0`, decoded via `RD6` (`< p`, rejects `-0` and `+p`). Evaluated at `±z` in `SETUP` and folded into every `AFFADD_L` and terminal Frobenius check `W_p, W_m` in IN 3. |
| **Chunk boundary states** `ST_h` (32 × 288 B) | `G_h` on IN 0..3 | `9,216 B` | **Owner: Producer IN `h` & Consumer IN `h+1`.** Committed in `H_h`. Every word decoded via `RD6` (`0x00 CAT BIN2NUM < p`). Each boundary state `S_k` is checked in `BND` against accumulated `Fp, Fm` and handed off across input seams (`WORK` reads the last 288 B state of `G_{h-1}` directly from `INPUTBYTECODE(h-1)`). |
| **B-walk slopes** `SL_h` (68 × 96 B) | `G_h` on IN 0..3 | `6,528 B` | **Owner: IN `h` (`AFFDBL_L` / `AFFADD_L`).** Committed in `H_h`. Every slope `(l0, l1)` is decoded via `RD2` (`< p`) and checked against exact algebraic tangent (`(2·nx + x)·x - 2·l·c ≡ 0 mod p` in both `c0, c1`) or chord (`xB - x ≠ 0` and `l·xB - yB - c ≡ 0 mod p` in both `c0, c1`) equations. Proved algebraically equivalent to `2ly = 3x²` and `l(xB-x) = yB-y` in Lean 4 (`crec_dbl_tangent_exact`, `crec_add_chord_exact`). |
| **Fixed δ-walk constants** `K_0..K_3` | Split across IN 0..3 (hash-pinned) | `7,104 B` | **Owner: Role `i` (`RD4K` / `pin+K`).** Reassembled from deterministic offsets (`RSLICE`) and verified byte-for-byte against 32-byte `SHA256(K_i) == K_HASH[i]` baked into `ROLE_i`. |
| **Inter-input handoff claims** `CL_0..CL_2` (`R~_h \|\| X0 \|\| X1 \|\| Y0 \|\| Y1`), `CL_3` (`R~_3`) | Push `CL` on IN 0..3 | `768 B` | **Owner: Producer IN `h` (`FINW` / `terminal`) & Consumer IN `h+1` (`WORK`) / IN 0 (`head`).** Producer recovers exact `Y = C - L·X` (`kRecoverY`, proved in Lean 4 `crec_recover_y`), canonicalizes every word via `C48` (`mod p`, normalized to `[0, p)` as 48-byte LE), and asserts byte-exact `EQUALVERIFY` against `CL_h`. Consumer reads `CL_{h-1}` via `INPUTBYTECODE(h-1)` and decodes with `RD2`/`RD6` (`< p`). IN 0 reads `CL_3` (`R~_3`) from `INPUTBYTECODE(3)` and checks `R_3 ≡ z · Q(z²) · M(z) (mod p)`. |
| **Quotient witness** `WQ` | Last push of IN 0 | `2,160 B` (`committed`) .. `5,568 B` (`ALL15`) | **Owner: IN 0 (`head`).** Length checked `≡ 0 (mod 48)` and in `[48·44, 48·116]`. Canonical form enforced: if `len > 48·44`, leading word `q0` MUST be nonzero (`qfloor \|\| (q0 != 0)`), preventing zero-padding malleability! Every 48-byte word decoded via `RD2`/`RD6` (`< p`). Evaluated via 4-word Horner loop at `z²` and verified against `R_3 = CL_3`. |
| **Zero-padding** `PAD` | **NONE** (`fill = [0, 0, 0, 0]`) | **`0 B`** | Not present (`0 B` filler). |

---

## 3. Exact Soundness Proof of `c`-Recursion Affine Miller Loop

Our headline algorithmic improvement in v2 replaces direct `(X, Y)` tracking in the $B$-walk with `(X, C, L)` tracking (**`c`-recursion**), eliminating the `Y_new = C - L·X_new` recomputation (`3 MUL + 2 MOD`) at every one of the 63 doublings and 5 additions (`~-790k op` total), while preserving **100% identical algebraic soundness**.

**Loop Invariant:** At the start of every step $j$, the stack holds $(X_j, C_j, L_j) \in \mathbb{F}_{p^2}^3$ satisfying:
$$Y_j = C_j - L_j \cdot X_j \pmod{p}.$$

1. **Base case (`crec_base`):** At the start of Input 0 and at every worker handoff (`WORK`), $L = 0$ and $C = Y$, so $C - 0 \cdot X = Y$.
2. **Line intercept (`crec_c_new`):** Given witness slope $\ell \in \mathbb{F}_{p^2}$, compute:
   $$c_{\text{new}} = (L + \ell) \cdot X - C = (L \cdot X - C) + \ell \cdot X = \ell \cdot X - Y.$$
3. **Doubling check (`crec_dbl_tangent_exact`):** Compute $X_{\text{new}} = \ell^2 - 2X$, $b = 2 X_{\text{new}} + X = 2\ell^2 - 3X$, and check:
   $$d = b \cdot X - 2 \ell \cdot c_{\text{new}} = (2\ell^2 - 3X)X - 2\ell(\ell X - Y) = 2\ell Y - 3X^2 \equiv 0 \pmod{p}$$
   in **both** $\mathbb{F}_{p^2}$ coordinates (`c0` and `c1` checked independently — never linearly combined with a pre-witness challenge!). Note that $Y_j \neq 0$ for every point on $E'(\mathbb{F}_{p^2})$ in the $B$-walk because $Y^2 = X^3 + 4(1+u)$ has no $\mathbb{F}_{p^2}$-roots for $X^3 = -4(1+u)$ of order $2$ in the prime-order subgroup $G_2$ (and `zero_not_on_G2Twist` proves $(0,0) \notin E'$), so $2\ell Y = 3X^2$ uniquely fixes the exact tangent slope $\ell = 3X^2 / (2Y)$.
4. **Addition check (`crec_add_chord_exact`):** Check $x_B - X \neq 0$ (`BOOLOR VERIFY` on both coordinates) and check:
   $$d = \ell \cdot x_B - y_B - c_{\text{new}} = \ell \cdot x_B - y_B - (\ell X - Y) = \ell(x_B - X) - (y_B - Y) \equiv 0 \pmod{p}$$
   in **both** coordinates. Together with $x_B - X \neq 0$, this uniquely fixes the exact chord slope $\ell = (y_B - Y)/(x_B - X)$.
5. **Inductive step (`crec_step_invariant`):** The elliptic curve group law gives $Y_{\text{new}} = \ell(X - X_{\text{new}}) - Y = (\ell X - Y) - \ell X_{\text{new}} = c_{\text{new}} - \ell X_{\text{new}}$, preserving the invariant for $(X_{\text{new}}, c_{\text{new}}, \ell)$.
6. **Exit recovery (`crec_recover_y`):** At the end of `LOOP`, `kRecoverY` computes $Y = C - L \cdot X \pmod{p}$, recovering the exact affine $Y$-coordinate for `CL` handoff (IN 0–2) and for the $\psi(B)$ G2 endpoint check (IN 3).

All six theorems (`crec_base`, `crec_c_new`, `crec_dbl_tangent_exact`, `crec_add_chord_exact`, `crec_step_invariant`, `crec_recover_y`) are machine-checked in Lean 4.20.0 in [Bls12381Foundation.lean](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/research-bls12381-v2/lean/Bls12381Foundation.lean) with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

---

## 4. CashVM Subtlety: Unsigned Decoding & `-0` Malleability Prevention

Because `p_BLS12 < 2^381 < 2^383`, a naive optimization might drop `0x00 CAT` before `BIN2NUM` on 48-byte field words. **We explicitly DO NOT drop `0x00 CAT`:** under bare `OP_BIN2NUM`, the 48-byte sequence `00..00 80` decodes to signed `-0 = 0`, which passes `0 < p` and would create a distinct byte encoding of zero (breaking canonicality and `0 B` malleability). With `0x00 CAT BIN2NUM`:

- `00..00 80` becomes 49-byte `00..00 80 00`, which decodes to $+2^{383} > 2^{381} > p_{\text{BLS12}}$ and is immediately rejected by `< p` (proved in Lean 4: `negZero48_rejected`, and empirically verified by `redteam.mjs` on both `xA` and state words with consistent re-derived transcripts).
- Similarly, packed nibble bytes `NB[j] ∈ 0x80..0xff` are decoded with `0x00 CAT BIN2NUM` to unsigned integers `128..255` so `0x80` decodes to `128` (`n0 = 0, n1 = 8`), never `-0`.

---

## 5. Verification Evidence Summary

- **Formal Lean 4.20.0 audit (`VerifyAxioms.lean`):** 22/22 theorems compiled cleanly; zero `sorry`, zero `native_decide`, zero custom axioms (axioms strictly $\subseteq \{\text{propext}, \text{Quot.sound}\}$).
- **Red-team suite (`redteam.mjs`):** `71 / 71` tests PASS (`69 / 69` adversarial cases rejected in BOTH `consensus` & `standard` modes; `53 / 53` explicit owner checks matched, `0` missed; `2 / 2` positive controls accepted).
- **Malleability gate:** `144 / 144` boundary/interior/append mutations across every push of all 4 inputs rejected (`0 B` malleability).
- **Liveness sweep (`sweep.mjs`):** `247 / 247` valid proofs PASS (`0` failed) in BOTH `consensus` & `standard`, including all 6 fixtures, forced floor `n_q = 44..64`, `forced44d3`, special scalars `(0,0)`, `(1,0)`, `(r-1,r-1)`, `20× ALL15`, `80× forced44`, and `100×` random proofs.
- **Unmodified BCHN v29.1.0 regtest (`node-smoke.mjs`):** `committed` and `ALL15` accepted by `-acceptnonstdtxn=0` mempool and mined; `6 / 6` tampered transactions rejected by BOTH mempool policy AND block-connect consensus (`blk-bad-inputs`).
