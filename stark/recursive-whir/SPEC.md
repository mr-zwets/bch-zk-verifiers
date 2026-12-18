# `recursive-whir` Gate 2a Specification (`REC1-G2A-v1`)

> **Goal:** First end-to-end **128-bit provable-Johnson, Full-ZK recursive STARK proof** verified natively in **1 standard Bitcoin Cash (BCH-2026) transaction** (`10` inputs, target `~77–83 KB <= 100 KB`, `0 B` malleability, `bchStdPatched` + unmodified BCHN `v29.1.0`).
>
> **Architecture (`Fix A` — Outer-Non-ZK Composition + `INNER_CHAL` ROM on `IN 2`, Zero GKR-LogUp):**
> - **Inner Proof (Full ZK):** Proves a `MiniVM-G1` execution (`rollup_transfer` or `fibonacci_loop`, `M_in = 13`, 62 constraints) using 2-round **4-ary `DM-GL20` Poseidon2 WHIR** (`320`-bit digests/capacity, `lambdaIop = 131.84` bits conservative `[BCIKS20]` Johnson).
> - **Outer Proof (Non-ZK):** Verifies the inner proof inside a **GKR-free `8,192 × 64` (`M0 = 19`, `N_NEXT = 32`, `DEG_ZC = 8`)** recursive verifier AIR, wrapped in 3-round **`SHA256-WHIR`** (`Goldilocks³`, `K = [5, 4, 4]`, `m_fin = 6`, `lambdaIop = 129.53` bits conservative `[BCIKS20]` Johnson).
> - **End-to-End Soundness & ZK:** Union bound $2^{-131.84} + 2^{-129.53} \approx 2^{-129.26} < 2^{-128}$ (strict `[BCIKS20]` Johnson); inner digest collision $159.21$ bits (`40 B`); outer SHA-256 collision $128.0$ bits classical (`127.21` strict / `~85`-bit BHT quantum). Full ZK of the inner witness is preserved because `INNER_CHAL` contains only values deterministically derived from the already-ZK inner proof.

---

## 1. Shared Finite Field (`Goldilocks³`)

Matches `bch-zk-verifiers/stark/whir-m2-blake3/prover/src/field.rs` bit-for-bit:
- Base prime: `P = 0xFFFF_FFFF_0000_0001 = 2^64 - 2^32 + 1`
- Cubic extension: `EF = F_p[X] / (X^3 - 7)` (`W = 7`), serialized as `24 B` = `[c0: u64le, c1: u64le, c2: u64le]`, each `< P`.
- Primitive $2^{32}$-th root of unity: `PRIMITIVE_ROOT_32 = 0x1856_29dc_da58_878c`.

---

## 2. Inner Hash Primitive: `4-ary DM-GL20` Poseidon2 (`t = 20, r = 15, c = 5`)

- **State width:** `T = 20` Goldilocks elements (`5` capacity lanes `state[15..20]` = `320` bits; `15` rate lanes `state[0..15]`).
- **Rounds:** `R_F = 8` full rounds (`4` initial + `4` final), `R_P = 22` partial rounds (S-box on `state[0]` only), S-box `x -> x^7`.
- **External Linear Layer `M_E` (Horizen/Plonky3 `M4` block-circulant on 5 chunks of 4 elements):**
  - Apply Plonky3 `M4` (`[[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`) independently to each 4-element chunk `state[4g..4g+4]` (`g = 0..4`).
  - Let `s[j] = sum_{g=0..4} state[4g + j]` for `j = 0..3`; add `s[j]` to `state[4g + j]` for all `g = 0..4`.
  - Applied once **before** initial full rounds, after each of the 4 initial full rounds, and after each of the 4 final full rounds (`9` applications total, standard Poseidon2).
- **Internal Linear Layer `M_I`:**
  - `sum = sum_{i=0..19} state[i]`; `state[i] = state[i] * DIAG_20[i] + sum`.
  - Deterministic small invertible diagonal `DIAG_20` (derived and pinned in `dm_gl20.rs` using Plonky3-style distinct powers/constants, verified invertible with zero zero-eigenvalues).
- **Round Constants (`RC_INIT[4][20]`, `RC_INT[22]`, `RC_FINAL[4][20]`):**
  - Deterministically generated once via `SHA256("rec1-dm-gl20-rc-v1" || u32le(idx))` reduced mod `P` (rejection-sampled `< P`) and pinned as literal `pub const` tables in `dm_gl20.rs` so Rust and CashVM share exact identical constants.
- **4-ary Davies-Meyer Compression (`compress4`):**
  - Input: 4 child digests `c0, c1, c2, c3` (`4 × 5 = 20` Goldilocks elements `x[0..20]`).
  - Output (`5` Goldilocks elements = `40 B`): `out[i] = P_20(x)[i] + x[i]` for `i = 0..4` (`Trunc_5(P_20(x) + x)`).
- **Leaf Hash (`hash_leaf`):**
  - Sponge with `rate = 15, cap = 5`, initial capacity `state[15..20] = [DOMAIN_LEAF, len_elems, 0, 0, 0]`, absorb `15` elements per perm (overwrite or add rate; we fix **add-into-rate** sponge, zero-padded final chunk), output `state[0..5]`.
- **Inner Fiat-Shamir Transcript (`Gl20Transcript`):**
  - Sponge `state[0..20]` (`r = 15, c = 5`), initialized by absorbing `DOMAIN_FS_IN` (`SHA256("rec1-g2a-inner-v1")` split into 4×`u64le` mod `P`) then permuting once.
  - `absorb(elems)`: add into `state[0..pos]` (permuting whenever `pos == 15`), permute at `absorb_end` before squeezing.
  - `squeeze_ef() -> EF`: read 3 lanes from `state[0..15]` (permuting when exhausted).
  - `check_pow(bits, nonce: u64)`: absorb `[TAG_POW, nonce]`, permute, require `(state[0].0 & ((1u64 << bits) - 1)) == 0`.
  - **20-bit low-bit PoW check in AIR:** decompose `state[0]` low `bits` bits (only `20..21` boolean bits in 1 ALU row!).

---

## 3. Gate 2a Inner Proof Geometry (`M_in = 13`, Full ZK `MiniVM-G1`)

Verified via `whir_bits.py` (`rc = 0`, `multifoldConservative = True`):
- **Statement:** `MiniVM-G1` (`PUB96 = PROG_HASH[32] || STATE_IN[32] || STATE_OUT[32]`, plus `PROG320`, plus `CTX[32]`).
  - **Public outputs exposed by BOTH inner & outer proofs (`128 B`):** `PUB96 (96 B) || CTX (32 B)` (plus `PROG320` for inner AIR evaluation; in Gate 2a `PROG320` is committed by `PROG_HASH = SHA256(PROG320)` verified on `IN 0` of outer BCH tx and read inside outer AIR or passed via `INNER_CHAL`!).
- **WHIR Params:**
  - `M_in = 13`, `LB_in = 10` (`N0_in = 2^23`)
  - `K_in = [5, 4]`, `domainShrink = [1]`, `oodSamples = [1]`, `caps = [0, 0]`
  - **`TREE0_H = 18 = 2 × 9`** (4-ary depth 9), **`TREE1_H = 18 = 2 × 9`** (4-ary depth 9)
  - **`Q_in = [23, 17]`** (`40` raw queries total, **NO dedup** so outer AIR block count is fixed!)
  - `foldPow = [21, 19]`, `queryPow = [20, 18]` (dev mode `--pow 8` overrides all PoWs to `8` bits)
  - **`m_final_in = 4`** (`a_final_in`: `16` EFs = `384 B`)
  - `ZK_in = True` (full B1 `X_0` selector + B2 `64` blinding rows + B3 Libra masks + `2`-elem `16 B` leaf salts)
  - **`lambdaIop = 131.84` bits** conservative `[BCIKS20]` Johnson; digest collision `159.21` bits (`40 B`).

---

## 4. Gate 2a Outer Recursive AIR (`M0 = 19`, `ZK = False`, `GKR = False`, `Fix A`)

- **Geometry:** `N_ROWS = 8,192` (`LOG_ROWS = 13`), `N_COLS = 64` (`LOG_COLS = 6`), **`N_NEXT = 32`** (`cols 0..31`), **`DEG_ZC = 8`**, `ZK = False`.
- **Uniform Block Schedule (`64` blocks × `128` rows = `8,192` rows exact):**
  - **Blocks `0..23` (`3,072` rows):**
    - Inner Fiat-Shamir transcript replay (absorbing `PUB96`, `CTX`, `rt0_in`, ZC/SH sumchecks, `rt1_in`, OOD, R0/R1 sumchecks, `a_final_in`, final SC, all PoWs) — verifying every absorbed/squeezed value matches `INNER_CHAL`!
    - Inner `EVAL_MINIVM_AIR` (62 MiniVM constraints at `(r_zc_in, r_sh_in)` using `PROG320` from `INNER_CHAL`) + inner `EVAL_W0` + inner terminal equation using `(sum_S0, sum_S1, sum_W0, sum_W1)` from `INNER_CHAL`!
  - **Blocks `24..46` (`23` blocks × `128` rows = `2,944` rows):**
    - Tree 0 raw queries `j = 0..22`: each 128-row block hashes `32` base leaf elems + `2` salt elems (`3` `DM-GL20` perms = `15` rows), climbs `9` levels of 4-ary `DM-GL20` Merkle path (`9 × 5 = 45` rows), folds `32` base elems via `alphas_0[0..4]` (`~20` ALU rows), computes `eq(u_j, z_1)` + accumulates into `(acc_S0, acc_W0)`. End of block `46` asserts `(acc_S0, acc_W0) == (sum_S0, sum_W0)` from `INNER_CHAL`.
  - **Blocks `47..63` (`17` blocks × `128` rows = `2,176` rows):**
    - Tree 1 raw queries `j = 0..16`: each 128-row block hashes `16` EF leaf elems (`48` F) + `2` salt elems (`4` `DM-GL20` perms = `20` rows), climbs `9` levels of 4-ary `DM-GL20` Merkle path (`45` rows), folds `16` EF elems via `alphas_1[0..3]` (`~20` ALU rows), evaluates `a_final_in(u_j)` (`16` monomials, `~16` ALU rows) and asserts equality (`fold_val == a_final_in(u_j)`).
- **`deg-7` Poseidon2-GL20 Row Packing (`5` rows per perm, `DEG_ZC = 8`):**
  - Row `0`: initial `M_E` + Full Round 0 + Full Round 1 (`40` S-box cols + `20` state carry + `4` flags)
  - Row `1`: Full Round 2 + Full Round 3 (`40` S-box cols + `20` state carry)
  - Row `2`: All `22` Partial Rounds (`22` S-box cols + `20` state carry + `22` intermediate `s0` cols)
  - Row `3`: Final Full Round 0 + Final Full Round 1
  - Row `4`: Final Full Round 2 + Final Full Round 3 (+ Davies-Meyer feed-forward add on `cols[20..24]` if `is_dm == 1`!)
  - *(Note: each row's `x^7` constraint has individual degree 7; multiplied by 1-bit `eq_tau` / selector stays `<= DEG_ZC = 8`!)*

---

## 5. `INNER_CHAL` Binary ROM Format (Carried on `IN 2`, Push 2)

Fixed-size canonical `u64le` array (`< P` checked on every element by `IN 2`; absorbed into outer FS transcript by `IN 0` via `2 OP_INPUTBYTECODE` -> **`0 B` malleability**):
- `rt0_in[5]` (`40 B`) + `rt1_in[5]` (`40 B`) = `80 B`
- `a_final_in[16 × 3]` (`48` F) = `384 B`
- `alphas_0[5×3] + alphas_1[4×3] + alphas_fin[4×3]` (`39` F) = `312 B`
- `ood_z1[3] + ood_y1[3] + gamma_0[3]` (`9` F) = `72 B`
- `sum_S0[3] + sum_W0[3] + sum_S1[3] + sum_W1[3]` (`12` F) = `96 B`
- `inner_sc_chals` (`r_zc[7×3], r_sh[7×3], alpha_air[3], gamma_col[3], beta_sh[3], eta[3], zc_evals, sh_evals`, padded to fixed `64` F) = `512 B`
- `q0_idx[23]` + `q1_idx[17]` (`40` F, `< 2^18`) = `320 B`
- `PROG_CTL[32]` (`32` F `< 1024`) + `PROG_IMM[32]` (`32` F `< P`) = `512 B` *(Wait: `IN 0` already hashes `PROG320` = `320 B` vs `PROG_HASH`! Reading `PROG320` directly from `IN 0` saves `512 B` from `INNER_CHAL`!)*
- **Total `INNER_CHAL`:** **`~1,776 B`** (`222` canonical `u64le` elements `< P`), well under budget!

---

## 6. Outer BCH-2026 Transaction Layout (`10` Inputs, `~77–83 KB <= 100 KB`)

Verified via `whir_bits.py` (`rc = 0`, `multifoldConservative = True`, `lambdaIop = 129.53` bits):
- `M0 = 19, LB0 = 8, K = [5, 4, 4], domainShrink = [1, 1], oodSamples = [1, 1], caps = [0, 0, 0]`
- `Q = [27, 18, 15]`, `foldPow = [26, 27, 23]`, `queryPow = [28, 28, 28]`, `m_fin = 6` (`64` EFs = `1,536 B`)
- `TREE0_H = 22`, `TREE1_H = 22`, `TREE2_H = 21` (all SHA-256 binary pruned Merkle trees, **0 B leaf salts**, `sizeConstant: true`)
- **10 Inputs (all locked by identical `70 B` bare P2S `R.hex`):**
  - `IN 0` (`HEAD`): `[PUB96(96), PROG320(320), PHEAD, SHARED]` (`<= 9,850 B`; absorbs `INNER_CHAL` from `IN 2`; checks `SHA256(PROG320)==PROG_HASH`, `CTX`, outer FS, all outer PoWs, outer sumchecks, `a_final(64)`).
  - `IN 1` (`CODE_CORE`): `[blob1(~6.9 KB), AUX_OUT]` (pins `SHA256(blob2)` on `IN 2`; verifies `EVAL_W0` [no Libra!], `EVAL_SHIFT_T`, `HORNER_PK(64+32)`).
  - `IN 2` (`CODE_AIR`): `[blob2(~5.2 KB), INNER_CHAL(~1.8 KB), AUX_AIR]` (`<= 8.5 KB`; validates `< P` on `INNER_CHAL`; executes `EVAL_REC_AIR`).
  - `IN 3..5` (`TREE-0p0..p2`): `27` queries (`9 + 9 + 9`, `32`-base leaves = `256 B`/leaf, `H=22`).
  - `IN 6..7` (`TREE-1p0..p1`): `18` queries (`9 + 9`, `16`-EF leaves = `384 B`/leaf, `H=22`).
  - `IN 8..9` (`TREE-2p0..p1`): `15` queries (`8 + 7`, `16`-EF leaves = `384 B`/leaf, `H=21`).

---

## 7. Build Ownership (3 Parallel Agents, Zero File Overlap)

1. **Agent A (`bch-zk-verifiers/stark/recursive-whir/prover/` — Shared Primitives + Gate 2a Inner Prover):**
   - `Cargo.toml` (zero external deps, pure `std` + `std::thread::scope`)
   - `src/field.rs` (copied from `whir-m2-blake3`), `src/fft.rs`, `src/sha256.rs` (upgraded with `x86_64` `sha_ni` + scalar fallback + bit-exact test vs scalar!), `src/merkle.rs` (remove `.min(16)` cap)
   - `src/dm_gl20.rs` (`4-ary DM-GL20` Poseidon2 `t=20, r=15, c=5`, `R_F=8, R_P=22`, deterministic `RC_*` + `DIAG_20`, `compress4`, `hash_leaf`, `Gl20Transcript`, parallel PoW grinder, unit tests)
   - `src/inner_minivm.rs` (ports `minivm-v2`'s 62-constraint `MiniVM-G1` AIR + `rollup_transfer` & `fibonacci_loop` into 2-round `4-ary DM-GL20` WHIR: `M_in=13, LB_in=10, K=[5,4], Q=[23,17], m_fin=4, ZK=True`, full native verifier + `INNER_CHAL` serializer + defect suite!)
2. **Agent B (`bch-zk-verifiers/stark/recursive-whir/outer-air/` — Gate 2a Outer Recursive AIR + Outer Non-ZK `M0=19` SHA256-WHIR Prover):**
   - Designs & implements the `8,192 × 64` (`N_NEXT=32`, `DEG_ZC=8`, `ZK=False`, `GKR=False`) recursive verifier AIR (`Fix A` `INNER_CHAL` ROM + `deg-7` 5-row Poseidon2) + adapts `whir-m2-blake3`'s `whir_m2.rs` to `M0=19, LB0=8, K=[5,4,4], Q=[27,18,15], m_fin=6, ZK=False, GKR=False`!
   - Wait: to avoid Cargo file conflicts while Agent A writes `prover/src/{dm_gl20.rs,inner_minivm.rs}`, Agent B builds in `outer-air/` first (or imports `prover/src/` once Agent A drops `dm_gl20.rs`!), OR better yet: **let's run Agent A FIRST for `dm_gl20.rs` + `inner_minivm.rs` (fast, ~5–10 min!) while Agent C simultaneously scaffolds the entire 10-input CashVM outer WHIR verifier (`R.hex`, `CODE_CORE`, `TREE-0/1/2` shards, `test-tx.mjs`) in `onchain/`!** Then Agent B wires the exact `dm_gl20.rs` constants into `outer_air.rs` + `outer_whir.rs` with ZERO duplicate constants!
3. **Agent C (`bch-zk-verifiers/stark/recursive-whir/onchain/` — 10-Input Outer Non-ZK `M0=19` CashVM Verifier):**
   - Forks `bch-zk-verifiers/stark/whir-m2-blake3/onchain/` into `recursive-whir/onchain/`.
   - Strips GKR-LogUp (`-1` input, `-11.5 KB`), strips outer ZK (Libra `EVAL_W0`, leaf salts, B2 selectors), updates to **`K = [5, 4, 4], m_fin = 6, Q = [27, 18, 15], N_COLS = 64, N_NEXT = 32, DEG_ZC = 8`**, adds `INNER_CHAL` push 2 on `IN 2` + `2 OP_INPUTBYTECODE` absorption on `IN 0` + `< P` validation loop on `IN 2`, offloads `HORNER_PK` + `EVAL_SHIFT_T` to `IN 1`, and tests `CODE_CORE` + `HEAD` + `TREE-0/1/2` against patched `@bitauth/libauth` (`bchStdPatched` + `bchConsPatched`)!
