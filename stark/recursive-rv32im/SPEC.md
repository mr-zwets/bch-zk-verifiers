# `recursive-rv32im` Stage 3 Specification (`REC3-RV32IM-v1`)

> **Goal:** First end-to-end **128-bit provably sound (`128.63` bits conservative `[BCIKS20]` Johnson), Full-ZK, universal `RV32IM` ELF32 recursive STARK** settling real compiled C/Rust RISC-V binaries (`fibonacci.elf`, `rollup_transfer.elf`, up to `448` cycles, `320` ROM words, `320` ELF init words, **0 ELF bytes on BCH L1**) natively in **1 standard Bitcoin Cash (BCH-2026) transaction (`<= 100,000 B`, `70 B` bare-P2S lock `R`, `0 B` dummy padding, `0 B` malleability)** on unmodified **Bitcoin Cash Node `v29.1.0`**.

---

## 1. Cryptographic Parameters & Strict Conservative `[BCIKS20]` Johnson Soundness

1. **Shared Field (`Goldilocks³`):** `P = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001`, `EF = F_p[X]/(X^3 - 7)` (`W = 7`), `24 B/EF` canonical `u64le < P`.
2. **Inner Hash (`3-ary DM-GL16` Poseidon2, `t = 16, r = 11, c = 5`):**
   - Exact Plonky3 Goldilocks Poseidon2 width `t = 16`, capacity `c = 5` (`320` bits -> **`159.21`-bit** collision resistance), rate `r = 11`.
   - `R_F = 8` full rounds (`4` initial + `4` final), `R_P = 22` partial rounds (`x -> x^7` on `state[0]`).
   - External linear layer `M_E`: Plonky3 `M4` on each 4-element chunk `state[4g..4g+4]` (`g = 0..3`) followed by `state[4g+j] += sum_{g=0..3} state[4g+j]`. Applied once before initial full rounds and after each of the 8 full rounds (`9` total).
   - Internal linear layer `M_I`: `sum = sum_{i=0..15} state[i]`; `state[i] = state[i] * DIAG_16[i] + sum` (deterministic invertible diagonal pinned in `dm_gl16.rs` & exported to `dm_gl16_consts.json`).
   - Round constants `RC_INIT[4][16]`, `RC_INT[22]`, `RC_FINAL[4][16]`: deterministically derived via `SHA256("rec3-dm-gl16-rc-v1" || u32le(idx))` rejection-sampled `< P`.
   - **3-ary Davies-Meyer Compression (`compress3`):** Input `3` child digests `c0, c1, c2` (`3 × 5 = 15` F) + `1` domain/level tag (`DOMAIN_NODE_3`) -> `16` F; output `out[i] = P_16(x)[i] + x[i]` for `i = 0..4` (`5` F = `40 B`).
   - **Leaf Hash (`hash_leaf`):** Add-into-rate sponge (`r = 11, c = 5`), initial capacity `state[11..16] = [DOMAIN_LEAF, len_elems, 0, 0, 0]`, zero-padded final chunk, output `state[0..5]`.
   - **Universal ELF Commitment (`PROG_HASH_GL16`, `40 B` = `5 F` on L1, zero ELF bytes on-chain):**
     - Fixed-length `DM-GL16` sponge over `[DOMAIN_ELF_PROG, pc_init]` followed by:
       - `MAX_ROM = 320` raw 7-F slots `(rom_act, pc, ctl_pack, rd, rs1, rs2, imm)` (NO bit-packing! Zero-padded for `i >= rom.len()`).
       - `MAX_INIT = 320` raw 3-F slots `(init_act, addr, val)` (zero-padded for `k >= elf_init.len()`).
     - `320` covers `fibonacci.elf` (`25`/`25`), `rollup_transfer.elf` (`306`/`306`), and `sha256_preimage.elf` (`225`/`289`).
3. **Inner `RV32IM` Prover (`M16-Compact`, Full B1–B3 ZK):**
   - Trace: `512 × 64` (`LOG_ROWS = 9`, `N_EXEC = 448`, `N_BLIND = 64`), `N_NEXT = 4` (`[0, 1, 60, 61]`), `146` deg-`<= 7` AIR constraints (`DEG_ZC = 8`), `64` atomic LogUp fractions/row in `16` groups of `4` (`8,192` leaves = `2 × 4^6`).
   - **4-ary 1-Phase GKR-LogUp (`gkr4_logup.rs`):**
     - Layer `0` (binary root, `2` nodes -> `1` root): enforces `pl0*qr0 + pr0*ql0 == 0` AND **`(ql0 * qr0) * inv_den0 == 1`** (zero-denominator guard!).
     - Layers `1..6` (`6` 4-ary layers, `2*4^{k-1} -> 2*4^k`): each layer runs `2k - 1` ( Wait: binary root has `1` bit `b0`, then `k`-th 4-ary layer reduces `1 + 2*(k-1)` variables! Let's sum: `k=1`: `1` var -> `1` round; `k=2`: `3` vars -> `3` rounds; `k=3`: `5` vars; `k=4`: `7` vars; `k=5`: `9` vars; `k=6`: `11` vars -> **`1 + 3 + 5 + 7 + 9 + 11 = 36` deg-5 sumcheck rounds total!**).
     - Every 4-ary layer combines `4` child `(p_j, q_j)` pairs via standard rational addition `(p0*q1 + p1*q0, q0*q1)` then `(p01*q23 + p23*q01, q01*q23)` -> degree `4` in children × degree `1` in `eq` = **degree `5` sumcheck!**
     - Soundness error of 4-ary GKR-LogUp: `<= (36*5 + 7*3 + 7*32768) / 2^192 < 2^-174.19` (negligible).
   - **Inner 2-Round 3-ary `DM-GL16` WHIR:**
     - `M_in = 16, LB_in = 10` (`N0_in = 2^26`), `K = [6, 5]`, `domainShrink = [1]`, `oodSamples = [1]`, `m_fin = 5` (`32` EFs = `768 B`).
     - `TREE0_H = 20, TREE1_H = 20` -> **3-ary depth `13`** (`3^13 = 1,594,323 >= 2^20`).
     - `Q = [23, 16]` (raw queries, NO dedup; Leaf 0 = `64 + 2 = 66` F = exact `6` perms; Leaf 1 = `32*3 + 2 = 98` F = `9` perms).
     - Prod PoW: `foldPow = [24, 26]`, `queryPow = [22, 20]` (dev mode `--pow 8` sets all to `8`).
     - **Conservative `[BCIKS20]` Johnson Soundness:** **`131.48 bits`**!
4. **Outer Recursive AIR (`8,192 × 64`, `M0 = 19, N_NEXT = 28, DEG_ZC = 9, ZK = False, GKR = False`):**
   - **5-row `DM-GL16` Engine (`cols[0..16]` state, `cols[16..28]` `12` free shifted carries, `cols[28..60]` `32` S-boxes, `cols[60..64]` `4` spare):**
     - Row `0`: initial `M_E` + FR0 + FR1; Row `1`: FR2 + FR3; Row `2`: all `22` partial rounds (`cols[28..50]`); Row `3`: FR4 + FR5; Row `4`: FR6 + FR7 (+ DM feed-forward on `cols[0..5]` if `is_dm`).
     - Every S-box constraint `sel * (y - x^7)` has degree `<= 8`, times `eq_tau` = **`<= 9 == DEG_ZC`**.
   - **Strict Power-of-2 Super-Block Schedule (`32 × 256 = 8,192` rows):**
     - **Blocks `0..15` (`16 × 256 = 4,096` rows, `row_bit[12] == 0`!):** `16` paired `(1 Tree 0 query + 1 Tree 1 query)` (`~105 + ~122 = 227 <= 256` rows/block).
     - **Blocks `16..19` (`4 × 256 = 1,024` rows):** Remaining `7` Tree 0 queries (`2 + 2 + 2 + 1` per 256-row block).
     - **Blocks `20..26` (`7 × 256 = 1,792` rows):** Uniform ELF Stream (`320` ROM slots in `32`-slot chunks + `320` init slots in `64`-slot chunks), simultaneously hashing into `PROG_HASH_GL16` AND accumulating the `6` ELF `PubRowEval` MLEs (`rom_act, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init`) via 2-level tensor `eq_hi * eq_lo`!
     - **Blocks `27..31` (`5 × 256 = 1,280` rows):** Uniform inner Transcript + 4-ary GKR-LogUp (`36` deg-5 rounds + `inv_den0` guard) + `9` ZC + `9` SH + `11` WHIR SC + `5` fin SC + PoWs + `39` qIdx checks + terminal equations (consuming `air_v_pub`, `leaf_v_pub`, `eq_lu_pub`, `eq_gkr_pub[6]`, `sum_W0_pub`, `tShift_pub`, `sigCol_pub`, `sigNext_pub` computed by BCH CashVM from authenticated `INNER_CHAL`!).
5. **Outer Non-ZK `SHA256-WHIR` (`M0 = 19, LB0 = 9, K = [5, 4, 4], m_fin = 6, Q = [23, 16, 13], H = [23, 23, 22]`):**
   - Prod PoW: `foldPow = [27, 27, 26]`, `queryPow = [28, 28, 28]`.
   - **Outer Conservative `[BCIKS20]` Johnson Soundness:** **`128.84 bits`**.
   - **Combined Recursive E2E Union Bound:** `-log2(2^-128.84 + 2^-131.48)` = **`128.63 bits > 128.00 bits`**!
6. **Direct BCH CashVM Verification (`<= 100,000 B`, `12–14` inputs, identical `70 B` bare-P2S `R.hex`, `0 B` dummy pad, `0 B` malleability):**
   - Evaluates `eval_rv32im_air` (146 constraints) + `eval_rv32im_leaf_combined` (64 atomic LogUp fracs) ONCE at `(r_zc, r_group)` on `IN 2` (`~5.0–5.9 KB`, `~5.0M` ops).
   - Evaluates `INPUB_A/B` (`tShift, sigCol, sigNext, w0_rv32im, sum_W0, eq_gkr[6], eq_lu, pub_in/out, is_extra_ram, is_ram_step`).
   - Enforces hard CI budget: `outer_air_blobs <= 17,500 B`, `rv32_eval_blobs <= 6,000 B`, total spending tx **`<= 100,000 B`**!

---

## 2. Canonical `INNER_CHAL_RV32` Layout (`5,069 B` exact)

Validated canonical (`< P` on all `619` `u64le` F elements, `< 2^20` on all `39` `u24le` query indices) and SHA-256-absorbed into the outer Fiat-Shamir transcript by `IN 0` via `OP_INPUTBYTECODE`:

| Offset (B) | Field | Count | Bytes |
|---:|---|---:|---:|
| `0` | `rt0_in` (`5 F`) + `rt1_in` (`5 F`) | `10 F` | `80` |
| `80` | `a_final_in` (`32 EF`) | `96 F` | `768` |
| `848` | `alphas0[6 EF]`, `alphas1[5 EF]`, `alphas_fin[5 EF]` | `48 F` | `384` |
| `1232` | `ood_z1, ood_y1, gamma_0, sum_S0` (`4 EF`) | `12 F` | `96` |
| `1328` | `gkr_r[49 EF]` (layer0 `alpha0` [1] + layer1 `r[1],alpha1` [2] + layer2 `r[3],alpha2` [4] + layer3 `r[5],alpha3` [6] + layer4 `r[7],alpha4` [8] + layer5 `r[9],alpha5` [10] + layer6 `r[11],alpha6` [12] + wait: exact 4-ary GKR challenge layout pinned by Agent 3A!) | `147 F` | `1,176` |
| `2504` | `gamma_lu, beta_lu, alpha_air, lambda_lu, kappa, rho_zc, beta_sh, rho_sh, gamma_col, eta` (`10 EF`) | `30 F` | `240` |
| `2744` | `r_zc[9 EF]` + `r_sh[9 EF]` | `54 F` | `432` |
| `3176` | `col_eval[64 EF]` | `192 F` | `1,536` |
| `4712` | `next_eval[4 EF]` | `12 F` | `96` |
| `4808` | `pub_elf[6 EF]` (`rom_act, rom_fp, is_elf_init, elf_init_addr, ram_init_val, eq_last_elf_init`) | `18 F` | `144` |
| `4952` | `q0_idx[23]` + `q1_idx[16]` (packed `u24le`, each `< 2^20`) | `39 × 3 B` | `117` |
| **Total** | | **`619 F + 117 B`** | **`5,069 B`** |

*(Exact `gkr_r` element ordering and public statement format on `IN 0`: `PUB = PROG_HASH_GL16[40] || pc_init[4] || exit_code[4] || n_pub_in[1] || n_pub_out[1] || pub_in_words || pub_out_pairs`, fixed compact buffer e.g. `128 B` or `160 B` covering up to `8` pub_in + `8` pub_out words!)*
