# `bch-reccpu` Cryptographic Soundness & Zero-Knowledge Audit Notes

**Scope:** Code-grounded audit of `bch-reccpu` against late-2026 cryptographic results:
1. **Stage 5 Full B1–B3 ZK (`L0B_M19_ZK_P2`)** vs. **ZOOK / HVZK-WHIR** (Chiesa–Fenzi–Weissenberg, `ePrint 2026/391`)
2. **Multi-Chunk Binary-Tree IVC (`K <= 64`) + CashVM `tx-ivc.mjs` + Stage 4 `RollupVault`** vs. **Non-Malleability in IVC** (Campanelli–Chakraborty–Ganesh, `ePrint 2026/2631`)
3. **Poseidon2 `DM-GL16` Sponge & Domain Separation** vs. **Skipping Class** (`ePrint 2026/306`), **Top Gun** (`ePrint 2026/1254`), **Slipway** (`ePrint 2026/1579`), **`CVE-2026-32129`** (`soroban-poseidon`), and the **EF Aug–Dec 2026 Poseidon L1 pivot**.

**Verdict Legend:** `PASS` (verified sound against audited code & threat model) · `CAVEAT` (safe under current protocol constraints, but relies on non-modular assumptions or has latent library footguns) · `OPEN` (unproved formal gap or recommended architectural hardening).

---

## Executive Summary

| Audit Area | Sub-Property | Verdict | Key Code-Grounded Finding |
|---|---|---|---|
| **1. Stage 5 ZK (`L0B_M19_ZK_P2`)** | Merkle hiding & CSPRNG seeding | **PASS** | `2`-F (~128 b) per-leaf salts (`inner_rv32im.rs:688`); CLI defaults to `/dev/urandom` (`main.rs:832`). |
| **1. Stage 5 ZK (`L0B_M19_ZK_P2`)** | ZC, SH, GKR4 L1–L6 Libra §4.3 | **PASS** | Exact full-rank Libra masks + deg-9 Round-0 + `blk=9` child masks (`gkr4_logup.rs:743–1040`). |
| **1. Stage 5 ZK (`L0B_M19_ZK_P2`)** | WHIR Tree 0 query hiding vs. `2026/391` | **CAVEAT** | **B1 (`X_0=1`) cancels identically in Tree 0** via `(leaf[2m] + leaf[2m+1])/2 = W_hat(Y_m^2)`! Tree 0 relies entirely on B2 (`256` `is_blind_scale` rows/col) + coset `g=7` (`22 + 9 = 31 << 256`, safe today, not modular code-level ZK). |
| **1. Stage 5 ZK (`L0B_M19_ZK_P2`)** | WHIR Tree 1, OOD, `a_final`, folding SC | **PASS** | B1 gives `>= 29` unused base-$F$ randoms per `f_1` coordinate (`8,192` EF dims vs. `<= 817` EF constraints). |
| **1. Stage 5 ZK (`L0B_M19_ZK_P2`)** | GKR4 L0/L7 + non-ZK outer `L1_PLONK_32K` | **OPEN** | GKR4 Layer 7 (`k = 7`) emits unmasked children (`gkr4_logup.rs:743`) relying on non-linear B2 coupling; no closed-form HVZK simulator proof yet. Outer `L1_PLONK_32K` is non-ZK (witnesses `pub_in`/`pub_out` plaintext; private witness remains hidden iff inner proof is HVZK). |
| **2. Multi-Chunk IVC (`K <= 64`)** | Cross-execution splicing & `v_self_hash` | **PASS** | `IVC_LEAF2` shares `(elf_boot_hash, ctx, io_in)`; `IVC_NODE2` + `IVC_ROOT_64K` inductively pin `v_self_hash` to `RT_PRE_NODE2` (`ivc_plonk_ver.rs:3171–3189, 3265–3282`). |
| **2. Multi-Chunk IVC (`K <= 64`)** | `halted` monotonicity & `WRITE_OUT` | **PASS** | AIR forbids `halted: 1 -> 0` and gates `WRITE_OUT` strictly on `(!halted_in && halted_out)` (`rv32im_air.rs:2723–2790, 3138–3139`). |
| **2. Multi-Chunk IVC (`K <= 64`)** | `TX 1 -> TX 2` boundary (`tx-ivc.mjs`) | **PASS** | `commit1` fixes `SHARED` challenges (`alphaAir`, `rZc`, `zFull`) + `rt_w`, cryptographically pinning `pub96` & `CTX` under SHA-256 (`tx-ivc.mjs:238–269, 650–675`). |
| **2. Multi-Chunk IVC (`K <= 64`)** | IVC non-malleability (`ePrint 2026/2631`) | **CAVEAT** | Tree depth `K` and PoW/seed nonces are malleable for identical `PubStmt16` (no simulation-soundness). **Mitigated in Stage 4** by `RollupVault` singleton `vaultCat` NFT + monotonic `batchId` + burned `ProofTicket` (`RollupVault.cash:299–327`). |
| **3. Poseidon2 `DM-GL16`** | Parameters, matrices & cryptanalysis | **PASS** | `t=16, d=7, R_F=8, R_P=26` (`+4` margin), invertible MDS `M_E`, distinct-diagonal `DIAG_16` (`M_I^{-1}` closed form), Davies-Meyer on `compress3`/`compress16_u32`, outer L1 is pure SHA-256. |
| **3. Poseidon2 `DM-GL16`** | Sponge padding (`CVE-2026-32129`) & domains | **CAVEAT** | All active fixed-length & `hash_leaf*` callers are **not vulnerable**. Two hygiene caveats: (1) `Gl16Transcript` lacks internal `10*`/length framing (`absorb(&[])` in `Squeeze` mode is now guarded as a no-op at `dm_gl16.rs:1485`); (2) `hash_leaf`/`hash_leaf_r9`/`hash_leaf_r8` share `DOMAIN_LEAF` without rate tag in `state[13]`, and `compute_io_hash_gl16` puts `DOMAIN_IO_PUB` in rate lane `st[0]` (`l1_plonk_l0a.rs:48–64`). |

---

## 1. Stage 5 Full B1–B3 ZK (`L0B_M19_ZK_P2`) vs. ZOOK / HVZK-WHIR (`ePrint 2026/391`)

### 1.1 Profile Geometry & Complete Transcript Inventory

In `rv32im_air.rs:423–440, 467–570`, `InnerProfile::L0B_M19_ZK_P2` configures:
- **Trace (`X_0 = 0`):** `4,096 × 64` base-field ($F = \mathbb{F}_p$, $p = 2^{64}-2^{32}+1$) rows (`log_rows = 12`): `0..2047` `EXEC`, `2048..2559` `P2` (`64 × 8`), `2560..2815` `is_blind_gkr` (`256` rows), `2816..3071` `is_blind_scale` (`256` rows), `3072..4095` `BOOT` (`256 × 4`).
- **B1 companion half (`X_0 = 1`):** `2^{18} = 262,144` uniform random $F$ elements (`fill_randomizer(&seed32, b"B1RN", ...)` at `inner_rv32im.rs:2399–2404`), containing the `4+4+4` factored Libra table at `addr = 1 | (lane << 1) | (0 << 3) | (d << 7) | (loc << 11) | (blk << 15)` (`inner_rv32im.rs:2428–2473`).
- **WHIR geometry (`round_geoms()`):** `m0 = 19, lb0 = 10, n_rounds = 2, K = [6, 5], ds = [2], Q = [22, 16], n_ood = 1, m_final = 8 (256 EFs), cap_d3 = 2, pow = [28, 28]`:
  - Round 0: `log_n0 = 29, tree_h = 23, leaf_elems = 64 F + 2 F salt`, coset `g = 7` (`inner_rv32im.rs:674–683`).
  - Round 1: `m1 = 13, ell1 = 14, log_n1 = 27, tree_h = 22, leaf_elems = 32 EF + 2 F salt`, coset `g_1 = 7^{64}`. *(Minor doc typo at `inner_rv32im.rs:670` says `<omega_{21}>`; actual domain is `<omega_{27}>`.)*

Every value emitted in `InnerRv32Proof` (`inner_rv32im.rs:3566–3610`):

| Transcript Component | Size / Count | Hiding Mechanism in Code | Verdict |
|---|---|---|---|
| `rt0_in`, `cap0`, `mid_roots[0]`, `mid_caps[0]` | `2` roots, `9+9` cap digests | `2`-F (~128 b) per-leaf salt `leaf_salt_f2(seed32, tree_tag, leaf_idx)` (`inner_rv32im.rs:688–697, 2057, 2163`). Unopened leaves hidden in ROM (`DM-GL16`). *(Tiny `2^{-32}` modulo bias from `% P` in `leaf_salt_f2` is negligible for hiding.)* | **PASS** |
| `elf_max_addr`, `n_elf_init` | `2` `u32` | Public properties of the fixed ELF committed in `prog_hash_gl16`. | **PASS** |
| `gkr4` Layer 0 (`pl0..qr0, root4, inv_den0`) | `9` EFs | 4-quadrant B2 `is_blind_gkr` spanning-tree Pairs A (`Q0↔Q1`), B (`Q2↔Q3`), C (`Q0↔Q3`) (`rv32im_air.rs:3403–3415, 5603–5624`) randomize ratios `p_i/q_i`; `256` `is_blind_scale` rows have unique per-quadrant random columns (`33..35`, `37..39`, `44/50/51`, `20..23`) randomizing all 4 `q_i` independently over `EF^\times`. | **PASS** |
| `gkr4` Layers `k = 1..6` (`h_pad`, `sc_polys`, `sc_r0_deg9_hi`, `children'`, `v_mask`) | `42` SC rds + `6` deg-9 hi + `48` children' + `12` h/v | Libra §4.3 (`gkr4_logup.rs:743–1040`): fresh committed `g_k` (Round 0 deg-9, others deg-5) + fresh `blk=9` child masks `m_k[0..8]` blind `children' = V_c(r_sc) + r_0(1-r_0) m_k[c]`; `h_pad_{k+1} = H(g_{k+1}) - M_{lin,k}` removes the `rho_k` squeeze cleanly. Full-rank Libra mask system. | **PASS** |
| `gkr4` Layer `7` (leaf layer: `h_pad_7`, `sc_polys`, `children`, `v_mask_7`) | `14` SC rds + `8` children + `2` h/v | `sc_polys` masked by `g_7`; **however `mask_this_layer` is `false` at `k = layers = 7` (`gkr4_logup.rs:743`)**, so `children[0..8]` are unmasked leaf MLEs `(P, Q)` at `(b0, b1, r_row_lu[2..12], r_group)` relying on 128 B2 rows per `(b0, b1)` coset (`64` `is_blind_gkr` + `64` `is_blind_scale`). | **OPEN** |
| Zerocheck (`h_zc`, `zc_sc`, `zc_sc_deg9_hi`, `v_g_zc`) + `col_eval[64]`, `next_full[18]` | `12` deg-9 rds + `82` evals | Round polys masked by `blk=0` `g_zc` (`109` EFs, full rank). `col_eval`/`next_full` masked linearly by `256` unconstrained `is_blind_scale` rows + `256` `is_blind_gkr` rows per column (`<= 6` base-$F$ functionals/col). | **PASS** |
| Shift SC (`h_sh`, `sh_sc`, `sigma_shift`, `v_g_sh`) | `12` deg-2 rds + `1` eval | Round polys masked by `blk=1` `g_sh` (`25` EFs, full rank). `sigma_shift` masked by B2 rows (`<= 3` base-$F$ functionals). | **PASS** |
| WHIR Tree 0 openings (`Q0 = 22` leaves × `64 F`) | `1,408` base-$F$ evals | **B1 (`X_0=1`) cancels out identically!** See §1.2 below. Masked solely by B2 `is_blind_scale` (`256` rows/col) + coset shift `g = 7` (`22` column-pair evals `<< 256`). | **CAVEAT** |
| WHIR `round_sc[0..2]`, `mid_ood_y[0]`, Tree 1 (`Q1 = 16 × 32 EF`), `a_final[256]`, `fin_sc[8]` | `817` total EF functionals on `f_1` | After `k0 = 6` folds, every one of `f_1`'s `8,192` EFs is masked by `>= 29` unused base-$F$ `b1_rand` lanes (`c_2..c_5 != 0` or `lane = 3`). `817 << 8,192` EF dims. | **PASS** |
| Public `io_hash_gl16`, `ctx`, & Outer `L1_PLONK_32K` | `128 B` `PubStmt16` + non-ZK outer proof | Outer `L1_PLONK_32K` (`l1_plonk_l0b.rs:4136–4190`) is **non-ZK** and witnesses `pub_in[0..8]`, `pub_out[0..8]`, and the entire `InnerRv32Proof`. Private witness (`SYSCALL_READ_WIT`) never enters `L1_PLONK_32K`; `pub_in`/`pub_out` are public (not hidden by `io_hash_gl16`!). | **CAVEAT** |

### 1.2 Critical Algebraic Finding: B1 Cancellation in Tree 0 & Exact Randomizer Budget

Because `X_0` is bit `0` (the LSB) of `f0_evals` (`inner_rv32im.rs:2402–2410`), the Möbius transform `evals_to_monomials_base(&mut f0_mono, 19)` (`fft.rs:17–26`) leaves all even-index monomials `f0_mono[2k]` depending **exclusively** on the witness half $W$ (`X_0 = 0`), while `f0_mono[2k+1]` carries $R - W$ (`b1_rand - W`):
$$\hat{f}_0(Y) = \hat{W}(Y^2) + Y \cdot \bigl(\hat{R}(Y^2) - \hat{W}(Y^2)\bigr)$$
In `build_tree0_3ary` (`inner_rv32im.rs:2046–2056`), each opened leaf of size $2^{k_0} = 64$ places `bitrev(0, 6) = 0` and `bitrev(1, 6) = 32` adjacent at `(leaf[2m], leaf[2m+1])`, which are evaluations at $(Y_m, -Y_m)$. Therefore, for every $m \in \{0..31\}$ in every opened Tree 0 leaf:
$$\frac{\text{leaf}[2m] + \text{leaf}[2m+1]}{2} = \hat{W}(Y_m^2) \in \mathbb{F}_p$$
**completely annihilates all $2^{18}$ elements of B1 (`b1_rand`)!**

Why this does **not** break confidentiality in `L0B_M19_ZK_P2` today:
1. **Coset non-vanishing (`whir_coset_shift`, `inner_rv32im.rs:674–683`):** The B2 `is_blind_scale` block (`r_11=1, r_10=0, r_9=1, r_8=1`, rows `2816..3071`) contributes $U^{2^{17}}(1 - U^{2^{16}})U^{2^{15}}U^{2^{14}}\hat{B}_{\text{scale}}(U)$ to $\hat{W}(U)$ ($U = Y^2$). Because $g = 7$ is a primitive root of $\mathbb{F}_p^\times$ of order $p - 1 = 2^{32}(2^{32}-1)$, no pure power-of-2 power $7^{2^k}$ lies in any 2-adic subgroup $\langle \omega_s \rangle$ (since $(2^{32}-1) \nmid 2^{k+s}$). Hence $1 - U^{2^{16}} = 1 - Y^{2^{17}} \neq 0$ for **every** point on Tree 0 ($7 \cdot \langle \omega_{29} \rangle$) and Tree 1 ($7^{64} \cdot \langle \omega_{27} \rangle$).
2. **Exact randomizer budget vs. constraints:**
   - **B2 (`is_blind_scale` unconstrained pool for $\hat{W}(U)$):** `256` unconstrained random rows per column (`16,384` $F$ total; plus `256 × 64 - 256 × 9 = 14,080` independent $F$ in `is_blind_gkr`). In each Tree 0 leaf, all `32` values $U_m = Y_m^2$ share $U_m^{32} = y_q^{64}$ (and $V_q = U_m^{64} = y_q^{128}$), so each leaf reveals `1` evaluation of $\hat{W}_c(V_q) + y_q^{64}\hat{W}_{c+32}(V_q)$ per pair $(c, c+32)$. Across `Q0 = 22` leaves + `col_eval` (`3 F`/col) + `next_full` (`3 F`/col) + `sigma_shift` (`<= 3 F`/col), each column faces at most **`22 + 9 = 31` base-$F$ linear equations vs. `256` unconstrained `is_blind_scale` randomizers** (`8.2×` margin; total `953 << 16,384`).
   - **B1 (`b1_rand` pool for `R`, `f_1`, Tree 1, OOD, `a_final`):** `262,144` total $F$ minus `493` Libra EFs (`109` ZC + `25` SH + `240` GKR L1–L6 + `71` GKR L7 + `48` `blk=9` child masks = `1,479 F`) leaves **`260,665` unused uniform $F$**. Because Libra slots occupy only `c_2=c_3=c_4=c_5=0, lane ∈ {0,1,2}`, folding `k0 = 6` variables mixes **`>= 29` unused base-$F$ randoms into every single one of `f_1`'s `8,192` EFs** (`dim_F(EF) = 3 << 29`). Total EF functionals on `f_1` across Tree 0 fold consistency (`22`), `mid_ood_y[0]` (`1`), Tree 1 (`16 × 32 = 512`), `a_final` (`256`), `round_sc[1]` (`10`), and `fin_sc` (`16`) = **`817 << 8,192` EF dimensions** (`10×` margin; `3,125 << 260,665` in base-$F$).
   - **Step 0 & Step 1 of `round_sc[0]` (`inner_rv32im.rs:2241–2254`):** At `s = 0`, `c2` is masked by `<b1_rand, w_0(0, ·)>`; at `s = 1`, even though `f_1` after 1 fold has only 2 base-$F$ terms per coordinate, the inner product `<R_0, w_{W,0}>` contracts $2^{17}$ random $F$ entries against $EF$-valued weights `w_W`, spanning all 3 coordinates of $EF$.

### 1.3 Comparison Against Modular HVZK-WHIR / ZOOK (`ePrint 2026/391`)

| ZOOK / HVZK-WHIR Requirement (`ePrint 2026/391`) | `L0B_M19_ZK_P2` Status | Assessment |
|---|---|---|
| **1. Masked sumchecks** (committed randomizers opened linearly with witness) | Libra masks for ZC, SH, GKR4 L1–L7; B1 `X_0=1` inner-product masking for WHIR fold SCs | **PASS** (functional parity; WHIR fold SCs are masked by B1 rather than an additive Libra poly). |
| **2. Code-switching / codeword-level query hiding** | **B1 cancels in Tree 0**; relies on trace-internal B2 (`is_blind_scale`) + coset `g=7` | **CAVEAT** — non-modular coupling between WHIR query budget (`Q0`) and AIR row partition (`n_blind/2 = 256`). |
| **3. Base-case hiding (`a_final`)** | Full-support B1 masking across all `256` EFs (`>= 976` unused `b1_rand` per coeff) | **PASS** |
| **4. Query-independence & formal HVZK simulator** | Unopened leaves salted (`2 F`); **GKR4 Layer 7 children unmasked** (`gkr4_logup.rs:743`) | **OPEN** — simulating `(GKR4 L0, GKR4 L7 children, col_eval, Tree 0 W_hat)` jointly requires a non-linear degree-4 algebraic distribution proof over B2 rows rather than a clean linear-algebraic simulator. |

**Hardening Recommendations (Area 1):**
1. **Eliminate B1 Tree-0 cancellation (or adopt ZOOK masking):** Move the B1 companion bit from LSB (`X_0`, bit `0`) to the **MSB** (`X_{18}`, bit `18`), or add a small ZOOK-style degree-bounded randomizer codeword to `f0_mono` (e.g., `+ Z_H(Y) * r_tree0(Y)` or MSB `X_{18}` so `f0(Y) = W(Y) + Y^{2^{18}} (R(Y) - W(Y))`, where `Y^{2^{18}}` is constant per leaf and does **not** cancel between `Y` and `-Y` — check that `Y^{2^{18}} != 0` on `7 * <omega_{29}>`!).
2. **Extend Libra §4.3 child masking to GKR4 Layer 7 (`k = layers`):** Masking the leaf-layer children (or adding 8 fresh EF leaf-layer masks) removes the last non-linear coupling between `gkr4.layers[6].children` and B2 rows, enabling a clean algebraic HVZK simulator proof.
3. **Document public I/O boundary clearly:** State explicitly that `SYSCALL_READ_PUB`/`SYSCALL_WRITE_OUT` are **public** (witnessed in non-ZK `L1_PLONK_32K`), while only `SYSCALL_READ_WIT` + execution trace are zero-knowledge.

---

## 2. Multi-Chunk Binary-Tree IVC vs. Non-Malleability in IVC (`ePrint 2026/2631`)

### 2.1 Concrete Attack-Surface Audit

1. **Cross-execution splicing (`ctx`, `elf_boot_hash`, `io_in`, chunk index):** **PASS**
   - **`IVC_LEAF2` (`l1_plonk_l0b.rs:6056–6165`):** Witnesses `SharedChunkPub { elf_boot_hash, ctx, in_act, n_pub_in, pub_in }` **once** and feeds the exact same wires into both `compile_l0b_chunk_child` Fiat-Shamir transcripts (`l1_plonk_l0b.rs:5302–5309`). Splicing a chunk proof from another `elf_boot_hash`, `ctx`, or `pub_in` fails transcript verification.
   - **`IVC_NODE2` (`ivc_plonk_ver.rs:3043–3058`):** `c_merge_node_stmts` enforces exact equality of `L.state_out == R.state_in`, `L.halted_out == R.halted_in`, `L.elf_boot_hash == R.elf_boot_hash`, `L.exit_code_out == R.exit_code_in`, `L.ctx == R.ctx`, `L.n_pub_in == R.n_pub_in`, and `L.io_in_empty == R.io_in_empty`.
   - **Chunk index omission:** `NodeStatement` (`ivc_stmt.rs:24–38`) intentionally omits `chunk_idx`. Because `state_in_hash`/`state_out_hash` commit via 128-perm `DM-GL16` (`DOMAIN_CONT_STATE`, `rv32im_air.rs:943–972, 3205–3230`) to the **entire** RV32IM state `(pc, halted, exit_code, regs[0..32], rw_mem[0..992])` and `IVC_ROOT_64K` anchors `state_in == init_chunk_state_hash()` (`ivc_plonk_ver.rs:3284–3285`), a chunk can only be spliced at another position if the machine genuinely reaches the identical full state (a true execution cycle or post-halt frozen state `halted: 1 -> 1`).

2. **Inductive `v_self_hash` pinning (`IVC_NODE2` & `IVC_ROOT_64K`):** **PASS**
   - **`IVC_LEAF2` (`l1_plonk_l0b.rs:6184, 6195`):** Hardcodes `v_self_hash = 0` in the emitted `NodeStatement`.
   - **`IVC_NODE2` (`ivc_plonk_ver.rs:3131, 3171–3189`):** Bakes `RT_PRE_LEAF2` as a compile-time constant into `Tree_pre` (`RT_PRE_NODE2`). For **both** children $j \in \{L, R\}$, it pins:
     - `child.rt_pre == is_leaf ? RT_PRE_LEAF2 : v_self_rt_pre` (checked against `ver.rt_pre` folded from `cap_pre` in `compile_verify_ivc_plonk`),
     - `is_leaf == 0 => child.v_self_hash == v_self_rt_pre`, and `is_leaf == 1 => child.v_self_hash == 0`.
   - **`IVC_ROOT_64K` (`ivc_plonk_ver.rs:3233–3238, 3265–3282`):** Bakes **both** `RT_PRE_LEAF2` and `RT_PRE_NODE2` as compile-time constants into `RT_PRE_ROOT_64K` (pinned on-chain via `initStPre` in `tx-ivc.mjs:893`), enforcing `root.rt_pre == is_leaf2 ? RT_PRE_LEAF2 : RT_PRE_NODE2` and `root.v_self_hash == (is_leaf2 ? 0 : RT_PRE_NODE2)`. By structural induction, no malicious circuit `rt_pre'` can ever be substituted at any tree level.

3. **`halted_in` / `halted_out` / `WRITE_OUT` abuse & early truncation:** **PASS**
   - **Monotonicity:** `L0B_CHUNK_P2` AIR (`rv32im_air.rs:2723–2790`) enforces `halted == cb.halted_in` at row `0`, `halted * (1 - next_halted) == 0` on all transitions, `paused * halted == 0`, `halted + paused == 1` at `eq_last_exec`, and `halted == cb.halted_out` at `eq_last_exec`. Hence `halted: 1 -> 0` is impossible; only `0 -> 0`, `0 -> 1`, or `1 -> 1` transitions exist.
   - **Unique `WRITE_OUT`:** `rv32im_air.rs:3138–3139` forces `SYSCALL_WRITE_OUT` (`fec * u3`) to be `0` unless `cb.halted_in == 0 && cb.halted_out == 1`. `compile_l0b_chunk_child` (`l1_plonk_l0b.rs:5271–5274`) forces `(1 - is_halt_edge) * n_pub_out == 0` and zeroes inactive `pub_out`. Both `IVC_LEAF2` (`l1_plonk_l0b.rs:6170`) and `IVC_NODE2` (`ivc_plonk_ver.rs:3062–3081`) enforce `l_edge * r_edge == 0` and empty `io_out` on the non-halting side.
   - **No early truncation:** `IVC_ROOT_64K` (`ivc_plonk_ver.rs:3284–3288`) pins `halted_in == 0`, `halted_out == 1`, `exit_code_in == 0`, `exit_code_out == 0`, and `halted` can only transition `0 -> 1` on a genuine `SYSCALL_HALT` ECALL (`rv32im_air.rs:2784–2790`).

4. **On-chain `TX 1 -> TX 2` boundary (`onchain/tx-ivc.mjs`):** **PASS**
   - `TX 1 IN 0` (`tx-ivc.mjs:238–269`) computes `commit1 = SHA256("ivc64-t1" || rt_w || rt1 || rt2 || SHA256(SHARED) || SHA256(a_final) || outs168)` and locks all 4 outputs to `P2SH32(redeemStage2(commit1, R_VAULT))` with Vault satoshi & CashToken preservation on `OUT 0`.
   - Although `TX 1` does not hash `pub96` or `CTX` directly, `SHARED` commits to all Fiat-Shamir challenges (`alphaAir`, `rZc`, `rSh`, `zFull`) derived via SHA-256 from `(initStPre, rt_w, pub96, CTX, gkr4, ...)`. Under SHA-256 collision resistance, an attacker observing `TX 1` in the mempool **cannot** substitute different `TX 2` outputs (`CTX`) or a different `pub96`.
   - `R_VAULT_SEQ` (`105 B`) gates `TX 1` via top-level Schnorr `OP_CHECKSIGVERIFY` (`tx-ivc.mjs:962–973`). `R_VAULT_PUB` (`61 B`) requires a `0.05 BCH` (`5,000,000` sat) anti-griefing bond on `TX 1 OUT 0` (`tx-ivc.mjs:271–273`), slashable as a permissionless bounty after `CSV = 6` blocks (`tx-ivc.mjs:1022–1039`) if a bogus `TX 1` stalls.

### 2.2 Non-Malleability Analysis vs. `ePrint 2026/2631` & Responsibility Split

Campanelli–Chakraborty–Ganesh (`ePrint 2026/2631`) show that standard Valiant-style IVC constructions do **not** achieve simulation-soundness or proof non-malleability "for free". Concretely, in `bch-reccpu`:
- **Tree-depth / padding malleability:** Because `IVC_ROOT_64K` verifies any tree depth $K \in \{2, 4, 8, \dots\}$ under the same `RT_PRE_ROOT_64K` and `PubStmt16` does not commit to $K$, anyone with an `IVC_LEAF2`/`IVC_NODE2` proof can append `halted: 1 -> 1` frozen chunks to create a new valid proof of larger depth $K'$ for the **exact same `PubStmt16`**.
- **PoW-nonce & seed malleability:** Re-grinding any WHIR PoW nonce (or changing `zk_seed` on Tier 0) yields a distinct valid outer proof for the identical `PubStmt16`.
- **Proof replay:** The IVC verifier alone is stateless — a valid `(TX 1, TX 2)` proof can be re-executed on `R_VAULT_PUB` to mint another `ProofTicket` for the same `PubStmt16`.

| Security Property | Guaranteed by IVC + `tx-ivc.mjs` | Already Enforced by Stage 4 (`rollup-vault/` + `rollup_bridge.rs`) | Required for Any Custom Non-Rollup Vault Covenant |
|---|---|---|---|
| Valid RV32IM execution of pinned `PROG_HASH_GL16` | **Yes** (`tx-ivc.mjs:976, 1015`) | Inherited | Inherited |
| Unique `WRITE_OUT` & non-truncated `HALT(0)` | **Yes** (`rv32im_air.rs:3138`, `ivc_plonk_ver.rs:3285`) | Inherited | Inherited |
| `TX 2` output binding (`CTX` = `trunc224(SHA256(outputs))`) | **Yes** (`ctx.mjs:8–24`, `plonk_tx_shared.mjs:399–435`) | **Yes**: `rollup_bridge.rs:407–458` verifies `CTX` preimage against pinned `(vaultCat, ticketGateHash, R_VAULT, ticketDigest)` | Guest **MUST** call `SYSCALL_READ_CTX` and verify all `TX 2` outputs! |
| Replay protection & state-transition uniqueness (defeats `2026/2631` malleability/replay) | **No** (stateless proof verifier; `ProofTicket` can be re-minted on `R_VAULT_PUB`) | **Yes**: `RollupVault.cash:299–327` enforces singleton `vaultCat` NFT, `expectedDigest` binding `oldBatchId` + `oldState.l2StateRoot`, atomic `batchId + 1`, and single-use burned `ProofTicket` (`IN 1`) | **MUST** enforce singleton UTXO/NFT custody + monotonic nonce/`batchId` or nullifier (or `{bindNftCommitment: true}` Pattern A, `plonk_tx_shared.mjs:34–36`). |
| `R_VAULT_PUB` mempool stalling / griefing | **Yes** (`0.05 BCH` bond + `CSV = 6` bounty revert) | **Yes** (`VerifierMintGate` `tx-ivc.mjs:627–647` + `ProofTicketGate.burnStale` at `144` blocks) | Keep bond + `CSV` revert or sequencer `CHECKSIGVERIFY` lane. |

---

## 3. Poseidon2 `DM-GL16` Sponge & Domain-Separation Audit

### 3.1 Concrete Parameter & Linear-Layer Verification (`prover/src/dm_gl16.rs`)

- **Field & S-box:** Goldilocks $p = 2^{64} - 2^{32} + 1$; $S(x) = x^7$ (`dm_gl16.rs:195–207`), invertible since $\gcd(7, p - 1) = 1$.
- **Width & Rounds:** $t = 16$ ($1{,}024$-bit state), $R_F = 8$ ($4$ initial + $4$ final full rounds, with initial `apply_me` pre-whitening at `dm_gl16.rs:394`), **$R_P = 26$** (`+4` partial rounds above Poseidon2's baseline $R_P = 22$ for $t=16, d=7$).
- **External Matrix $M_E$ (`dm_gl16.rs:212–288`):** $(I_4 + J_4) \otimes M_4$ with $M_4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]$ (MDS over $\mathbb{F}_p$, $\det(M_4) = 35$, $\det(I_4+J_4)=5$). Exact inverse `apply_me_inv` verified via `INV_175` (`dm_gl16.rs:46, 1756–1790`).
- **Internal Matrix $M_I$ (`dm_gl16.rs:50–56, 338–366`):** $M_I = \text{diag}(\mu_0, \dots, \mu_{15}) + J_{16}$ with `DIAG_16 = [-2, 1, 2, 4, 8, ..., 2^{14}]`. All 16 diagonal entries are **pairwise distinct and nonzero**; invertible via Sherman-Morrison $1 + \sum \mu_i^{-1} = 40959 / 16384 \neq 0 \pmod p$ (`INV_40959` at `dm_gl16.rs:47`), and the $(t-1) \times (t-1)$ passive submatrix $\hat{M}_I$ on lanes `1..15` has 15 distinct eigenvalues (full-degree minimal polynomial).
- **Round Constants (`dm_gl16.rs:1714–1754`):** Deterministically generated via `SHA256("rec3-dm-gl16-rc-v1" || u32le(idx))` with rejection sampling `< P` (`verify_pinned_constants`). AVX-512F 8-lane kernel (`dm_gl16.rs:438–775`) is bit-exact with scalar `permute` (`test_dm_gl16_rp26_constants_inverses_and_avx512_parity`).

### 3.2 Complete `DM-GL16` Call-Site & Padding Matrix

| Primitive / Call Site | Code Location | Mode | Rate / Cap | Domain Separation | Padding / Length | `CVE-2026-32129` | Verdict |
|---|---|---|---|---|---|---|---|
| `compress3` / `compress3_8x` (3-ary Merkle nodes, `rt_elf` meta) | `dm_gl16.rs:875, 1021` | **Davies-Meyer** (`P(x)+x`, `5 F`) | Fixed `15 F` in + `1` tag | `x[15] = DOMAIN_NODE_3` | Fixed `16 F` | Not vulnerable | **PASS** |
| `compress16_u32` (`SYSCALL_POSEIDON2_COMPRESS`, `a7=4`) | `dm_gl16.rs:422`, `rv32im_air.rs:3233` | **Davies-Meyer** (`P(x)+x`, `4 F` = `256 b`) | Fixed `16 × u32` in | `x[0] = inp[0] + DOMAIN_GUEST_P2` (`x[15] < 2^{32} != DOMAIN_NODE_3`) | Fixed `16 F` | Not vulnerable | **PASS** |
| `hash_leaf` / `hash_leaf_r9` / `hash_leaf_r8` (WHIR leaves & `NodeStatement`) | `dm_gl16.rs:895–1128`, `ivc_stmt.rs:155` | Additive sponge (`5 F`) | `r=11/c=5`, `r=9/c=7`, `r=8/c=8` | `st[11] = DOMAIN_LEAF`, `st[12] = F(len)` (+ `DOMAIN_IVC_NODE` in `elems[35]` for `NodeStatement`) | Exact `len` in cap `st[12]` | **Protected** (`[m]` vs `[m,0]` differ in `st[12]`) | **CAVEAT** *(rates share `DOMAIN_LEAF`)* |
| `compute_prog_hash_gl16_boot_n` / `_chunk` | `rv32im_air.rs:795–938` | Additive sponge (`5 F`) | `r=11 / c=5` (`320 b`) | Cap `st[11..16] = [DOMAIN_ELF_META, pc_init, ...]` | Fixed `256`/`512` perms | Not vulnerable | **PASS** |
| `compute_cont_state_hash` (`STATE_IN` / `STATE_OUT`) | `rv32im_air.rs:943–972` | Additive sponge (`5 F`) | `r=8 / c=8` (`512 b`) | Cap `st[11..16] = [DOMAIN_CONT_STATE, pc, halted, exit_code, 0]` | Fixed `128` perms (`32 + 992` words) | Not vulnerable | **PASS** |
| `compute_io_hash_gl16` (`PubStmt16` I/O hash) | `l1_plonk_l0a.rs:44–65` | Additive sponge (`5 F`) | `r=11 / c=5` (`320 b`) | **Rate lane** `st[0] = DOMAIN_IO_PUB` (`st[11..16] = 0`) | Fixed `25 F` (`3` perms; unused slots zeroed in circuit) | Not vulnerable | **CAVEAT** *(tag in rate lane `st[0]`)* |
| `compute_prog_hash_gl16` (legacy L0a ELF stream) | `dm_gl16.rs:1174–1189` | Additive sponge (`5 F`) | `r=11 / c=5` | **Rate lane** `st[0] = DOMAIN_ELF_PROG` (`st[11..16] = 0`) | Fixed `3,203 F` (`292` perms) | Not vulnerable | **CAVEAT** *(legacy, tag in `st[0]`)* |
| `Gl16Transcript` (inner & IVC Fiat-Shamir duplex) | `dm_gl16.rs:1443–1640` | Additive duplex (`r=9 / c=7`, `448 b`) | `RATE_EF = 9` | Initial perm on `[DOMAIN_FS_IN[0..4], 0..0]`; `TAG_POW` for PoW; `Squeeze(1)` skips PoW lane `st[0]` | Fixed schedule via `header_elems()`, **no internal `10*`/len pad** | **Safe in fixed callers; vulnerable if reused variable-len** | **CAVEAT** |

### 3.3 Assessment Against Late-2026 Poseidon2 Cryptanalysis & EF Pivot

1. **Top Gun (`ePrint 2026/1254`, Sanso–Vitto — Degree Annihilation):** Targets low-degree S-boxes ($d = 3, 5$) and narrow partial-round margins via algebraic degree cancellation. `DM-GL16` mitigates this with $d = 7$, $R_F = 8$, hardened $R_P = 26$ ($+4$ partial rounds), and Davies-Meyer feed-forward on `compress3`/`compress16_u32`.
2. **Slipway (`ePrint 2026/1579`, Vitto — Finite Subspace Trails):** Exploits structured subspace trails through partial-round linear layers. `DM-GL16`'s pairwise-distinct `DIAG_16` eliminates repeated-eigenvalue trails in $\hat{M}_I$, `apply_me` pre-whitening + $R_F/2 = 4$ full rounds block input/output skipping, and $R_P = 26$ adds wide-state safety margin.
3. **Skipping Class (`ePrint 2026/306`, Merz–Rodríguez García — Weak Matrices & Operation Modes):** Exploits defective/non-invertible matrices in Poseidon2(b) and overwrite-mode sponges with predictable capacity. `DM-GL16` uses verified-invertible `M_E`/`M_I` (`self_test`), strictly **additive** sponge absorption (never overwrite mode), `>= 320`-bit capacities (`448 b` in `Gl16Transcript`), and Davies-Meyer compression for Merkle nodes and guest hashing.
4. **`CVE-2026-32129` (`soroban-poseidon` variable-length zero-fill collision):**
   - **No live vulnerability in `bch-reccpu`:** `hash_leaf*` binds exact `F(len)` in capacity lane `state[12]`; all other sponges (`boot`, `cont_state`, `io_hash`, `Gl16Transcript` callers) have strictly fixed lengths.
   - **Latent footguns in `dm_gl16.rs`:**
     - `Gl16Transcript::absorb(&[x])` + `squeeze_f()` produces the **exact same state** as `absorb(&[x, F::ZERO])` + `squeeze_f()` (`dm_gl16.rs:1485–1545`) if ever called variable-length without framing. *(Fixed: `absorb(&[])` now returns early as a strict no-op so empty slices in `Squeeze(q)` cannot reset to `Squeeze(0)` without permuting; covered by `test_gl16_transcript_empty_absorb_is_noop`.)*
     - `hash_leaf`, `hash_leaf_r9`, and `hash_leaf_r8` use identical capacity initialization `[DOMAIN_LEAF, F(len), 0, 0, 0]`, so they collide identically for any input with `len <= 8`.
     - `compute_io_hash_gl16` (`l1_plonk_l0a.rs:48–64`) leaves `st[11..16] == 0` and places `DOMAIN_IO_PUB` in rate lane `st[0]` instead of capacity lane `st[11]`.
5. **Ethereum Foundation Aug–Dec 2026 Poseidon L1 Pivot Context:** In Aug 2026 (with Poseidon Cryptanalysis Initiative Phase 2 concluding Dec 2026), EF stepped away from Poseidon for Ethereum L1 in favor of SHA-2 / BLAKE via binary-field hash-friendly SNARKs (Binius / Flock). **`bch-reccpu` already isolates L1 settlement on pure SHA-256:** both on-chain outer WHIR verifiers (`L1_PLONK_32K` / `L1_PLONK_64K`) and Stage 4 `RollupVault` (exit Merkle tree, `ProofTicket` digest, `CTX`) use **100% standard `OP_SHA256`**. Only inner recursion (`L0B`, `IVC_PLONK_128K`) and `rollup_bridge.rs`'s L2 account-root precompile (`SYSCALL_POSEIDON2_COMPRESS`) rely on `DM-GL16`.

---

## 4. Prioritized Hardening Recommendations

1. **[Done — `dm_gl16.rs`] Guard `Gl16Transcript::absorb(&[])`:** Fixed with an early return on empty slices + doc-comment on fixed-length framing (`CVE-2026-32129`) + `test_gl16_transcript_empty_absorb_is_noop`.
2. **[Next protocol revision — `dm_gl16.rs`, `l1_plonk_l0a.rs`] Domain-separate sponge rates & capacity:** Encode the rate in `state[13] = F(rate as u64)` for `hash_leaf` (`11`), `hash_leaf_r9` (`9`), `hash_leaf_r8` (`8`), and move `DOMAIN_IO_PUB` into capacity lane `state[11]` in `compute_io_hash_gl16` (note: changes `RT_PRE` / `io_hash_gl16`, so batch with any next circuit revision).
3. **[Stage 5 ZK v2 — `inner_rv32im.rs`, `gkr4_logup.rs`] Close ZOOK (`ePrint 2026/391`) modularity gaps:** Move B1 companion bit from LSB `X_0` to MSB `X_{18}` (or add ZOOK codeword-level randomizer) so Tree 0 queries do not cancel B1, and extend Libra §4.3 child masking to GKR4 Layer 7 (`k = layers`) to enable a clean algebraic HVZK simulator proof.
4. **[Long-term post-2027 L1 roadmap — `dm_gl16.rs`, `rollup_bridge.rs`] Poseidon2 contingency:** Track ongoing Poseidon2 cryptanalysis; keep `R_P` bumpable (e.g., `R_P = 30`) or evaluate SHA-256 / BLAKE3 for guest L2 state roots (`rollup_bridge.rs`) if wide-state Poseidon2 security margins narrow further.
