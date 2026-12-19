# `BCH-RecCPU` Locked ISA, 64-Column AIR & CashVM Specification

> **Status:** LOCKED (verified by [gate0-air.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/bch-reccpu/onchain/gate0-air.mjs))
> **Reference JS AIR:** [reccpu_air_spec.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/bch-reccpu/onchain/lib/reccpu_air_spec.mjs)
> **CashVM Evaluator:** [reccpu_air_cashvm.mjs](file:///home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/bch-reccpu/onchain/lib/reccpu_air_cashvm.mjs)

---

## 1. Field, Extension & Hardened `DM-GL16` Poseidon2

- **Base field:** Goldilocks $\mathbb{F}_p$, $p = 2^{64} - 2^{32} + 1 = \texttt{0xffffffff00000001}$ (`18446744069414584321`).
- **Cubic extension:** $\mathbb{F}_{p^3} = \mathbb{F}_p[X] / (X^3 - 7)$. Elements encoded as 24 B little-endian `[a0: u64le, a1: u64le, a2: u64le]`.
- **EF multiplication** (`e3MulEF`): $(a_0 + a_1 X + a_2 X^2)(b_0 + b_1 X + b_2 X^2) \bmod (X^3 - 7)$.
- **Hash permutation (`DM-GL16`):**
  - Width $T = 16$, Rate $R = 11$, Capacity $C = 5$.
  - Rounds: $R_F = 8$ ($4$ initial + $4$ final full rounds) and **$R_P = 26$** hardened internal partial rounds.
  - S-box: $S(x) = x^7$.
  - **Round constants (`RC_INIT[4][16]`, `RC_INT[26]`, `RC_FINAL[4][16]`):** Rejection-sampled `< P` from `u64le(SHA256("rec3-dm-gl16-rc-v1" || u32le(idx))[0..8])` for `idx = 0, 1, ...` (`154` total constants: `64` init, `26` internal, `64` final).
  - **External matrix $M_E$:** $M_E = (I_4 + J_4) \otimes M_4$, where $M_4 = \mathrm{circ}(2, 3, 1, 1)$ applied to 4-lane groups `[4g..4g+3]` then adding column sums $s_j = \sum_{g=0}^3 m_{4g+j}$.
    - **Exact inverse:** $M_E^{-1} = \mathrm{INV\_175} \cdot ((5 I_4 - J_4) \otimes \mathrm{circ}(-4, 3, -11, 17))$, with $\mathrm{INV\_175} = 175^{-1} \bmod p$.
  - **Internal matrix $M_I$:** $M_I(x)_i = \mathrm{DIAG\_16}[i] \cdot x_i + \sum_{j=0}^{15} x_j$, where:
    $$\mathrm{DIAG\_16} = [p - 2,\; 1,\; 2,\; 4,\; 8,\; 16,\; 32,\; 64,\; 128,\; 256,\; 512,\; 1024,\; 2048,\; 4096,\; 8192,\; 16384].$$
    - **Exact Sherman-Morrison inverse:** Given $y = M_I(x)$,
      $$s_{\mathrm{sm}} = \mathrm{INV\_40959} \cdot \Big(\sum_{j=1}^{15} 2^{15-j} y_j - 8192\, y_0\Big), \quad u_0 = \mathrm{INV\_2} \cdot (s_{\mathrm{sm}} - y_0),$$
      where $\mathrm{INV\_40959} = 40959^{-1} \bmod p$, $\mathrm{INV\_2} = (p+1)/2$, and $y_i - s_{\mathrm{sm}} = 2^{i-1} x_i$ for $i = 1..15$.
  - **Permutation order (`dmGl16Permute`):** `st = M_E(input)` $\to$ `4` init full rounds (`+RC_INIT`, `x^7`, `M_E`) $\to$ `26` partial rounds (`st[0] = (st[0]+RC_INT[r])^7`, `M_I`) $\to$ `4` final full rounds (`+RC_FINAL`, `x^7`, `M_E`).
  - **Domain tags:**
    - `DOMAIN_ROM = 0x524543435055524f` (`"RECCPURO"`)
    - `DOMAIN_NODE_3 = 0x524543334e4f4433` (`"REC3NOD3"`)
  - **3-ary Davies-Meyer compression (`compress3(c0[5], c1[5], c2[5])`):**
    $x = [c_0[0..4], c_1[0..4], c_2[0..4], \texttt{DOMAIN\_NODE\_3}]$, $\mathrm{out}[j] = \mathrm{dmGl16Permute}(x)[j] + x[j]$ for $j = 0..4$.
  - **ROM commitment (`computeRomHash(romWords)`):**
    Initialize `st = [0; 16]` with `st[11] = DOMAIN_ROM`. For `blk = 0..127` (`BOOT_BLOCKS = 128`), add-into-rate `st[j] += romWords[blk*11 + j]` (`j = 0..10`, padded with `packInstr(NOP)`), then `st = dmGl16Permute(st)`. Output `romHash = st[0..5]`.

---

## 2. Trace Geometry & Analytic Row Windows

- **Shape:** `N_COLS = 64`, `N_NEXT = 32` (shifted columns `0..31`), `DEG_ZC = 9` ($\Delta^{10}_b \equiv 0$ on all $L$ hypercube variables).
- **Default size:** `DEFAULT_LOG_ROWS = 15` ($N = 32{,}768$ rows; supports any $L \ge 12$, e.g. $L = 12$ toy, $L = 15$ L0a/L1/IVC, $L = 16$ 65,536).
- **Hypercube indexing:** Row index $\mathrm{clk} = \sum_{b=0}^{L-1} 2^b r_b$ (LSB `r_0` first).
- **Analytic window indicators** (from `r_zc[0..L-1]`):
  - `lo10_0` $= \prod_{b=0}^9 (1 - r_b)$, `hi12_0` $= \prod_{b=12}^{L-1} (1 - r_b)$ (`1` if $L = 12$), `r11Hi0` $= r_{11} \cdot \mathrm{hi12\_0}$.
  - **`isTbl`** $= (1 - r_{11}) \cdot \mathrm{hi12\_0}$ — rows `0..2047` (`2,048` rows): RAM init/final (`2,048` EF slots) + full `4,096` `T_U12` lookup supply (`F0 = clk`, `F3 = clk + 2048`).
  - **`isBootWin`** $= (1 - r_{10}) \cdot r_{11} \cdot \mathrm{hi12\_0}$ — rows `2048..3071` (`1,024` rows): **`128` blocks $\times$ `8` rows** (`ROM_EMIT4`), hashing **`N_ROM = 1,408`** instructions (`PC = 1..1408`):
    - `sub = r & 7 = 0` (`bootA = isBootCpu * (1 - r1) * (1 - r0)`): emits 4 ROM LogUp entries `PC = 11*blk + 1..4` via Fracs `0..3`, absorbs `w0..w3` into `S[0..3]`.
    - `sub = 1` (`bootB = isBootCpu * (1 - r1) * r0`): emits 4 ROM LogUp entries `PC = 11*blk + 5..8` via Fracs `0..3`, absorbs `w0..w3` into `S[4..7]`.
    - `sub = 2` (`bootP = isBootCpu * r1`): emits 3 ROM LogUp entries `PC = 11*blk + 9..11` via Fracs `0..2` (`M3 = 0`), absorbs `w0..w2` into `S[8..10]`, and runs `S_next = M_E(S_abs)` entering `perm_step_next = 1, is_full2_next = 1`.
    - `sub = 3, 4` (`is_full2`), `sub = 5` (`is_part`), `sub = 6, 7` (`is_full2`): 5 nonlinear `DM-GL16` permutation rows.
  - **`isExecWin`** $= (1 - \mathrm{hi12\_0}) + r_{10} \cdot r_{11} \cdot \mathrm{hi12\_0}$ — rows `3072..N-1`: VLIW execution ending with `HALT` (`PC = 0`) padded through row `N - 1` (cyclic wrap from `N - 1` to row `0` is unconstrained on `isTbl` rows? Note `isExecWin = 1` on row `N - 1`, so `HALT` on row `N - 1` requires `nxt` = row `0` to match `HALT`'s preserved state — specifically `PC = 0`, `PERM_STEP = IS_FULL2 = IS_PART = 0`, and `R0..R7, IDX, LC, PTR0, PTR1` equal to row `0`'s values! See `buildToyTrace` in `reccpu_air_spec.mjs`).
  - **`eqBootStart`** $= \mathrm{lo10\_0} \cdot \mathrm{isBootWin}$ (row `2048`), **`eqExecStart`** $= \mathrm{lo10\_0} \cdot r_{10} \cdot r_{11} \cdot \mathrm{hi12\_0}$ (row `3072`).

---

## 3. 64-Column Layout (`N_COLS = 64`, `N_NEXT = 32`)

### Shifted Columns `0..31` (appear in both `col` and `nxt`)

| Col(s) | Name | Role |
|---:|---|---|
| `0..2` | `R0[0..2]` | EF accumulator / `DM-GL16` state `S[0..2]` |
| `3..5` | `R1[0..2]` | EF operand / `LOAD(rb0=0)` dest / `S[3..5]` |
| `6..8` | `R2[0..2]` | EF operand / `LOAD(rb0=1)` dest / `S[6..8]` |
| `9..11` | `R3[0..2]` | EF operand (`BF_STEP` twiddle, scaled by ROM `IMM`) / `S[9..11]` |
| `12..14` | `R4[0..2]` | EF operand / `S[12..14]` |
| `15` | `IDX` | `PUB_CONSUME` cursor / `S[15]` (`DM-GL16` lane 15) |
| `16` | `PC` | Program counter (`1..1408`, `0` = `HALT`) |
| `17` | `PERM_STEP` | `0` on `is_cpu`, `1, 2, 4, 5` on `is_full2`, `3` on `is_part` |
| `18` | `IS_FULL2` | Mode bit: 2 full rounds of `DM-GL16` |
| `19` | `IS_PART` | Mode bit: all 26 partial rounds of `DM-GL16` |
| `20..22` | `R5[0..2]` | Persistent EF reg (`ROT_6`, `DM_ABSORB`, `MERKLE3_STEP` saved `x[0..2]`) |
| `23..25` | `R6[0..2]` | Persistent EF reg (`R6[0..1]` = `MERKLE3_STEP` saved `x[3..4]`) |
| `26..28` | `R7[0..2]` | Persistent EF reg (`ROT_6`, `DM_ABSORB`, `MERKLE3_STEP` fused powering: `R7[0] = y_base_inv`, `R7[1] = w_cur`, `R7[2]` preserved) |
| `29` | `LOOP_CNT` | `LOOP_DEC` counter |
| `30` | `PTR0` | RAM pointer 0 / `MERKLE3_STEP` bottom-up leaf index accumulator |
| `31` | `PTR1` | RAM pointer 1 / `MERKLE3_STEP` radix-3 weight ($3^k$) |

### Unshifted Scratch Columns `32..56` (mode-multiplexed)

- **`is_full2` (`col[18] = 1`):** `cols[32..47]` = intermediate post-S-box `T[0..15]`; `cols[48..51]` = 1-hot step selectors `f0..f3` (`PERM_STEP = 1, 2, 4, 5`).
- **`is_part` (`col[19] = 1`):** `cols[32..56]` = 25 intermediate S-box outputs `y[0..24]` (the 26th output is recovered analytically as `u0` via Sherman-Morrison `M_I^{-1}(S_next)`).
- **`is_cpu` (`col[18] = col[19] = 0`):**

| Col | Name | Role on `isExec` / `isBootCpu` / `isTbl` |
|---:|---|---|
| `32` | `S0` | Sub-opcode bit 0 |
| `33` | `S1` | Sub-opcode bit 1 |
| `34` | `RB0` | Register / mode bit 0 (`LOAD` R1/R2, `EQ_STEP`, `SET_R0`/`ADV_EF`, `DM_ABSORB`/`DM_ABSORB_ADV`, `SET_SCALAR`) |
| `35` | `RB1` / `F3_V0` | **Dual role:** `RB1` on `isExec` (`DM_ABSORB` fused `PERM_START`, `SET_SCALAR`, `ASSERT_ZERO`); `w3` (4th ROM word) on `bootA`/`bootB`; forced `0` on `isTbl + execMem + opRange` |
| `36` | `TAG12` | LogUp tag for Fracs 1 & 2: `1` (`TAG_ROM`) on `isBootCpu`; `2 - (M1 + M2)` on `isTbl + isExec` (`2` RAM, `3` PUB, `4` U12) |
| `37` | `MEM_LD` | Parallel VLIW RAM load flag |
| `38` | `MEM_ST` | Parallel VLIW RAM store flag (`MEM_LD * MEM_ST == 0`) |
| `39` | `USE_PTR1` | `0` = `PTR0`, `1` = `PTR1` (also `ASSERT_EQ_PTR0` select when `ASSERT_ZERO`) |
| `40` | `INC_PTR` | Auto-increment selected pointer on RAM op |
| `41` | `IMM` | Arbitrary $\mathbb{F}_p$ immediate (`BF_STEP` `rot_m`, `SET_R0`, `SET_SCALAR`, `LOOP_DEC`, RAM offset when not `BF_STEP`) |
| `42..46` | `F1_A, F1_V0..V2, F1_TS` | Frac 1 tuple (RAM read / `PUB_CONSUME` / `RANGE_36` `l0` / `boot` `w1` / `MERKLE3_STEP` `sib0[0..4]` / `DM_ABSORB_ADV` `adv[0..4]` / `LOOP_DEC` `invLc, lcZero`) |
| `47..51` | `F2_A, F2_V0..V2, F2_TS` | Frac 2 tuple (RAM write / `RANGE_36` `l1` / `boot` `w2` / `MERKLE3_STEP` `sib1[0..4]` / `DM_ABSORB_ADV` `adv[5..8]` in `47..50`) |
| `52` | `F3_A` | Frac 3 key (`T_U12` supply `clk+2048` / `dt` low 12 bits / `RANGE_36` `l2` / `boot` `PC+3`) |
| `53` | `INSTR_PACK` | Packed instruction word (`F0` value on `isExec` and `boot` `w0`; `0` on `isTbl`) |
| `54..56` | `DT_B0..DT_B2` | 3 high bits of RAM timestamp delta `dt` (`15`-bit `dt < 32,768`); `DT_B0, DT_B1` = `MERKLE3_STEP` trit `(t0, t1)` with `t0 * t1 == 0` |

### Persistent Columns `57..63` (never overwritten by `is_full2` / `is_part`)

| Col | Name | Role |
|---:|---|---|
| `57..60` | `M0..M3` | Signed LogUp multiplicities for Fracs `0..3` (`0` on `nonCpu`; `M3 = 0` on `bootP`) |
| `61..63` | `C_ALU, C_BF, C_DM` | 1-hot instruction class flags (`C_SYS = isExec - (C_ALU + C_BF + C_DM)`) |

---

## 4. Instruction Set Architecture & `packInstr`

### Bit-Packing Formula (`packInstr`)
```
INSTR_PACK = cAlu + 2*cBf + 4*cDm + 8*s0 + 16*s1 + 32*rb0 + 64*rb1
           + 128*memLd + 256*memSt + 512*usePtr1 + 1024*incPtr + 2048*imm   (mod P)
```
Where `cls = 0` sets `cAlu=1`, `cls = 1` sets `cBf=1`, `cls = 2` sets `cDm=1`, `cls = 3` sets `cAlu=cBf=cDm=0` (`cSys=1`), and `reg = rb0 + 2*rb1`.

### 16-Opcode Table

| `cls` | `(s0,s1)` | Mnemonic | Semantics & VLIW Rules |
|---:|---|---|---|
| `0` | `(0,0)` | `MAC` | `R0 += R1 * R2` (VLIW `LOAD`/`STORE` allowed) |
| `0` | `(1,0)` | `ADD` | `R0 = R1 + R2` (VLIW `LOAD`/`STORE` allowed) |
| `0` | `(0,1)` | `SUB` | `R0 = R1 - R2` (VLIW `LOAD`/`STORE` allowed) |
| `0` | `(1,1)` | `MUL` | `R0 = R1 * R2` (VLIW `LOAD`/`STORE` allowed) |
| `1` | `(0,0)` | `NOP` / `EQ_STEP` / `ASSERT` | `(rb0,rb1) = (0,0)`: `NOP` (`R0` preserved, VLIW `LOAD R1`/`STORE` allowed). **`(rb0,rb1) = (1,0)` (`EQ_STEP`)**: 1-cycle Goldilocks³ `R0_next = R0 * (1 - R1 - R2 + 2*R1*R2)` (VLIW `LOAD R2`/`STORE` allowed — pipelines 2-cycle/var `eq(a,b)` loops with `NOP \|\| LOAD R1`!). **`(rb0,rb1) = (0,1)`**: `ASSERT_ZERO` (`usePtr1=0`: `R0 == (0,0,0)`) or `ASSERT_EQ_PTR0` (`usePtr1=1`: `R0 == (PTR0,0,0)`, no RAM). **Note:** `rb1` MUST be `0` on all other `cls=1` ops (`BF_STEP`, `ROT_6`, `SET_R0`/`ADV_EF`) and `(1,1)` is reserved! |
| `1` | `(1,0)` | `BF_STEP` | `R0 = (R1 + R2) + (R3 * IMM) * (R1 - R2)` (VLIW `LOAD`/`STORE` allowed; RAM address is `ptr` with offset `0`, freeing `IMM` for constant `rot_m`!) |
| `1` | `(0,1)` | `ROT_6` | `(R0, R3, R4, R5, R6, R7) <- (R7, R0, R3, R4, R5, R6)` (no RAM) |
| `1` | `(1,1)` | `SET_R0` / `ADV_EF` | `rb0=0`: `R0 <- (imm, 0, 0)` (VLIW `LOAD R1`/`STORE` allowed). **`rb0=1` (`ADV_EF`)**: `R0_next` unconstrained witness EF (VLIW `LOAD R2`/`STORE` allowed) |
| `2` | `(0,0)` | `PERM_START` | `S_next = M_E(S)`, enter `perm_step=1, is_full2=1` (no RAM, 6 rows total) |
| `2` | `(1,0)` | `DM_ABSORB` / `DM_ABSORB_ADV` | Let `absD[0..8]` = `R5..R7` (`cols[20..28]`) when `rb0=0`, or 9 base-field advice values `cols[42..50]` (`F1_A..F2_V2`) when **`rb0=1` (`DM_ABSORB_ADV`)**; `S_abs[0..8] = S[0..8] + absD[0..8]`, `S_abs[9..15] = S[9..15]`. When `rb1=0`: `S_next = S_abs`, stay in `is_cpu` (also performs final Davies-Meyer feedforward `S[0..4] += R5_R6[0..4]` when `rb0=rb1=0`!). When **`rb1=1` (fused `PERM_START`)**: `S_next = M_E(S_abs)`, immediately enter `perm_step=1, is_full2=1` (6 rows total, reuses `anyPerm` `M_E^{-1}`) (no RAM) |
| `2` | `(0,1)` | `MERKLE3_STEP` | Fused 6-row/level 3-ary DM Merkle step (ZERO extra witness cols!): reads `sib0[5]` (`cols[42..46]`), `sib1[5]` (`cols[47..51]`), trit `(t0, t1) = (DT_B0, DT_B1)` with `t0*t1 = 0`; `cur[j] = S[j] + R5_R6[j]` (`j=0..4`); muxes `(cur, sib0, sib1)` by `t = t0 + 2*t1 ∈ {0,1,2}` into `x[0..14] \|\| DOMAIN_NODE_3`; saves `x[0..4]` into `R5_next, R6_next[0..1]`; **fused radix-3 `y_base_inv` powering in `R7`**: `R7_next[0] = R7[0] * ((1 - t0 - t1) + t0*R7[1] + t1*R7[1]^2)`, `R7_next[1] = R7[1]^3`, `R7_next[2] = R7[2]` (init `R7 = (1, w_H^{-1}, *)` -> after `d3` levels `R7[0] == w_H^{-leafIdx}`!); `ptr0_next = ptr0 + (t0+2*t1)*ptr1`, `ptr1_next = 3*ptr1`; `S_next = M_E(x)` entering `perm_step=1, is_full2=1` (no RAM) |
| `2` | `(1,1)` | `SET_SCALAR` | `(rb0, rb1)`: `00 -> IDX`, `10 -> LOOP_CNT`, `01 -> PTR0`, `11 -> PTR1` `<- imm` (no RAM) |
| `3` | `(0,0)` | `RANGE_36` | `R0[0] = F1_A + 2^12*F2_A + 2^24*F3_A` via 3x `T_U12` lookups (no RAM) |
| `3` | `(1,0)` | `PUB_CONSUME` | Emits `(TAG_PUB, IDX, R0[0])`, `IDX++` (no RAM) |
| `3` | `(0,1)` | `LOOP_DEC` | If `LC == 0` then `PC++` else `LC--, PC = imm` (no RAM; advice `F1_V0 = invLc`, `F1_V1 = lcZero`) |
| `3` | `(1,1)` | `HALT` | Hardcoded `PC == 0`, freezes state (`M0 = 0`, no RAM) |

**VLIW RAM rules:** `MEM_LD` and `MEM_ST` are mutually exclusive (`MEM_LD * MEM_ST = 0`) and disallowed (`isMem = 0`) on `C_DM`, `C_SYS`, and `ROT_6`. When `MEM_LD = 1`, `rb0 = 0` loads into `R1`, `rb0 = 1` loads into `R2`. When `MEM_ST = 1`, `R0` is stored. Address is `(usePtr1 ? PTR1 : PTR0) + (1 - opBf) * IMM` (where `opBf = C_BF * sub10`, so `BF_STEP` uses offset `0` with `INC_PTR`, freeing `IMM` for `rot_m`!), timestamp check `clk - F1_TS = F3_A + 2^12*DT_B0 + 2^13*DT_B1 + 2^14*DT_B2` (`F2_TS = clk + 1`). Note `F3_V0 = RB1` is forced `0` on `execMem` and `opRange`, so `ASSERT_ZERO` (`rb1=1`) cannot be paired with RAM ops.

---

## 5. 4-Fraction GKR-LogUp Bus

- **Tags:** `TAG_ROM = 1`, `TAG_RAM = 2`, `TAG_PUB = 3`, `TAG_U12 = 4`.
- **Denominators** (strictly degree 1 in `(r_zc, col)`):
  - $d_0 = \beta - (1 + 3\cdot \mathrm{isTbl} + \gamma\cdot \mathrm{PC} + \gamma^2\cdot \mathrm{INSTR\_PACK})$
  - $d_1 = \beta - (\mathrm{TAG12} + \gamma\cdot \mathrm{F1\_A} + \gamma^2\cdot \mathrm{F1\_V0} + \gamma^3\cdot \mathrm{F1\_V1} + \gamma^4\cdot \mathrm{F1\_V2} + \gamma^5\cdot \mathrm{F1\_TS})$
  - $d_2 = \beta - (\mathrm{TAG12} + \gamma\cdot \mathrm{F2\_A} + \gamma^2\cdot \mathrm{F2\_V0} + \gamma^3\cdot \mathrm{F2\_V1} + \gamma^4\cdot \mathrm{F2\_V2} + \gamma^5\cdot \mathrm{F2\_TS})$
  - $d_3 = \beta - ((4 - 3\cdot \mathrm{isBootWin}) + \gamma\cdot \mathrm{F3\_A} + \gamma^2\cdot \mathrm{F3\_V0})$
- **Combined 4-fraction leaf** (degree 4 in `(r_zc, col)`, degree 5 with `eq(r_leaf, r_zc)`):
  $$d_{01} = d_0 d_1, \quad d_{23} = d_2 d_3, \quad p_{01} = m_0 d_1 + m_1 d_0, \quad p_{23} = m_2 d_3 + m_3 d_2$$
  $$P = d_{23} p_{01} + d_{01} p_{23}, \quad Q = d_{01} d_{23}, \quad \mathrm{leafComb} = P + \lambda Q = d_{23}(p_{01} + \lambda d_{01}) + d_{01} p_{23}.$$
- **Bus balance:** $\sum_{r=0}^{N-1} \sum_{k=0}^3 \frac{m_k(r)}{d_k(r)} + \sum_{j} \frac{1}{\beta - (\texttt{TAG\_PUB} + \gamma\cdot j + \gamma^2\cdot \mathrm{pub}[j])} = 0$.
- **Multiplicity signs by window:**
  - `isTbl`: `M0` = `T_U12(clk)` multiplicity ($\ge 0$), `M1 = +1` (RAM init), `M2 = -1` (RAM final), `M3` = `T_U12(clk+2048)` multiplicity ($\ge 0$).
  - `bootA` / `bootB`: `M0..M3` = ROM instruction fetch multiplicities ($\ge 0$).
  - `bootP`: `M0..M2` = ROM fetch multiplicities ($\ge 0$), `M3 = 0`.
  - `isExec`: `M0 = -(1 - opHalt)`, `M1 = -(execMem + opRange + opPub)`, `M2 = execMem - opRange`, `M3 = -(execMem + opRange)`.
  - `nonCpu`: `M0 = M1 = M2 = M3 = 0`.

---

## 6. Exact Ordered List of All `235` AIR Constraints

Forward Horner batching: `acc = 0`; for `i = 0..234`: `acc = acc * alphaAir + c[i]`.

- **Group 1 — Global Mode & Class Flags (`10` constraints: `0..9`):**
  - `0..1`: `isFull2*(isFull2-1)`, `isPart*(isPart-1)`
  - `2..4`: `isFull2*isPart`, `isCpu*PERM_STEP`, `isTbl*nonCpu`
  - `5..8`: `c*(c-1)` for `c in [C_ALU, C_BF, C_DM, cSum]`
  - `9`: `(1 - isExec) * cSum`
- **Group 2 — `DM-GL16` Full-Round Mode (`41` constraints: `10..50`, all $\times \mathrm{isFull2}$):**
  - `10..13`: `f_k*(f_k-1)` for `k=0..3` (`cols[48..51]`)
  - `14`: `f0 + f1 + f2 + f3 - 1`
  - `15`: `PERM_STEP - (f0 + 2*f1 + 4*f2 + 5*f3)`
  - `16`: `nxt[PERM_STEP] - (2*f0 + 3*f1 + 5*f2)`
  - `17..18`: `nxt[IS_FULL2] - (f0 + f2)`, `nxt[IS_PART] - f1`
  - `19..50` (interleaved `i = 0..15`): `S(S[i] + rcA_i) - T[i]`, `S(M_E(T)[i] + rcB_i) - M_E^{-1}(S_next)[i]`
- **Group 2b — Merged `anyPerm` (`bootP + opPerm + opM3 + opAbsPerm`) (`19` constraints: `51..69`):**
  - `51..66` (`i = 0..15`): `anyPerm*(S[i] - M_E^{-1}(S_next)[i]) + opM3*(m3X[i] - S[i]) + (opAbsPerm*absD[i] if i<=8) + (bootP*w_{i-8} if 8<=i<=10)`, where `opAbsPerm = opAbsorb*RB1` and `absD[i] = R5..R7[i] + RB0*(cols[42+i] - R5..R7[i])`
  - `67..69`: `anyPerm*(nxt[PERM_STEP]-1)`, `anyPerm*(nxt[IS_FULL2]-1)`, `anyPerm*nxt[IS_PART]`
- **Group 3 — `DM-GL16` Partial-Round Mode (`45` constraints: `70..114`, all $\times \mathrm{isPart}$):**
  - `70..73`: `PERM_STEP - 3`, `nxt[PERM_STEP] - 4`, `nxt[IS_FULL2] - 1`, `nxt[IS_PART]`
  - `74..98` (`k = 0..24`): `S(st_k[0] + RC_INT[k]) - y[k]` (updating `st[0] = y[k]; st = M_I(st)`)
  - `99`: `S(st_25[0] + RC_INT[25]) - u0`
  - `100..114` (`i = 1..15`): `nxt[i] - sSm - 2^{i-1}*st_25[i]`
- **Group 4 — Table Window (`0..2047`) & Boot Start (`2048`) (`24` constraints: `115..138`):**
  - `115..121` ($\times \mathrm{isTbl}$): `PC - clk`, `F1_A - clk`, `F2_A - F1_A`, `F3_A - (clk + 2048)`, `INSTR_PACK`, `M1 - 1`, `M2 + 1`
  - `122..138` ($\times \mathrm{eqBootStart}$): `S[0..10]`, `S[11] - DOMAIN_ROM`, `S[12..15]`, `nonCpu`
- **Group 5 — `ROM_EMIT4` Boot Window & Exec Start (`3072`) (`17` constraints: `139..155`):**
  - `139..142`: `nonCpu*M0`, `nonCpu*M1`, `nonCpu*M2`, `(nonCpu + bootP)*M3`
  - `143..147` ($\times \mathrm{isBootCpu}$): `8*PC - 11*clk - 21*r0 - 42*r1 + 22520`, `F1_A - PC - 1`, `F2_A - PC - 2`, `F3_A - PC - 3`, `TAG12 - 1`
  - `148..155` ($\times \mathrm{eqExecStart}$): `S[0..4] - romHash[0..4]`, `nonCpu`, `PC - 1`, `LOOP_CNT`
- **Group 6 — Direct-VLIW Execution, `MERKLE3_STEP`, `ADV_EF`, `ASSERT_ZERO` & Transitions (`79` constraints: `156..234`):**
  - `156..166` ($\times \mathrm{isExec}$): `v*(v-1)` for `v in [S0, S1, RB0, RB1, MEM_LD, MEM_ST, USE_PTR1, INC_PTR, DT_B0, DT_B1, DT_B2]`
  - `167..168` ($\times \mathrm{isExec}$): `MEM_LD * MEM_ST`, `INSTR_PACK - packExp`
  - `169..172`: `(C_DM + C_SYS + opRot)*isMem`, `opM3*t0*t1`, `(isTbl + isExec)*(TAG12 + M1 + M2 - 2)`, `(isTbl + execMem + opRange)*F3_V0`
  - `173..176`: `isExec*M0 + (isExec - opHalt)`, `isExec*M1 + execMem + opRange + opPub`, `isExec*M2 - execMem + opRange`, `isExec*M3 + execMem + opRange`
  - `177..183`: `execMem*(F1_A - memAddr)` (`memAddr = ptrVal + (1 - opBf)*IMM`), `execMem*(F2_A - F1_A)`, `execMem*(F2_TS - (clk + 1))`, `execMem*(clk - F1_TS - dtRecon)`, and for `L=0..2`: `execMem*F2_V[L] - execLd*F1_V[L] - execSt*R0[L]`
  - `184..192`: Unified `R0[0..2]` (`(gateR0 - opAdv)*(nxt - R0) - (cAlu*dAlu + cBf*dBf + opAbsStay*absD[0..2] + bootA*w0..2)` with `gateR0 = isExec - opPerm - opM3 - opAbsPerm + bootAB`, `dBf` including `EQ_STEP` `sub00*RB0*(Peq - R0)` and `BF_STEP` `sub10*(R1+R2+Pbf(IMM) - R0)`), `R1[0..2]` (`gateR0*(nxt - R1) - wLdR1*(F1_V - R1) - opAbsStay*absD[3..5] - bootTerm`), `R2[0..2]` (`gateR0*(nxt - R2) - wLdR2*(F1_V - R2) - opAbsStay*absD[6..8] - bootTerm`)
  - `193..198`: Unified `R3[0..2]` (`gateR0*(nxt - R3) - opRot*(R0 - R3)`), `R4[0..2]` (`gateR0*(nxt - R4) - opRot*(R3 - R4)`)
  - `199..207`: Unified `R5[0..2], R6[0..2], R7[0..2]` (`(1 - isTbl)*(nxt - cur) - opRot*(prev - cur) - opM3*(m3X[0..4] - cur)` for `R5, R6[0..1]`; `- opM3*(R7[0]*fac - R7[0])` for `R7[0]`, `- opM3*(R7[1]^3 - R7[1])` for `R7[1]`, preserved for `R6[2], R7[2]`)
  - `208..210`: `ASSERT_ZERO` / `ASSERT_EQ_PTR0` (`opAssertZ = C_BF * RB1`): `opAssertZ*(R0[0] - USE_PTR1*PTR0)`, `opAssertZ*R0[1]`, `opAssertZ*R0[2]`
  - `211..215`: `gTRP*F1_V0 - opPub*R0[0]`, `gTRPB*(F1_V1, F1_V2, F1_TS)`, `opPub*(F1_A - IDX)`
  - `216..220`: `opRange*(R0[0] - r36Recon)`, `opRange*F2_V0`, `(opRange + isBootCpu)*(F2_V1, F2_V2, F2_TS)`
  - `221..225` ($\times \mathrm{opLoop}$): `lcZero*(lcZero-1)`, `lcZero*LC`, `LC*invLc - (1-lcZero)`, `nxt[LC] - (1-lcZero)*(LC-1)`, `nxt[PC] - (lcZero*(PC+1) + (1-lcZero)*IMM)`
  - `226..228`: `gateR0 * nxt[PERM_STEP]`, `gateR0 * nxt[IS_FULL2]`, `gateR0 * nxt[IS_PART]`
  - `229..234`: `opHalt*PC`, `(isExecWin - opLoop)*(nxt[PC] - PC) - (isExec - opLoop - opHalt)`, `IDX` transition, `LOOP_CNT` transition, `PTR0` transition (`+ execInc*(1-usePtr1) + wSc01*(imm-PTR0) + opM3*(t0+2*t1)*PTR1`), `PTR1` transition (`+ execInc*usePtr1 + wSc11*(imm-PTR1) + opM3*2*PTR1`).

---

## 7. CashVM `IN 3` ABI & Verified Benchmark (`LOG_ROWS = 15`)

- **Calling convention (`entryId = 98`):**
  - Stack in: `[r_zc (24*L B), r_leaf (24*L B), col (1536 B), nxt (768 B), chals (96 B)]` where `chals = alphaAir || gamma || beta || lam`.
  - Stack out: `[airV_24B || leafEqComb_24B]` (48 B, where `leafEqComb = eq(r_leaf, r_zc) * (P + lam * Q)`).
- **Measured Gate 0 / BCH-2026 `bchStdPatched` & `bchConsPatched` results (with all 4 micro-ISA upgrades):**
  - `IN 0 coreDefs` (generic Goldilocks³ kernels): **`2,741 B`**
  - `blob_reccpu_air` (raw / compacted via `compact_v2.mjs`): **`6,955 B` / `6,759 B`** (`<= 7,050 B`; **`6,706 B`** on shared hierarchical `CODE_CORE`!)
  - `IN 3` locking (std P2S): **`73 B`** (`<= 201 B`)
  - `IN 3` unlocking total (standalone `gate0-air.mjs`): **`9,896 B`** (`<= 9,950 B`)
  - `IN 3` opCost (`bchStdPatched` & `bchConsPatched`): **`6,792,051 / 7,949,600` (`85.44%`)** (`< 89%`)
  - Full outer `M0 = 21` transactions (`test-kernels-m21.mjs`): **10-input `97,306 B`** (`IN 3 = 9,787 B`, `91.75%` ops, `maxOpPct = 94.15%`) & **11-input `98,003 B`** (`IN 3 = 9,787 B`, `91.76%` ops, `maxOpPct = 94.72%`), both PASS `verifyTx` on `bchStdPatched` & `bchConsPatched` (`0 B` dummy padding)!
  - Exactness: `235` constraints (`+0`), `Δ^10 == 0` on 15/15 vars (`DEG_ZC = 9`, max new primitive AIR degree `<= 7`), `26/26` mutations rejected, `5/5` random EF points + `ALL (P-1 / 0 / 1)` worst-case stress tests (`L = 15`) bit-exact.
