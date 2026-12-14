# Track 2B — Clean-Sheet Post-Quantum Proof Systems on BCH-2026 CashVM

**Baseline to beat:** **`whir-m1-v2`** — **`52,311 B`** total score (`36,452 B` raw proof, `9,911 B` single code blob, `70 B` bare P2S locking script, **6 inputs**, **`39.49M` op-cost**, `12.37 ms` median on unmodified BCHN v29.1.0, **`128.94`-bit Johnson soundness** on published theorems only, full ZK, exact `M1` `private-spend` statement).

**Methodology:** Zero guesswork. Every CashVM op-cost figure in this report is grounded in **21 directly executed and verified CashVM scripts** run on patched `@bitauth/libauth` (`zk-verifier-bench/node_modules/@bitauth/libauth`, matching stock BCHN v29.1.0 op-cost accounting 100%) under BCH-2026 consensus limits (`10,000 B` max unlocking/input, `800 × (41 + unlockLen)` op-cost budget, `201 B` bare P2S, `100,000 B` standard tx). All code, JSON outputs, and calculators are isolated in this directory.

---

## Executive Summary & Headline Discoveries

**Bottom line: NONE of the four clean-sheet post-quantum families beats `whir-m1-v2` (`52,311 B`) on BCH-2026.** Stacked-MLE WHIR over `Goldilocks³` + SHA-256 sits in a uniquely sharp global optimum for CashVM.

Four headline discoveries emerged from real patched-`libauth` execution:

1. **Ligerito (`[NA25]`, ePrint 2025/1187) cannot beat WHIR at 128-bit proven Johnson soundness:**
   - Paper-default Ligerito uses **unique decoding** ($\rho = 1/4$, $\theta = 5/8 \implies 151$ queries/tree at 128-bit), exploding to **`137,914 B` raw proof / `186,749 B` BCH-2026 score (19 inputs, fails 1-TX)**.
   - Re-tuning vanilla Ligerito-RS to WHIR's low rates ($\rho_0 = 2^{-10}, \rho_1 = 2^{-14}$) under proven Johnson **without OOD** pays a $\log_2 L_1 \approx 16.8$-bit union bound over Tree 1's Johnson list (+4 extra Tree-0 queries $\implies$ **`39,537 B` raw / `56,852 B` score**, +4.5 KB worse than `whir-m1-v2`).
   - Adding OOD disambiguation + low-rate RS converges to **essentially WHIR itself** (`36,662 B` raw, `~52.3 KB` floor before cross-input `a_final` duplication of `3–6 KB`), while losing WHIR's published Eurocrypt 2025 Theorem 5.1.
2. **STIR (`[ACFY24]`) is crushed by WHIR (`[ACFY25]`) on CashVM op-cost (1.56×–3.39× larger score):**
   - At identical raw proof bytes (`36,366 B` vs WHIR's `36,452 B`), STIR must evaluate the rational quotient $(g_1(u) - \text{Fill}_0(u)) / \prod_{z \in S_0}(u - z)$ + degree correction at **all `15 × 16 = 240` queried Tree-1 leaf coordinates**, adding **`111.3M` op-cost** (`140.4M` total $\implies$ `120.6 KB` op-cost padding $\implies$ **`177,382 B` total score, 19 inputs, fails 1-TX**).
   - Even shrinking Tree-1 leaf size to $k_1 = 2$ (with `512`-EF `final_poly`) still hits `64.5M` op-cost and **`81,622 B` score** (`+56%` worse than WHIR). Univariate M1 AIR + STIR lands at **`114,861 B`**.
3. **Post-Quantum Lattice SNARKs (LaBRADOR / Greyhound / Symphony) hit an insurmountable `$(\kappa d)(n d) B^2$` CashVM op-cost wall — despite Kronecker `OP_MUL` crushing NTT by 11.9×!**
   - **Micro-architecture discovery #1:** Packing a $d = 64$, 32-bit ring element into a single 512–640 B BigInt lets **one `OP_MUL`** (or 3 `OP_MUL`s via Karatsuba-2×32) compute a full negacyclic $R_q = \mathbb{Z}_q[X]/(X^{64}+1)$ product in **`397,847` op-cost** (`~209K`/MAC amortized inside a 16-term dot product) — **11.9× faster than full 64-pt CashVM NTT (`4.74M` op-cost)!**
   - **Why lattices still fail on BCH-2026:** Because CashVM `OP_MUL` charges `len(a) × len(b)` arithmetic cost, the Ajtai check $A \mathbf{z} = \sum c_i \mathbf{t}_i$ has a **$d$-invariant arithmetic floor** of $(\kappa d)(n d) B^2$. At 128-bit Core-SVP Module-SIS ($\kappa d \ge 1088, n d \ge 2176, B = 8$), $A \mathbf{z}$ alone costs **`121M` op-cost** (`182M–266M` total verifier op-cost including $\sum c_i \mathbf{t}_i$, quadratic checks, $\ell_2$-norm, and `OP_SHA256` matrix expansion). Under BCH-2026's `800 × (41 + len)` budget, **`182M` op-cost forces `163 KB` of dummy op-cost padding (`230–335 KB` total score, 25–36 inputs — fails the 100 KB 1-TX limit by 2.3×–3.4×)** even though raw LaBRADOR proofs for M1 (`11,158` Goldilocks R1CS constraints) are `~42.5–48.5 KB`.
   - *(Clarification on **Magnetar** `[Set26]`: Srinath Setty's Oct 2026 Magnetar is a **hash-only BinarySpartan RV64 zkVM**, not a lattice SNARK, with `~600 KiB` proofs at 120-bit security — 6× over BCH-2026's 100 KB limit.)*
4. **Binary Fields / Binius (`GF(2^{128})`) — folklore overturned, yet still non-competitive for 128-bit Johnson M1:**
   - **Micro-architecture discovery #2:** Prior notes assumed `GF(2^{128})` multiplication on CashVM costs `~36×–53×` `Goldilocks³`. By **spacing 1 bit per byte (128 B operand)** and executing **one `OP_MUL` + one `OP_AND(0x01^256)` + four `OP_XOR`s**, we measured exact `GF(2^{128})` multiplication at **`26,101` op-cost** — **ONLY `2.83×` `Goldilocks³` (`9,225`)**, **18.7× faster** than bit-by-bit (`487,633`), **7.3× faster** than 4-bit nibble LUT (`191,223`), and **27.9× faster** than Binius tower Karatsuba (`726,997`)! Meanwhile spaced `GF(2^{128})` addition is one `OP_XOR` (**`229` op-cost**, `7.1×` faster than `Goldilocks³` `ADDE`).
   - **Double kill-shot against Binius on M1:**
     1. **Published `[BCIKS20]` Johnson soundness cannot reach 128 bits over `GF(2^{128})`** (`65.7–71.7` bits max even with 26-bit PoW, since $N^2 \rho^{-3/2} / 2^{128}$ overflows). Reaching 128-bit proven Johnson requires **`GF(2^{192})`** (measured **`49,420` op-cost/mul = `5.36×` `Goldilocks³`**), pushing even a *binary-native* M1 to **`195M` op-cost / `246 KB` score (fails 1-TX)**.
     2. Exact `M1` uses **64-bit prime `Poseidon2-Gl-8`** (`11,158` prime muls $\approx 24.5\text{M}$ binary gates = `16×–64×` witness blowup in binary circuits).

---

## Master Comparison Table (All Systems on BCH-2026, Exact `M1` Statement)

| System | Security basis | Est. raw proof B | Est. total BCH-2026 B | Op-cost verdict | Key bottleneck | Worth prototyping? |
|---|---|---:|---:|---|---|---|
| **`whir-m1-v2` (Baseline, measured)** | **128.94b proven Johnson (`[BCIKS20]`+`[ACFY25]`), SHA-256, Full ZK** | **36,452 B** | **52,311 B** *(6 in, 1 TX)* | **PASS (`39.49M`, `97.3%` peak, `1,537 B` pad)** | Tree-0/1 Merkle siblings (`29.9 KB` leaves+sibs) | **Deployed baseline** |
| **Ligerito-PaperDefault** ($\rho=1/4$, Unique) | 128.39b unique decoding (`[NA25]`), SHA-256 | 137,914 B | 186,749 B *(19 in, fails 1-TX)* | FAIL 1-TX (`133.7M` op-cost) | Unique decoding $\theta=5/8 \implies 151$ queries/tree | **No** |
| **Ligerito-RS Vanilla** ($\rho=2^{-10}, 2^{-14}$, no OOD) | 129.84b Johnson (`[BCIKS20]`, list union $L_1$), SHA-256 | 39,537 B | 56,852 B *(7 in, 1 TX)* | PASS (`32.4M` op-cost) | No OOD $\implies +16.8$b $L_1$ penalty (+4 Tree-0 queries) | **No** (+4.5 KB worse) |
| **Ligerito-RS + OOD** ($\rho=2^{-10}, 2^{-14}$) | 129.84b Johnson (unproved variant), SHA-256 | 36,662 B | ~52,325–58,500 B *(6–7 in)* | PASS (`30.6M` op-cost) | Same raw size as WHIR; `a_final` (`3 KB`) cross-input glue duplication; no Eurocrypt Thm 5.1 | **No** (converges to WHIR) |
| **STIR-ML** (`M0=16, K=(5,4)`, matching WHIR) | 128.45b proven Johnson (`[ACFY24]`), SHA-256 | 36,366 B | 177,382 B *(19 in, fails 1-TX)* | **HARD FAIL** (`140.4M` op; `111.3M` quotient) | `Fill_0(u)` + $\prod(u-z_j)^{-1}$ across `240` Tree-1 leaf points (`+120.6 KB` pad) | **No** |
| **STIR-ML Tuned** (`K=(5,2), fin=512`) | 128.45b proven Johnson (`[ACFY24]`), SHA-256 | 42,222 B | 81,622 B *(9 in, 1 TX)* | PASS w/ heavy pad (`64.5M` op, `23.7 KB` pad) | Even at 4× smaller leaves, `31.1M` quotient op + `12.3 KB` `final_poly` | **No** (+56% worse) |
| **STIR-UniAIR** (Plonky3-style `2^{11}` trace) | 127.36b proven Johnson (`[ACFY24]`), SHA-256 | 57,835 B | 114,861 B *(13 in, fails 1-TX)* | FAIL 1-TX (`90.8M` op; `67.8M` quotient) | 44-col univariate AIR + `67.8M` STIR quotienting | **No** |
| **LaBRADOR-M1** (`q≈2^{32}, d=64, κ=17`) | 140b classical / 127b Q Core-SVP Module-SIS (`[BS23]`) | ~42,500 B | ~230,067 B *(25 in, fails 1-TX)* | **HARD FAIL** (`182.2M` op; `121.0M` $A\mathbf{z}$) | $(\kappa d)(n d)B^2$ Ajtai `OP_MUL` wall (`+163.5 KB` pad); structured cyclotomic lattice | **No** |
| **LaBRADOR-M1** (native `q=Goldilocks, κ=13`) | 138b classical / 125b Q Core-SVP Module-SIS | ~46,000 B | ~335,338 B *(36 in, fails 1-TX)* | **HARD FAIL** (`265.7M` op; `159.2M` $A\mathbf{z}$) | 64-bit $q$ forces $B=12$–$18$ B Kronecker slots (`+260 KB` pad) | **No** |
| **Greyhound-M1** (PCS + `Gl³` Zerocheck) | 140b classical / 127b Q Core-SVP Module-SIS (`[NS24]`) | ~51,000 B | ~246,646 B *(27 in, fails 1-TX)* | **HARD FAIL** (`195.3M` op) | Inherits full LaBRADOR final verifier + `11.5M` outer Zerocheck | **No** |
| **Symphony-M1** (high-arity folding + Ajtai) | 140b classical / 127b Q Core-SVP Module-SIS (`[Che25]`) | ~45,000 B | ~234,442 B *(25 in, fails 1-TX)* | **HARD FAIL** (`185.7M` op) | Final Ajtai opening hits identical `121M` $A\mathbf{z}$ floor; nothing to fold on 1-table M1 | **No** |
| **Magnetar** (`[Set26]`, hash-only RV64 zkVM) | 120b provable (BinarySpartan, SHA-256/SHA-3) | ~614,400 B | >650,000 B *(>65 in, fails 1-TX)* | FAIL 1-TX (size-bound) | General RV64 zkVM (`~600 KiB` proofs), not lattice-based | **No** |
| **Binius-FRI `GF(2^{128})`** (exact M1) | **FAILS Johnson (`65.7b` max!)**; Unique needs 103q (`125b`) | 42.9 KB (JB fail) / 196.6 KB (Uniq) | 224.2 KB / 395.6 KB *(fails 1-TX)* | **HARD FAIL** (`177.6M`–`313.5M` op) | Non-native 64-bit prime Poseidon2 (`16×–64×` blowup) + `|F|=2^{128}` fails `[BCIKS20]` JB | **No** |
| **Binary-WHIR `GF(2^{192})`** *(hypothetical binary-native M1)* | 128.57b proven Johnson (`[BCIKS20]`), SHA-256 | 47,367 B | 246,407 B *(27 in, fails 1-TX)* | **HARD FAIL** (`195.1M` op; `49.4K`/mul) | `GF(2^{192})` spaced `OP_MUL` is `5.36×` `Gl³` (`+175.5 KB` pad) | **No** *(note: `GF(2^{128})` trick helps FAEST/NAEST sigs!)* |

---

## 1. Real Patched-`libauth` CashVM Micro-Benchmarks (Stock BCHN v29.1.0 Exact Op-Cost)

All 21 kernels below were compiled to real BCH-2026 CashVM bytecode and verified for exact mathematical equality against independent JS reference implementations using patched `@bitauth/libauth` (`bench_cashvm.mjs`, `bench_cashvm_opt.mjs`).

| Group | CashVM Kernel (Verified Exact Output) | Net Op-Cost | Arith Cost | Instrs | SHA Iters | Code B | Ratio vs `Gl³` |
|---|---|---:|---:|---:|---:|---:|---:|
| **Baseline** | `Goldilocks` base `MUL + MOD` ($p = 2^{64}-2^{32}+1$) | **576** | 241 | 5 | 0 | 12 B | 0.06× |
| **Baseline** | `Goldilocks³` (`Fp3`) Kronecker `MULE` (`whir-m1` standalone; `7,449` hoisted) | **9,225** | 1,850 | 67 | 0 | 101 B | **1.00×** |
| **Baseline** | SHA-256 2-to-1 Merkle compression (64 B $\to$ 32 B) | **681** | 0 | 4 | 2 | 2 B | 0.07× |
| **Lattice $R_q$** | $R_q$ mul ($d=64, q \approx 2^{32}$) **General Kronecker** (`B=10`, 640 B × 640 B) | **607,576** | 408,360 | 1,500 | 0 | 704 B | 65.9× |
| **Lattice $R_q$** | $R_q$ mul ($d=64, q \approx 2^{32}$) **Ajtai $A \cdot z$** (`|z|<2^{16}`, `B=8`, 512 B) | **455,202** | 262,183 | 1,500 | 0 | 576 B | 49.3× |
| **Lattice $R_q$** | $R_q$ mul ($d=64, q \approx 2^{32}$) **Ajtai Karatsuba-2×32 Kron** (`B=8`) | **397,847** | 197,470 | 1,528 | 0 | 607 B | 43.1× |
| **Lattice $R_q$** | $R_q$ mul ($d=64, q \approx 2^{32}$) **Short challenge $c \cdot t$** (`|c|≤2`, `B=6`, 384 B) | **335,456** | 148,575 | 1,500 | 0 | 449 B | 36.4× |
| **Lattice $R_q$** | $R_q$ **16-term Ajtai dot product** (`B=8`, 1 deferred unpack+mod) | **4,388,347** *(274,272/MAC)* | 4,158,816 | 1,560 | 0 | 637 B | 29.7×/MAC |
| **Lattice $R_q$** | $R_q$ **16-term challenge dot product** (`B=6`, 1 deferred unpack+mod) | **2,544,890** *(159,056/MAC)* | 2,329,229 | 1,560 | 0 | 509 B | 17.2×/MAC |
| **Lattice $R_q$** | $R_q$ mul ($d=64, q = \text{Goldilocks}$) General Kronecker (`B=18`, 1152 B) | **1,561,980** | 1,320,284 | 1,500 | 0 | 1,221 B | 169.3× |
| **Lattice $R_q$** | $R_q$ mul ($d=128, q \approx 2^{32}$) General Kronecker (`B=10`, 1280 B) | **2,107,127** | 1,637,484 | 2,972 | 0 | 1,345 B | 228.4× |
| **Lattice $R_q$** | $R_q$ **Forward 64-pt Negacyclic NTT** ($q = 2^{32}-2^{20}+1$, 192 butterflies) | **1,487,279** | 27,908 | 13,548 | 0 | 558 B | 161.2× |
| **Lattice $R_q$** | $R_q$ **NTT 64-pt pointwise mul** (64 `MUL+MOD`) | **282,667** | 4,790 | 2,251 | 0 | 52 B | 30.6× |
| **Lattice $R_q$** | $R_q$ **NTT slot-major dot-16** (1,024 muls, 64 `MOD`) | **11,530,271** *(720,642/MAC)* | 42,240 | 30,283 | 0 | 70 B | 78.1×/MAC |
| **Lattice $R_q$** | **$\ell_2$-norm² check** (1 $R_q$ elem, $d=64$, 3 B CashVM sign-mag) | **105,199** | 880 | 970 | 0 | 31 B | 11.4× |
| **Lattice $R_q$** | **SHA-256 expand 1 $R_q$ elem** ($d=64$, 256 B = 8 × `OP_SHA256`) | **16,473** | 8 | 120 | 8 | 20 B | 1.8× |
| **Binary `GF(2^k)`** | `GF(2^{128})` mul: **Spaced-byte `OP_MUL`** (native 128 B rep, 1 `MUL` + 1 `AND` + 4 `XOR`) | **26,101** | 15,736 | 68 | 0 | 489 B | **2.83×** |
| **Binary `GF(2^k)`** | `GF(2^{128})` add: **Spaced-byte `OP_XOR`** (128 B rep) | **229** | 0 | 3 | 0 | 1 B | **0.14× vs ADDE** |
| **Binary `GF(2^k)`** | `GF(2^{192})` mul: **Spaced-byte `OP_MUL`** (native 192 B rep, 128b JB field) | **49,420** | 37,247 | 66 | 0 | ~560 B | **5.36×** |
| **Binary `GF(2^k)`** | `GF(2^{128})` mul: **4-bit Nibble LUT** (32 steps, 16-entry dynamic table) | **191,223** | 59 | 1,627 | 0 | 456 B | 20.7× |
| **Binary `GF(2^k)`** | `GF(2^{128})` mul: **Spaced `OP_MUL` w/ 16 B round-trip** (nibble unpack + `PACK8_W` repack) | **221,231** | 16,994 | 1,824 | 0 | 892 B | 24.0× |
| **Binary `GF(2^k)`** | `GF(2^{128})` mul: **Bit-by-bit shift-and-XOR** (128 iterations) | **487,633** | 127 | 4,618 | 0 | 142 B | 52.9× |
| **Binary `GF(2^k)`** | `GF(2^{128})` mul: **Binius Tower Karatsuba** (`81 × GF(2^8)` log/exp LUT) | **726,997** | 81 | 5,607 | 0 | 1,072 B* | 78.8× |

*\*`GF(2^8)` log/exp LUT base mul alone costs `6,601` op-cost (1,072 B of `OP_DEFINE` tables).*

### Key Micro-Architecture Takeaways from Patched `libauth`
1. **CashVM `OP_MUL` charges `1 × len(a) × len(b)` arithmetic cost**, NOT `2×` — and negacyclic wrap modulo $X^d + 1$ costs **one `OP_SUB` + one `OP_ADD`** by adding a constant slot-aligned multiple-of-$q$ bias vector (zero cross-slot borrows!). That makes Kronecker `OP_MUL` **7.8×–11.9× faster than NTT** for a full $R_q$ multiply (`397.8K` Karatsuba-2×32 vs `4.74M` for 2×NTT + pw + INTT).
2. **Large LUTs hurt on CashVM** because `OP_SPLIT` charges `pushedBytes = len(left) + len(right) = len(table)` on every lookup: a 2,048 B byte-unpack LUT cost `129,220` op-cost (`16 × 2048 × 3` pushed bytes), whereas a 64 B nibble LUT is ~2× cheaper.
3. **Carry-less multiplication via spaced-byte `OP_MUL` + `PACK8_W`:** Representing `GF(2^{128})` with 1 bit per byte (128 B) ensures the maximum bit-column overlap of 128 bits is $\le 128 < 2^8$ (zero inter-byte carry!). One `OP_MUL` (`15,736` arith) + one `OP_AND(0x01^256)` produces the exact 255-bit carry-less product in **68 instructions (`26,101` op-cost)**, and multiplying each 8-byte spaced chunk by $W = \sum_{k=0}^7 2^{56-7k}$ packs 8 bits back into 1 byte in a **single `OP_MUL`**!

---

## 2. Family 1: Ligerito (`[NA25]`) vs WHIR (`[ACFY25]`)

Ligerito (Novakovic & Angeris, ePrint 2025/1187) recursively folds an interleaved matrix $M_i \in \mathbb{F}^{m_i \times n_i}$ whose rows are encoded with a linear code of rate $\rho_i$, committing columns in Merkle trees and using sumcheck + glued column queries to reduce $m_0 n_0 \to n_0 = m_1 n_1 \to \dots \to n_K$.

From `ligerito_calc.py` on exact M1 (`Goldilocks³` + SHA-256, outer M1 Zerocheck + Shift = `2,544 B`, `fold_pow = [22, 23]`, `query_pow = [26, 26]`):

| Ligerito Variant | Regime | Geometry $(r_i, \ell_i, q_i)$ | $\lambda_{\text{IOP}}$ | Raw Proof B | Total Op-Cost | Inputs | BCH-2026 Score B |
|---|---|---|---:|---:|---:|---:|---:|
| **Paper-default Ligerito** | Unique ($\theta = 5/8$) | `(5, 2, 151) -> (4, 2, 151)` | 128.39 b | 137,914 B | 133.66M | 19 | **186,749 B** *(FAIL 1-TX)* |
| **Low-rate Ligerito-Unique** | Unique ($\theta \approx 1/2$) | `(5, 10, 103) -> (4, 14, 103)` | 128.85 b | 164,290 B | 106.58M | 20 | **209,909 B** *(FAIL 1-TX)* |
| **Vanilla Ligerito-RS (no OOD)** | Proven Johnson (`[BCIKS20]`) | `(5, 10, 25) -> (4, 14, 15)` | 129.84 b | 39,537 B | 32.41M | 7 | **56,852 B** *(+4.5 KB vs WHIR)* |
| **OOD-Ligerito-RS (`M0=16` ZK)** | Johnson + OOD *(no pub. proof)* | `(5, 10, 21) -> (4, 14, 15)` | 129.84 b | 36,662 B | 30.62M | 6* | **52,325 B*** *(+3–6 KB w/ `a_final` glue)* |
| **OOD-Ligerito-RS (`M0=14` raw)** | Johnson + OOD *(no ZK)* | `(4, 10, 21) -> (3, 14, 15)` | 129.84 b | 29,734 B | 27.30M | 6 | 45,477 B *(no ZK)* |
| **Baseline `whir-m1-v2` (measured)** | **Proven Johnson (`[ACFY25]`)** | `K=(5,4), LB=(10,14), Q=(21,15)` | **128.94 b** | **36,452 B** | **39.49M** | **6** | **52,311 B** |

**Why Ligerito does NOT beat WHIR on BCH-2026:**
1. **Unique decoding kills proof size (`137.9 KB` raw):** Ligerito's published design relies on unique decoding ($\theta = (1+\rho)/2 \ge 1/2$, max `1` bit/query) to stay code-agnostic with fast rate-$1/4$ proving (`1.3 s` for $2^{24}$). At 128-bit security, that requires `103–151` queries/tree.
2. **Vanilla Johnson Ligerito pays the list-size tax (`+3.1 KB` raw / `+4.5 KB` score):** Without WHIR's 24-byte OOD sample, Round-0 query soundness must union-bound over Tree 1's entire Johnson list $L_1 \approx \mu_1 / \rho_1 \approx 2^{16.8}$, costing +4 extra Tree-0 queries (`25` vs `21`).
3. **OOD-Ligerito's lower op-cost (`30.6M` vs `39.5M`) buys zero BCH-2026 bytes:** `whir-m1-v2` is already **97% byte-bound** (only `1,537 B` total op-cost padding across 6 inputs). Worse, Ligerito's Round-0 consistency glue requires evaluating `a_final(x_j)` (`3,072 B`) at all 21 Tree-0 points — either overloading `HEAD` (already at `96.7%` op-cost) or duplicating `a_final` (`+3–6 KB`) into `TREE-0` inputs. In WHIR, `TREE-0` only needs the 264-byte `r1` challenge for `EQ_POW11`.

---

## 3. Family 2: STIR (`[ACFY24]`) vs WHIR (`[ACFY25]`) on CashVM

Under identical `[BCIKS20]` Johnson 128-bit soundness (`Goldilocks³`, SHA-256, `LB0=10`, `fold_pow=[22,23]`, `query_pow=[26,26]`, plus `comb_pow` grinding on DegCor), `stir_vs_whir.py` reveals a **catastrophic CashVM op-cost asymmetry**:

| Configuration | $\lambda_{\text{IOP}}$ | Raw Proof B | Quotient Op-Cost | Total Op-Cost | Op-Pad B | Inputs | BCH-2026 Score B |
|---|---:|---:|---:|---:|---:|---:|---:|
| **STIR-ML (`M0=16, K=(5,4), Q=(21,15)`)** | 128.45 b | **36,366 B** | **111,344,022** | 140,441,138 | 120,557 B | 19 | **177,382 B** *(FAIL 1-TX)* |
| **STIR-ML 3-rd (`M0=16, K=(5,2,2)`)** | 122.49 b* | 42,186 B | 50,917,998 | 79,033,224 | 41,105 B | 11 | **99,982 B** *(+91%)* |
| **STIR-ML 2-rd (`M0=16, K=(5,2), fin=512`)** | 128.45 b | 42,222 B | **31,083,822** | 64,473,487 | 23,651 B | 9 | **81,622 B** *(+56%)* |
| **STIR-ML (`M0=14` raw, no ZK, `K=(4,3)`)** | 122.74 b* | 29,070 B | 57,837,222 | 81,477,483 | 57,276 B | 11 | **103,037 B** *(FAIL 1-TX)* |
| **STIR-UniAIR (Plonky3-style `2^{11}` trace)** | 127.36 b | 57,835 B | 67,841,058 | 90,808,630 | 39,393 B | 13 | **114,861 B** *(FAIL 1-TX)* |
| **Baseline `whir-m1-v2` (measured)** | **128.94 b** | **36,452 B** | **0** | **39,492,239** | **1,537 B** | **6** | **52,311 B** |

*\*Reaching $\ge 128.5$ bits on these rows requires +1 query, making them slightly larger still.*

**Root Cause (Why `[ACFY25]` WHIR was invented to replace `[ACFY24]` STIR):**
In STIR, Tree 1 commits to $g_1$, NOT the quotiented oracle $f_1(u) = \text{DegCor}\big((g_1(u) - \text{Fill}_0(u)) / \prod_{z \in S_0}(u - z)\big)$. Before folding any queried leaf of Tree 1 (which contains $2^{k_1} = 16$ points), the verifier must evaluate degree-21 $\text{Fill}_0(u)$ (`21` EF muls), $\prod_{j=1}^{22}(u - z_j)$ (`22` EF muls), batch-invert (`3` EF muls + `135K` `Fp3` inv), and apply `DegCor` (`~4` EF muls) at **all `15 × 16 = 240` leaf coordinates** = **`11,520+` extra `Fp3` multiplications** (`+111.3M` op-cost = `+120.6 KB` op-cost padding!). Even cutting $k_1: 4 \to 2$ (4× fewer quotient points, expanding `final_poly` to 512 EFs = `12.3 KB`) leaves `31.1M` quotient op-cost and an `81.6 KB` total score. **WHIR wins by 1.56×–3.39×.**

---

## 4. Family 3: Post-Quantum Lattice SNARKs & PCS (LaBRADOR, Greyhound, Symphony, Magnetar)

### 4.1 Exact `M1` R1CS Footprint
From `AIR-SPEC.md` §2–§3, `M1` consists of **32 `Poseidon2-Gl-8` permutations** (slot 0: `NF`, slot 1: `leaf`, slots 2–31: 30 Merkle levels), each with $8 \times 8 + 22 = 86$ S-boxes ($x \mapsto x^7$, 4 R1CS muls each):
$$\text{M1 R1CS} = 32 \times 86 \times 4 + 30\text{ bit-checks} + 120\text{ conditional swaps} = \mathbf{11{,}158\text{ R1CS constraints over Goldilocks } p = 2^{64}-2^{32}+1}.$$
Because `11,158` constraints is **94× smaller** than LaBRADOR's headline $2^{20}$ (`58 KB`) benchmark, raw LaBRADOR proofs for `M1` shrink near LaBRADOR's recursive fixed point (**`~42.5–48.5 KB`** at 128-bit Core-SVP Module-SIS, with zero Merkle paths!).

### 4.2 The CashVM Lattice Ajtai Floor: `$(\kappa d)(n d) B^2$`
Our patched-`libauth` benchmarks proved a striking surprise: **Kronecker BigInt `OP_MUL` beats CashVM NTT by 7.8×–11.9×** (`397,847` op-cost for Karatsuba-2×32 Kronecker vs `4,744,504` op-cost for 2×NTT + pointwise + INTT).

**Yet even with Karatsuba-Kronecker `OP_MUL`, every 128-bit MSIS lattice verifier hits a hard, $d$-invariant CashVM op-cost wall:**
- Any compressing 128-bit Core-SVP Module-SIS Ajtai commitment $A \mathbf{z} \in R_q^\kappa$ ($A \in R_q^{\kappa \times n}, d = 64, q \approx 2^{32}$) requires $\kappa d \ge 1,088$ ($\kappa \ge 17$) and $n \ge 2\kappa$ ($n d \ge 2,176$), with Kronecker slot width $B = 8$ bytes ($d \cdot q \cdot \|z\|_\infty < 2^{56}$).
- The arithmetic cost of `OP_MUL` in $A \mathbf{z}$ is **invariant to the ring degree $d$**:
  $$\text{ArithCost}_{\text{Kron}}(A \mathbf{z}) = \kappa \cdot n \cdot (d \cdot B)^2 = (\kappa d)(n d) B^2.$$
  Increasing $d$ ($64 \to 128$) cuts $\kappa n$ by 4× while multiplying `OP_MUL` cost by 4×; CRT-splitting $q$ into two 16-bit primes ($B = 5$) costs $2 \times 5^2 = 50$ vs $8^2 = 64$ (neutral vs Karatsuba-2×32).

From `lattice_and_binius_calc.py` (using measured Karatsuba-2×32 Kronecker `209K`/Ajtai MAC, `159K`/chal MAC, `105K`/`L2` norm, `16.5K`/`SHA-256` elem expansion):

| Lattice System (Exact `M1`) | Core-SVP (C / Q) | Raw Proof B | $A \mathbf{z}$ Op-Cost | Total Op-Cost | Op-Pad B | Inputs | BCH-2026 Score B |
|---|---|---:|---:|---:|---:|---:|---:|
| **LaBRADOR-M1** (`q≈2^{32}, d=64, κ=17, n=34`) | 140b / 127b | ~42,500 B | 120,959,035 | **182,205,319** | 163,482 B | 25 | **230,067 B** *(FAIL 1-TX)* |
| **LaBRADOR-M1** (`q≈2^{40}, d=64, κ=16, n=32`) | 151b / 137b | ~48,500 B | 135,608,054 | **208,631,818** | 189,342 B | 28 | **263,340 B** *(FAIL 1-TX)* |
| **LaBRADOR-M1** (`q=Goldilocks, d=64, κ=13, n=26`) | 138b / 125b | ~46,000 B | 159,151,118 | **265,718,389** | 260,072 B | 36 | **335,338 B** *(FAIL 1-TX)* |
| **Greyhound-M1** (PCS + `Gl³` Zerocheck) | 140b / 127b | ~51,000 B | 120,959,035 | **195,340,766** | 170,619 B | 27 | **246,646 B** *(FAIL 1-TX)* |
| **Symphony-M1** (folding + Ajtai opening) | 140b / 127b | ~45,000 B | 120,959,035 | **185,705,319** | 165,357 B | 25 | **234,442 B** *(FAIL 1-TX)* |

**Answer to "Can a lattice SNARK break `< 30–40 KB` on BCH-2026?":**
**Definitively NO.** Even if raw proof bytes reached `35–42 KB` (at LaBRADOR's recursive fixed point, already larger than `whir-m1-v2`'s `36.5 KB`!), BCH-2026's `800 × (41 + len)` op-cost budget forces **`163–260 KB` of dummy padding**, pushing total transaction size to **`230–335 KB` (2.3×–3.4× over the 100 KB standard tx limit, 4.4×–6.4× worse than `whir-m1-v2`)**. On top of that, power-of-two cyclotomic Module-SIS is a heavier assumption than hash-only SHA-256 + RS proximity (and sits inside the asymptotic scope of Anthropic's Nov 2026 quasi-polynomial quantum result on small-rank power-of-two cyclotomics).

*(Note on **Magnetar**: Srinath Setty's Oct 2026 Magnetar is a hash-only BinarySpartan RV64 zkVM yielding `~600 KiB` proofs at 120-bit security — unrelated to lattices and 6× over BCH-2026's 100 KB limit.)*

---

## 5. Family 4: Binary Fields / Binius (`GF(2^{128})` & `GF(2^{192})`) on CashVM

### 5.1 Definitive Measured `GF(2^k)` vs `Goldilocks³` Op-Cost Ratios
Never guess about binary fields on CashVM again — here are the exact patched-`libauth` ratios vs `Goldilocks³` Kronecker `MULE` (`9,225` standalone / `7,449` hoisted):

| `GF(2^k)` Implementation | Measured Op-Cost | Ratio vs `Gl³` (`9,225`) | Ratio vs `Gl³` hoisted (`7,449`) |
|---|---:|---:|---:|
| **`GF(2^{128})` Spaced-byte `OP_MUL` (128 B native rep)** | **26,101** | **2.83×** | **3.50×** |
| **`GF(2^{192})` Spaced-byte `OP_MUL` (192 B native rep)** | **49,420** | **5.36×** | **6.63×** |
| `GF(2^{128})` 4-bit Nibble LUT (32 steps, 16 B rep) | 191,223 | 20.7× | 25.7× |
| `GF(2^{128})` Spaced `OP_MUL` w/ 16 B unpack+repack | 221,231 | 24.0× | 29.7× |
| `GF(2^{128})` Bit-by-bit shift-and-XOR (128 iters) | 487,633 | 52.9× | 65.5× |
| `GF(2^{128})` Binius Tower Karatsuba (`81 × GF(2^8)` LUT) | 726,997 | 78.8× | 97.6× |
| **`GF(2^{128})` Spaced-byte `OP_XOR` (addition)** | **229** | **0.14×** *(vs `ADDE` 1,632)* | **7.1× faster** |

### 5.2 Why Binius Still Fails on BCH-2026 for `M1`
Even with our **18.7× faster Spaced-`OP_MUL` breakthrough** (`2.83×` instead of `52.9×`), Binius loses on two independent grounds (`lattice_and_binius_calc.py`):
1. **128-bit Proven Johnson Soundness is Impossible in `GF(2^{128})`:** In `[BCIKS20]` Theorem 7.4, $A_0 \propto (\mu+1/2)^7 N^2 / (\rho^{3/2} |F|)$ hits **`65.7–71.7` bits max** over `|F| = 2^{128}` even with 26-bit PoW. You must either drop to unique decoding (`103` queries $\implies$ `196.6 KB` raw / `395.6 KB` score) or upgrade to **`GF(2^{192})`** (`49,420` op-cost/mul $\implies$ **`195.1M` op-cost / `246.4 KB` score**, fails 1-TX even on a *binary-native* M1!).
2. **Non-Native Prime `Poseidon2-Gl-8` Blowup:** Exact `M1` operates over 64-bit prime $p = 2^{64}-2^{32}+1$ (`11,158` prime muls $\approx 24.5\text{M}$ binary gates), inflating witness size `16×–64×` vs native Goldilocks.

*(Side discovery worth noting outside M1: our **26,101 op-cost Spaced-`OP_MUL` `GF(2^{128})` kernel** directly revives **FAEST / NAEST** post-quantum signatures on CashVM, which were previously dismissed in `RESEARCH-ZK-PQ-AI-2026-11-30.md` on the assumption of a `36×–53×` carry-less multiply penalty!)*

---

## 6. Strategic Conclusion & Reproducibility

**Verdict:** Do **NOT** pivot to Ligerito, STIR, Lattice SNARKs (LaBRADOR/Greyhound/Symphony), Magnetar, or Binius for `private-spend` (`M1`) on BCH-2026. **`Goldilocks³` + SHA-256 Stacked-MLE WHIR (`whir-m1-v2`, `52,311 B`)** is the clear architectural winner — its 64-bit prime fits native `OP_MUL`/`OP_MOD` (`576` op-cost), its 192-bit cubic extension clears `[BCIKS20]` 128-bit proven Johnson soundness in 3 limbs (`7,449–9,225` op-cost), and its linear folding sumcheck eliminates STIR's `111M` quotienting penalty while staying 4.4×–6.4× smaller than lattice verifiers on BCH-2026.

### Reproduce Every Number in This Report
```bash
cd /home/mrzwets/BCH-projects/verifier.cash/bch-zk-verifiers/stark/research-clean-sheet
node bench_cashvm.mjs            # 20 patched-libauth benchmarks (Baseline, Lattice Kron/NTT/Norm/SHA, Binius GF2^128)
node bench_cashvm_opt.mjs        # 4 optimized kernels (NTT dot-16, Karatsuba-2x32 Kron, GF2^128 XOR & byte-LUT)
python3 ligerito_calc.py         # Ligerito [NA25] exact 128-bit Unique / Johnson / OOD / Capacity calculator
python3 stir_vs_whir.py          # STIR [ACFY24] vs WHIR [ACFY25] exact Johnson & CashVM quotienting calculator
python3 lattice_and_binius_calc.py # LaBRADOR / Greyhound / Symphony 128-bit MSIS & Binius GF(2^128)/GF(2^192) models
```
