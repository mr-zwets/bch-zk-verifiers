# `CashIR` — Verified CashVM (BCH-2026) Gadget Compiler & Lean 4 Certificate Library

`CashIR` is a typed, named-variable SSA compiler and reusable verified gadget index for Bitcoin Cash
(May 2026 CHIPs: `OP_DEFINE`/`OP_INVOKE`, `OP_BEGIN`/`OP_UNTIL`, `OP_LSHIFTNUM`/`OP_RSHIFTNUM`,
BigInt arithmetic, `800 opCost/B` standard density budget).

It eliminates manual stack-index juggling (`PICK` / `ROLL` / `TOALTSTACK`), matches or beats
hand-written CashVM bytecode on core cryptographic primitives, and auto-emits zero-`sorry` Lean 4
correctness certificates targeting `CashVM.evalOps` so contributors and autonomous agents can
compound on formally verified building blocks.

---

## 1. Repository Layout

| Path | Purpose |
|---|---|
| `src/asm.mjs` | BCH-2026 CashVM assembler, script-number encoder, Goldilocks constants (`P`, `SL = 17`, `SHL = 136`, `P_PACKED`), `±2^s mod P` shift solver |
| `src/ir.mjs` | Typed named-variable SSA builder (`Goldilocks`, `Goldilocks3`, `PackedEF`, `Bytes32`/`24`/`8`, `Int`, `Bool`, `fn`, `call`, `loop`, `ifElse`, `glRotMul`, Kronecker `pkMul`/`pkCanon`/`pkSbox7`) |
| `src/compile.mjs` | Liveness analysis, large-constant hoisting, main/alt stack allocator, multi-pass peephole optimizer, `OP_DEFINE`/`OP_INVOKE` linker |
| `src/emit-lean.mjs` | Automatic Lean 4 proof-certificate generator targeting `zk-verifier-bench/formal/cashvm/CashVM/WhirLayer2.lean` (`CashVM.evalOps`) |
| `kernels/whir_kernels.mjs` | Reusable library of 18 Goldilocks / $\mathbb{F}_{p^3}$ / WHIR / Poseidon2 gadgets (zero manual stack ops) |
| `lean/CashIRPrelude.lean` | Reusable zero-`sorry` Lean 4 prelude (`execStraight`, O(1) opcode lemmas, Kronecker-17 packing & multiplication theorems, Goldilocks shift-rotation theorem) |
| `lean/Cert_*.lean` | Auto-generated Lean 4 certificates checked under standard axioms only (`[propext, Classical.choice, Quot.sound]`) |
| `test/test-cashir.mjs` | Patched `@bitauth/libauth` execution & op-cost benchmark suite |
| `test/test-lean-certs.mjs` | End-to-end Lean 4 certificate emitter & verifier runner |

---

## 2. Verified Gadget Index

### 2.1 Lean-4-Certified Straight-Line Kernels (`0 sorry`, `0 native_decide`, standard axioms only)

Every certificate proves that `CashVM.evalOps` executed on the exact compiled bytecode transforms
valid input stack items into the exact mathematical specification over $\mathbb{F}_p$ ($p = 2^{64} - 2^{32} + 1$)
and $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$:

| Kernel | Certificate | Bytecode | Ops | Patched `libauth` opCost | Lean Theorem Proved | Lean Check |
|---|---|---:|---:|---:|---|---:|
| `UNP_EF` | `lean/Cert_UNP_EF.lean` | `36 B` | `24` | `4,197` | Unpacks 24 B LE into canonical $\mathbb{F}_{p^3}$ lanes `< P` | `0.32 s` |
| `MULE_PK` | `lean/Cert_MULE_PK.lean` | `70 B` | `34` | `7,713` | 1-`OP_MUL` 17B-slot Kronecker product `pack17 (efMul a y)` mod $X^3 - 7$ | `0.34 s` |
| `SBOX7_PK_INLINE` | `lean/Cert_SBOX7_PK_INLINE.lean` | `284 B` | `140` | `28,075` | Packed Goldilocks$^3$ S-box `pack17 (efSbox7 x)` ($x^7$) | `1.30 s` |
| `SC_DEG2_STEP` | `lean/Cert_SC_DEG2_STEP.lean` | `375 B` | `158` | `26,438` | Degree-2 sumcheck update `c0 + r·(claim - 2c0 - c2) + r²·c2` | `2.04 s` |
| `ROT_BF_48` | `lean/Cert_ROT_BF_48.lean` | `41 B` | `13` | `2,381` | Zero-`OP_MUL` Goldilocks butterfly `(a+b, (a-b)·2^48 mod P)` via `OP_LSHIFTNUM` | `0.26 s` |
| `POSEIDON2_FULL_ROUND_4` | `lean/Cert_POSEIDON2_FULL_ROUND_4.lean` | `1,716 B` | `868` | `153,079` | Full 4-lane Poseidon2 external round `M4(SBOX7(s + rc))` | `96.40 s` |

### 2.2 Full Reusable Kernel Catalog (`kernels/whir_kernels.mjs`)

| Kernel | Type Signature | Size | Ops | Patched opCost | Delta vs Hand-Written | Used In Production |
|---|---|---:|---:|---:|---|---|
| `UNP_F` | `[Bytes8] -> [Goldilocks]` | `17 B` | `7` | `1,546` | `0` (exact tie) | `whir-m1-d13-v2`, `minivm-v2` |
| `UNP_EF` | `[Bytes24] -> [Goldilocks3]` | `36 B` | `24` | `4,197` | `0` (exact tie) | `whir-m1-d13-v2`, `minivm-v2` |
| `PK_EF` | `[Goldilocks3] -> [Bytes24]` | `20 B` | `20` | `3,127` | **`-3 B`, `-116` opCost** | `whir-m1-d13-v2`, `minivm-v2` |
| `OBS` | `[Bytes32, Bytes] -> [Bytes32]` | `7 B` | `6` | `2,065` | `0` (exact tie) | `whir-m1-d13-v2`, `minivm-v2` |
| `CANON17` | `[PackedEF] -> [PackedEF]` | `57 B` | `23` | `3,844` | `0` (exact tie) | `whir-m1-d13-v2`, `minivm-v2` |
| `UNPK_SK` | `[PackedEF] -> [Goldilocks3]` | `49 B` | `19` | `4,035` | **`-18` opCost** | `whir-m1-d13-v2`, `minivm-v2` |
| `MULE_PK` | `[PackedEF, PackedEF] -> [PackedEF]` | `70 B` | `34` | `7,713` | `0` (exact tie) | `whir-m1-d13-v2`, `minivm-v2` |
| `SBOX7_PK` | `[PackedEF] -> [PackedEF]` (calls `MULE_PK`) | `13 B` | `13` | invokes `MULE_PK` | exact match | `whir-m1-d13-v2` |
| `M4_PK` | `[PackedEF × 4] -> [PackedEF × 4]` | `57 B` | `57` | `21,664` | 0 manual stack ops | `whir-m1-d13-v2` |
| `ME_PK` | `[PackedEF × 8] -> [PackedEF × 8]` | `88 B` | `88` | calls `M4_PK` | 0 manual stack ops | `whir-m1-d13-v2` |
| `M4_INV35_PK` | `[PackedEF × 4] -> [PackedEF × 4]` | `170 B` | `123` | `30,849` | $35 \cdot M_4^{-1}$ recovery | `whir-m1-d13-v2` |
| `ADDE` / `SUBE` / `MULF` | `Goldilocks3` arithmetic | `47–81 B` | `20–27` | `4.6k–5.4k` | `+319..508` (hand-tuned kept in hot paths) | library / reference |
| `makeRotButterfly(rot)` | `[Goldilocks × 2] -> [Goldilocks × 2]` | `41 B` | `13` | `2,381` | zero `OP_MUL` | WHIR FFT / fold |
| `SQZ_EF_PK` / `SC_DEG2_CASHIR` | Looped Fiat-Shamir & deg-2 sumcheck | `87 B` | `77` | `148,358` (3 rds) | 0 manual stack ops | modular `OP_DEFINE` |
| `POSEIDON2_FULL_ROUND_8` | Width-8 Poseidon2 external round | modular | — | `327,675` | 0 manual stack ops | Poseidon2 AIR |

---

## 3. Authoring, Compiling & Certifying a New Gadget

### Step 1: Write a Typed SSA Kernel (Zero Stack Indices)

```js
import {Type, fn} from './src/ir.mjs';
import {compileFn} from './src/compile.mjs';

export const MY_CUBE_PK = fn(
  'MY_CUBE_PK',
  [['x', Type.PackedEF]],
  [Type.PackedEF],
  (b, {x}) => {
    const x2 = b.let('x2', b.pkMul(x, x));
    const x3 = b.let('x3', b.pkMul(x2, x));
    b.ret(x3);
  },
);

const {bytecode, ops} = compileFn(MY_CUBE_PK);
```

To compose kernels via `OP_DEFINE` / `OP_INVOKE`, pass a `fnIdMap` into `compileFn`:

```js
const {bytecode} = compileFn(SBOX7_PK, {
  fnIdMap: new Map([['MULE_PK', 57]]),
});
```

### Step 2: Benchmark Against Patched BCH-2026 `@bitauth/libauth`

```bash
node bch-zk-verifiers/stark/cashir/test/test-cashir.mjs
```

This runs every kernel in `kernels/whir_kernels.mjs` through the patched May-2026 CashVM (`looseStdPatched`), verifying exact outputs against BigInt Goldilocks$^3$ references and reporting bytecode length, op count, and exact `opCost`.

### Step 3: Auto-Emit & Verify a Zero-`sorry` Lean 4 Certificate

```js
import {emitLeanCert} from './src/emit-lean.mjs';

const leanSrc = emitLeanCert(MY_CUBE_PK, {
  expectedStackLean: 'encodeScriptNum (pack17 (efMul (efMul x x) x)) :: rest',
  closingTactics: ['  exact ⟨rfl, rfl, rfl⟩'],
});
```

Run the full 6-certificate Lean 4 verification suite (requires `zk-verifier-bench/formal/cashvm` built with `lake build`):

```bash
node bch-zk-verifiers/stark/cashir/test/test-lean-certs.mjs
```

Each generated `lean/Cert_<NAME>.lean` concludes with `#print axioms` and fails if any `sorry`, `admit`, `native_decide`, or non-standard axiom is introduced.

---

## 4. Production Integration Pattern

Downstream BCH-2026 verifiers import `CashIR` kernels directly inside `buildCoreDefs()` / `buildHeadDefs()` and emit them as `OP_DEFINE` bodies:

```js
import {compileFn} from '../../../cashir/src/compile.mjs';
import {UNP_F, UNP_EF, PK_EF, OBS, CANON17, UNPK_SK, MULE_PK} from '../../../cashir/kernels/whir_kernels.mjs';

const defIR = (id, irFn, opts = {}) => {
  const {bytecode} = compileFn(irFn, opts);
  defs.push(asm(bytecode, id, 'DEFINE'));
};

defIR(FN.MULE_PK, MULE_PK);
defIR(FN.UNP_EF, UNP_EF);
```

- **Private-Spend M1 (`bch-zk-verifiers/stark/whir-m1-d13-v2/`):** 13 `CashIR`-compiled kernels (`UNP_F`, `UNP_EF`, `PK_EF`, `OBS`, `CANON17`, `UNPK_SK`, `MULE_PK`, `M4_PK`, `ME_PK`, `SBOX7_PK`, `M4_INV35_ROW`, `M4_INV35_P`, `ME_INV_SPLIT`) in a 4-input `35,925 B` verifier.
- **Universal General-Program zkVM (`bch-zk-verifiers/stark/minivm-v2/`):** 7 `CashIR`-compiled core kernels (`UNP_F`, `UNP_EF`, `PK_EF`, `OBS`, `CANON17`, `UNPK_SK`, `MULE_PK`) in a 4-input `< 36 KB` universal zkVM verifier.

For full architecture notes and benchmark methodology, see [REPORT.md](REPORT.md).
