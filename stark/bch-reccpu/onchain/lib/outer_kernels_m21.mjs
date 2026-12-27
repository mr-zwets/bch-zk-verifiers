// CashVM (BCH-2026) Outer M0 = 21 (`BCH-RecCPU`) WHIR Core Library & Hierarchical `CODE_CORE` Builder:
//   - Outer Non-ZK M0 = 21 (`LOG_ROWS = 15`, `N_COLS = 64`, `N_NEXT = 32`, `DEG_ZC = 9`)
//   - 3-Round SHA256-WHIR: `LB0 = 9`, `LOG_N = [30, 28, 27]`, `ds = [2, 1]`, `K = [5, 4, 4]`,
//     `H = [25, 24, 23]`, `Q = [24, 18, 14]`, `m_fin = 8` (`a_final = 256` EFs = `6,144 B`), `0 B` leaf salts
//   - Exact 25-bit `POW25` (`6` 16-entry LUTs + free `base^(2^24)` from `MK_POW`: ZERO squarings, handles H=25/24/23!)
//   - `PACK_FP_64` (`1,536 B` = 64 EFs) + `PACK_FP` (`6,144 B` = 256 EFs) + `FINAL_EVAL(256)` (`u^255`, configurable GH/GG!)
//   - `EVAL_FINAL_MLE(8)` (256 EFs = 6,144 B w/ canonical `< P` check on all 768 limbs; max lane < 24*P^2 << 2^135!)
//   - `EVAL_W0_M21` (`LOG_ROWS = 15`, `N_COLS = 64`, `N_NEXT = 32`, `M0 = 21`)
//   - `EVAL_SHIFT_T_15` (`L = 15`), `SC_DEG9(15)`, `SC_DEG2(15/5/4/8)`, `HORNER_BLOB_CANON` (`64` & `32`), `MERKLE_PRUNED(25/24/23)`
//   - Seamless interop with Gate 0a (`gkr4_cashvm.mjs`) and Wave 1A (`reccpu_air_cashvm.mjs`) via
//     hierarchical `compact_v2.mjs` (`GLOBAL_ONE_BYTE_IDS = 0..9` in `CODE_CORE`, `LOCAL_ONE_BYTE_POOL = 10..16` free!)
//     plus lazy `LOAD_RECCPU_EXTRAS` (`IN 3` only, ZERO op-cost / ID collision on all other inputs!).
import {asm, pushPrefix} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {
  P, INV_2, fMod, fAdd, fSub, fMul, fInv, fPow, twoAdicGen, bitrev,
  efZero, efOne, efAdd, efSub, efScale, efMul, efSq, efAddBase,
  sha256, u64le, u32le, readU64le, readEF, encodeEF,
  evalEqJS, evalShiftTJS, evalFinalMleJS, hornerEF, powVecBase, powVecEF,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN as BASE_FN, SL, SHL, SK, SHK, P_PACKED, BIAS_PACKED, INV_32, INV_16, ROTS,
} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {HFN as BASE_HFN, StackBuilder, pk17, pk24To17} from '../../../recursive-rv32im/onchain/lib/rec_ops.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK,
  UNP_F as IR_UNP_F, UNP_EF as IR_UNP_EF, PK_EF as IR_PK_EF,
  OBS as IR_OBS, CANON17 as IR_CANON17, UNPK_SK as IR_UNPK_SK,
} from '../../../cashir/kernels/whir_kernels.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls, compactProgramV2,
} from './compact_v2.mjs';
import {buildRecCpuCoreDefs, buildRecCpuAirBlob} from './reccpu_air_cashvm.mjs';
import {GFN, buildGkr4Blob} from './gkr4_cashvm.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const P2 = 2n * P;

// =========================================================================
// Outer M0 = 21 (`BCH-RecCPU`) Parameters & Roots of Unity
// =========================================================================

export const LOG_ROWS = 15;
export const N_ROWS = 1 << LOG_ROWS;             // 32,768
export const LOG_COLS = 6;
export const N_COLS = 1 << LOG_COLS;             // 64
export const LOG_NEXT = 5;
export const N_NEXT = 1 << LOG_NEXT;             // 32
export const DEG_ZC = 9;

export const M0 = LOG_ROWS + LOG_COLS;           // 21
export const LB0 = 9;
export const LOG_N0 = M0 + LB0;                  // 30
export const K0 = 5;
export const K1 = 4;
export const K2 = 4;
export const DS0 = 2;
export const DS1 = 1;
export const LOG_N1 = LOG_N0 - DS0;              // 28
export const LOG_N2 = LOG_N1 - DS1;              // 27

export const M1 = M0 - K0;                       // 16
export const M2 = M1 - K1;                       // 12
export const M_FINAL = M2 - K2;                  // 8
export const FINAL_LEN = 1 << M_FINAL;           // 256 EFs
export const FINAL_POLY_BYTES = FINAL_LEN * 24;  // 6,144 B

export const TREE0_H = LOG_N0 - K0;              // 25
export const TREE1_H = LOG_N1 - K1;              // 24
export const TREE2_H = LOG_N2 - K2;              // 23
export const LEAF0_ELEMS = 1 << K0;              // 32 base
export const LEAF1_ELEMS = 1 << K1;              // 16 EF
export const LEAF2_ELEMS = 1 << K2;              // 16 EF
export const LEAF0_BYTES = LEAF0_ELEMS * 8;      // 256 B
export const LEAF1_BYTES = LEAF1_ELEMS * 24;     // 384 B
export const LEAF2_BYTES = LEAF2_ELEMS * 24;     // 384 B

export const Q0 = 24;
export const Q1 = 18;
export const Q2 = 14;
export const SALT_BYTES = 0;

export const OUT_EVALS_BYTES = (N_COLS + N_NEXT) * 24; // 2,304 B
export const PUB_STMT_BYTES = 128;                     // 16 x u64le

export const W30_INV = fInv(twoAdicGen(LOG_N0)); // Tree 0 coset folding (H=25, K0=5)
export const W28_INV = fInv(twoAdicGen(LOG_N1)); // Tree 1 coset folding (H=24, K1=4)
export const W27_INV = fInv(twoAdicGen(LOG_N2)); // Tree 2 coset folding (H=23, K2=4)
export const W25 = twoAdicGen(TREE0_H);          // Tree 0 shift-query generator
export const W24 = twoAdicGen(TREE1_H);          // Tree 1 shift-query generator
export const W23 = twoAdicGen(TREE2_H);          // Tree 2 domain generator
export const W23_INV = fInv(W23);

export {INV_32, INV_16, SL, SHL, P_PACKED};

/** Exact mathematical worst-case pruned Merkle sibling count for `k` leaves at height `H`. */
export function maxSibs(H, k) {
  if (k <= 0) return 0;
  let total = 0;
  for (let d = 0; d < H; d++) {
    total += Math.min(2 ** d, k);
  }
  return total - (k - 1);
}

// =========================================================================
// Unified Raw OP_DEFINE IDs (100% Compatible w/ FN 1..57 & HFN 35..56!)
// =========================================================================

export const FN_M21 = Object.freeze({
  ...BASE_FN,
  POW25: BASE_FN.POW6,           // 16 (25-bit POW25 replaces 24-bit POW6!)
  EVAL_SHIFT_T_15: BASE_FN.EVAL_SHIFT_T_13, // 31 (length-agnostic L=15)
  EVAL_W0_M21: BASE_FN.EVAL_W0_REC,         // 33 (M0=21, LOG_ROWS=15, N_COLS=64, N_NEXT=32)
  PACK_FP_64: 48,                // 1,536 B (64 EFs) -> [c_0..c_63]
  LOAD_RECCPU_EXTRAS: 55,        // lazy loader for 22 RFN helpers (IN 3 only!)
});

export const HFN_M21 = Object.freeze({
  ...BASE_HFN,
});

// Top 10 hottest global kernels promoted to Tier 0 1-byte IDs `0..9` (`GLOBAL_ONE_BYTE_IDS`).
// `OP_0` (id 0) gets `MULE_PK` (0-byte push -> 200 ops/call instead of 201!).
export const HOT_GLOBAL_ORDER = Object.freeze([
  FN_M21.MULE_PK,        // -> 0  (OP_0: hottest kernel across GKR4, RecCPU_AIR, WHIR!)
  FN_M21.CANON17,        // -> 1
  FN_M21.P_PK,           // -> 2
  HFN_M21.MULE_RAW,      // -> 3
  HFN_M21.UNP_PK_CANON,  // -> 4
  HFN_M21.PK17_TO_24,    // -> 5
  FN_M21.UNPK_SK,        // -> 6
  FN_M21.COLSK,          // -> 7
  FN_M21.UNP_EF,         // -> 8  (10 static call sites; replaces 1-call UNP_F!)
  FN_M21.OBS,            // -> 9
]);

// =========================================================================
// Rotation / Butterfly Helpers (Shared w/ kernels.mjs)
// =========================================================================

function rotToSignedShift(x) {
  for (let s = 0; s < 96; s++) {
    const p2 = (1n << BigInt(s)) % P;
    if (p2 === x) return {s, neg: false};
    if ((P - p2) % P === x) return {s, neg: true};
  }
  throw new Error('rotToSignedShift: not ±2^s mod P: ' + x);
}

function rotToNegShift(x) {
  const {s, neg} = rotToSignedShift(x);
  return neg ? s : (s === 0 ? 96 : s + 96);
}

const QSH_LIST_K5 = Array.from({length: 8}, (_, idx) => {
  const k = 7 - idx;
  return [rotToNegShift(ROTS[4][k]), rotToNegShift(ROTS[5][2 * k + 1]), rotToNegShift(ROTS[5][2 * k])];
});

// =========================================================================
// FINAL_EVAL(256) Builders (m_fin = 8: 256 EFs = 6,144 B, u^255!)
// =========================================================================

function emitUPow255Tail(GH) {
  if (GH === 16) {
    // Stack top: [u^1, ..., u^15, u^16] -> computes u^255 = u^128*u^64*u^32*u^16*u^15, drops u^1..u^14
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 7}, () => '2DROP'),
    ];
  }
  if (GH === 32) {
    // Stack top: [u^1, ..., u^31, u^32] -> computes u^255 = u^128*u^64*u^32*u^31, drops u^1..u^30
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 15}, () => '2DROP'),
    ];
  }
  if (GH === 64) {
    // Stack top: [u^1, ..., u^63, u^64] -> computes u^255 = u^128*u^64*u^63, drops u^1..u^62
    return [
      'DUP', 'DUP', 'MUL', P, 'MOD',
      'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 31}, () => '2DROP'),
    ];
  }
  throw new Error(`Unsupported GH=${GH}`);
}

/**
 * Build `FINAL_EVAL(256)` body for `m_fin = 8` (`256` EFs on stack `[c_0..c_255, u]` -> `[c_0..c_255, u^255, v0, v1, v2]`).
 * Supports 4 variants:
 *   - `'looped32'`   (`GH=32, GG=8`, outer loop, unrolled inner 32, skips final CANON17): ~870 B, ~3.81M ops/7 leaves
 *   - `'looped16'`   (`GH=16, GG=16`, outer loop, unrolled inner 16, skips final CANON17): ~490 B, ~3.94M ops/7 leaves
 *   - `'unrolled32'` (`GH=32, GG=8`, fully unrolled): ~2,655 B, ~3.40M ops/7 leaves
 *   - `'unrolled16'` (`GH=16, GG=16`, fully unrolled): ~2,313 B, ~3.50M ops/7 leaves
 */
export function buildFinalEval256Ops(variant = 'looped32') {
  const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];

  if (variant === 'looped32' || variant === 'looped16' || variant === 'looped64') {
    const GH = variant === 'looped16' ? 16 : (variant === 'looped64' ? 64 : 32);
    const body = ['DUP'];
    for (let i = 1; i < GH; i++) body.push(...uStep);
    body.push('DROP');
    // Stack: [c_0..c_255, u^1..u^GH] -> push base = 258 (depth of c_{GH-1} with [base, acc] on top), acc = 0
    body.push(256 + 2, 0);
    body.push('BEGIN');
      body.push(2, 'PICK', 'MUL', 'OVER', 'PICK', 'ADD');
      for (let j = 1; j < GH; j++) {
        body.push('OVER', ...(j === 1 ? ['1ADD'] : [j, 'ADD']), 'PICK', GH + 3 - j, 'PICK', 'MUL', 'ADD');
      }
      body.push('SWAP', GH, 'SUB', 'SWAP');
      body.push('OVER', 2, 'NUMEQUAL', 'IF', 1, 'ELSE', FN_M21.CANON17, 'INVOKE', 0, 'ENDIF');
    body.push('UNTIL');
    body.push('NIP', FN_M21.UNPK_SK, 'INVOKE');
    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    body.push(...emitUPow255Tail(GH));
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    return body;
  }

  if (variant === 'unrolled32' || variant === 'unrolled16' || variant === 'unrolled64') {
    const GH = variant === 'unrolled16' ? 16 : (variant === 'unrolled64' ? 64 : 32);
    const GG = 256 / GH;
    const body = ['DUP'];
    for (let i = 1; i < GH; i++) body.push(...uStep);
    body.push('DROP');
    for (let g = GG - 1; g >= 0; g--) {
      if (g === GG - 1) {
        body.push(GH + GH * g, 'PICK');
      } else {
        body.push('OVER', 'MUL', GH + 1 + GH * g, 'PICK', 'ADD');
      }
      for (let j = 1; j < GH; j++) {
        body.push(GH + 1 + GH * g + j, 'PICK', GH + 2 - j, 'PICK', 'MUL', 'ADD');
      }
      body.push(g > 0 ? FN_M21.CANON17 : FN_M21.UNPK_SK, 'INVOKE');
    }
    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    body.push(...emitUPow255Tail(GH));
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    return body;
  }

  throw new Error(`Unknown FINAL_EVAL(256) variant: '${variant}'`);
}

// =========================================================================
// Core Definitions Builder for Outer M0 = 21 (`buildCoreDefsM21` + `buildRecCoreOpsDefsM21`)
// =========================================================================

export function buildCoreDefsM21({finalEvalVariant = 'looped32'} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defIR = (id, irFn, opts = {}) => defs.push(asm(compileFn(irFn, opts).bytecode, id, 'DEFINE'));

  // 1. MULE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN_M21.MULE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'TOALTSTACK',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'FROMALTSTACK',
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN_M21.UNPK_SK, 'INVOKE',
  );

  // 57. MULE_PK (CashIR Lean-4-certified!)
  defIR(FN_M21.MULE_PK, IR_MULE_PK);

  // 2. SQE: [a0, a1, a2] -> [r0, r1, r2]
  def(FN_M21.SQE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
    'DUP', 'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN_M21.UNPK_SK, 'INVOKE',
  );

  // 3. ADDE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN_M21.ADDE,
    3, 'ROLL', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 4. SUBE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN_M21.SUBE,
    3, 'ROLL', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'SUB', P2, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 5. MULF: [a0, a1, a2, s] -> [r0, r1, r2]
  def(FN_M21.MULF,
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'MUL', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 6..8. UNP_F, UNP_EF, PK_EF (CashIR!)
  defIR(FN_M21.UNP_F, IR_UNP_F);
  defIR(FN_M21.UNP_EF, IR_UNP_EF);
  defIR(FN_M21.PK_EF, IR_PK_EF);

  // 9. MK_POW: [base, nTables] -> [T0..T_{n-1}, base^(16^n)]
  //    Keeps base^(16^n) on top (for n=6: base^(2^24)), powering 25-bit POW25 with ZERO extra tables!
  {
    const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
    def(FN_M21.MK_POW,
      'TOALTSTACK',
      'BEGIN',
        1, 9, 'NUM2BIN', 'OVER', 15, 'TOALTSTACK',
        'BEGIN',
          ...entry,
          'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
        'UNTIL',
        'FROMALTSTACK', 'DROP', 'ROT', 'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
  }

  // 16. POW25: [T0..T5, b24, exp_25bit] -> [T0..T5, b24, base^exp mod P]
  //     Exact for ALL 0 <= exp < 2^25 (W25 Tree 0 H=25, W24 Tree 1 H=24, W23 Tree 2 H=23)!
  //     ZERO squarings; ZERO extra MUL when exp < 2^24 (Tree 1 & Tree 2)!
  {
    const lut9 = (d) => [
      'DUP', 3, 'LSHIFTNUM', 'ADD',
      d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
    ];
    def(FN_M21.POW25,
      'DUP', 20, 'RSHIFTNUM', 16, 'MOD', ...lut9(3),
      'OVER', 16, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
      'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
      'OVER', 8,  'RSHIFTNUM', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
      'OVER', 4,  'RSHIFTNUM', 16, 'MOD', ...lut9(8), 'MUL', P, 'MOD',
      'OVER', 16, 'MOD', ...lut9(9), 'MUL', P, 'MOD',
      'SWAP', 24, 'RSHIFTNUM', 'IF', 'OVER', 'MUL', P, 'MOD', 'ENDIF',
    );
  }

  // 21. OBS (CashIR!): [st, msg] -> [SHA256(st || 0x00 || msg)]
  defIR(FN_M21.OBS, IR_OBS);

  // 10. SQZ_EF: [st] -> [st', c0, c1, c2]
  def(FN_M21.SQZ_EF,
    'BEGIN',
      Uint8Array.of(1), 'CAT', 'SHA256', 'DUP',
      8, 'SPLIT', 8, 'SPLIT', 8, 'SPLIT', 'DROP',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
      '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN',
      'DUP', 'NOT', 'IF', '2DROP', '2DROP', 0, 'ENDIF',
    'UNTIL',
  );

  // 11. CHK_POW: [st, nonce_8B, thresh] -> [st']
  def(FN_M21.CHK_POW,
    'ROT', Uint8Array.of(3), 'CAT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 12. MERKLE_PRUNED (Post-Order DFS, handles any height h <= 31: H = 25, 24, 23!):
  //     [root_32B, height, layer_blob, sibs_blob] -> []
  def(FN_M21.MERKLE_PRUNED,
    -1, 'TOALTSTACK',
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', 384, 'GREATERTHAN', 'IF',
        'SIZE', 6, 'RSHIFTNUM', 5, 'LSHIFTNUM', 'SPLIT',
      'ELSE',
        'SIZE', 'IF', 'TOALTSTACK', 'ELSE', 'DROP', 'ENDIF',
      'ENDIF',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    'OVER', '1ADD', 'ROT', 'ROT', new Uint8Array(0),
    'BEGIN',
      'SWAP', 36, 'SPLIT',
      'SIZE', 'IF',
        'DUP', 4, 'SPLIT', 'DROP',
        'ROT', 4, 'SPLIT',
        'SWAP', 'DUP', B0, 'CAT', 'BIN2NUM',
        'SWAP', 3, 'ROLL', 'XOR', B0, 'CAT', 'BIN2NUM',
        'DUP', 0, 'GREATERTHAN', 'VERIFY',
        0, 'SWAP',
        'DUP', 16, 'RSHIFTNUM', 'IF', 16, 'RSHIFTNUM', 'SWAP', 16, 'ADD', 'SWAP', 'ENDIF',
        'DUP', 8,  'RSHIFTNUM', 'IF', 8,  'RSHIFTNUM', 'SWAP', 8,  'ADD', 'SWAP', 'ENDIF',
        'DUP', 4,  'RSHIFTNUM', 'IF', 4,  'RSHIFTNUM', 'SWAP', 4,  'ADD', 'SWAP', 'ENDIF',
        'DUP', 2,  'RSHIFTNUM', 'IF', 2,  'RSHIFTNUM', 'SWAP', 2,  'ADD', 'SWAP', 'ENDIF',
        'DUP', 1,  'RSHIFTNUM', 'IF', 'SWAP', '1ADD', 'SWAP', 'ENDIF',
        'DROP',
      'ELSE',
        'SWAP', 4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        4, 'PICK',
      'ENDIF',
      0, 'ROT', 5, 'ROLL',
      'BEGIN',
        'SIZE', 4, 'PICK', 5, 'LSHIFTNUM', 'LESSTHAN', 'IF',
          'FROMALTSTACK', 'SIZE', 1, 'GREATERTHAN', 'IF',
            'CAT', 0,
          'ELSE',
            'TOALTSTACK', 1,
          'ENDIF',
        'ELSE',
          1,
        'ENDIF',
      'UNTIL',
      4, 'ROLL',
      4, 'PICK', 4, 'PICK', 'GREATERTHAN', 'IF',
        'BEGIN',
          4, 'PICK', 8, 'PICK', 'MIN', 4, 'PICK', 'SUB',
          'DUP', 'IF',
            'DUP', 5, 'ROLL', 'ADD', 'SWAP',
            'DUP', 5, 'PICK', 'SWAP', 'RSHIFTNUM',
            'SWAP', 1, 'SWAP', 'LSHIFTNUM',
            'DUP', 6, 'ROLL', 'SWAP', 'MOD', 'ADD',
            3, 'ROLL', 'SWAP', 4, 'ROLL',
            'BEGIN',
              32, 'SPLIT',
              3, 'ROLL', 'ROT',
              3, 'PICK', 2, 'MOD', 'IF', 'SWAP', 'ENDIF', 'CAT', 'SHA256',
              'ROT', 1, 'RSHIFTNUM', 'ROT',
              'OVER', '1SUB', 'NOT',
            'UNTIL',
            'SWAP', 'DROP', 'SWAP',
          'ELSE',
            'DROP',
          'ENDIF',
          3, 'PICK', 8, 'PICK', 'NUMEQUAL', 'IF',
            7, 'ROLL', 'DROP',
            7, 'ROLL', 'SWAP', 'CAT', 'SHA256',
            'ROT', 1, 'RSHIFTNUM',
            3, 'ROLL', '1ADD', 'SWAP', 3, 'ROLL', 3, 'ROLL',
          'ENDIF',
          4, 'PICK', 4, 'PICK', 'NUMEQUAL',
        'UNTIL',
      'ENDIF',
      3, 'ROLL', 'DROP',
      2, 'ROLL', 'DROP',
      3, 'PICK', 'SIZE', 'NIP', 'IF',
        'ROT', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL', 0,
      'ELSE',
        3, 'ROLL', 'DROP',
        2, 'ROLL', 'DROP',
        2, 'ROLL', '1ADD', 3, 'ROLL', 'NUMEQUALVERIFY',
        1,
      'ENDIF',
    'UNTIL',
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', -1, 'NUMEQUALVERIFY',
    'EQUALVERIFY',
  );

  // 13. COLSK: [a0, a1, a2] -> [R0, R1, R2]
  def(FN_M21.COLSK,
    'DUP', SHK, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );

  // 14. PAIRK: [R0, R1, R2, xi, v0_pk, v1_pk] -> [R0, R1, R2, out_pk]
  def(FN_M21.PAIRK,
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS_PACKED, 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 4, 'PICK', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 4, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  );

  // 17. QUAD_STEP
  def(FN_M21.QUAD_STEP,
    16, 'SPLIT', 'SWAP',
    8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD', 'TOALTSTACK',
    'SWAP', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD',
    'FROMALTSTACK',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    4, 'PICK', 'LSHIFTNUM', P, 'MOD',
    5, 'PICK', 'MUL',
    'SWAP', 7, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SWAP', 'SUB', P2, 'ADD',
    'ROT', 'LSHIFTNUM', P, 'MOD',
    3, 'PICK', 'MUL', 'ADD', 'FROMALTSTACK', 'ADD',
  );

  // 41. MUL_COL17_PK: [R0, R1, R2, v_pk] -> [prod_pk]
  def(FN_M21.MUL_COL17_PK,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
  );

  // 42. CANON17 (CashIR!)
  defIR(FN_M21.CANON17, IR_CANON17);

  // 54. P_PK: [] -> [P_PACKED]
  def(FN_M21.P_PK, P_PACKED);

  // 15. UNPK_SK (CashIR!)
  defIR(FN_M21.UNPK_SK, IR_UNPK_SK);

  const emitLevelDirect = (ord, pairs, rOff) => {
    const ops = [];
    const baseD = 2 * pairs + rOff;
    ops.push('FROMALTSTACK', baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK');
    for (let m = pairs - 1; m >= 0; m--) {
      const {s, neg} = rotToSignedShift(ROTS[ord][m]);
      ops.push(
        3, 'PICK', ...(s === 0 ? [] : [s, 'LSHIFTNUM', P, 'MOD']),
        ...(neg ? [5, 'ROLL', 6, 'ROLL'] : [6, 'ROLL', 6, 'ROLL']),
        FN_M21.PAIRK, 'INVOKE',
        ...(pairs > 1 ? ['TOALTSTACK'] : []),
      );
    }
    if (pairs > 1) {
      ops.push('2DROP', '2DROP');
      for (let m = 0; m < pairs; m++) ops.push('FROMALTSTACK');
    } else {
      ops.push('TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK');
    }
    return ops;
  };

  // 18. FOLD_T0_BASE_K5
  def(FN_M21.FOLD_T0_BASE_K5,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    12, 'PICK', 'MUL', FN_M21.CANON17, 'INVOKE',
    'SWAP', 13, 'PICK', 'MUL', FN_M21.CANON17, 'INVOKE',
    'SWAP', '2DUP', FN_M21.MULE_PK, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    128, 'SPLIT',
    'SWAP', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    4, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    ...QSH_LIST_K5.flatMap(([s1, s2, s0]) => [s1, s2, s0, 6, 'ROLL', FN_M21.QUAD_STEP, 'INVOKE', 'TOALTSTACK']),
    '2DROP', 'DROP',
    ...Array.from({length: 8}, () => 'FROMALTSTACK'),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
  );

  // 23. FOLD_EXT_K4 (shared by Tree 1 & Tree 2!)
  def(FN_M21.FOLD_EXT_K4,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      96, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      HFN_M21.UNP_PK_CANON, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    ...emitLevelDirect(4, 8, 11),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
    'FROMALTSTACK',
  );

  // 24. PREP_EQ2: [zBlob_48pB] -> [quads(4*p)] (works for M1=16 -> 8 pairs & M2=12 -> 6 pairs!)
  def(FN_M21.PREP_EQ2,
    'BEGIN',
      48, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      '2DUP', FN_M21.MULE_PK, 'INVOKE',
      'DUP', '1ADD', FN_M21.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB', FN_M21.CANON17, 'INVOKE',
      3, 'PICK', 'DUP', 'ADD', 3, 'PICK', 'ADD', FN_M21.P_PK, 'INVOKE', 3, 'MUL', 'ADD', '1SUB', 2, 'PICK', 'DUP', 'ADD', 'SUB', FN_M21.CANON17, 'INVOKE',
      3, 'PICK', 'DUP', 'ADD', 5, 'PICK', 'ADD', FN_M21.P_PK, 'INVOKE', 3, 'MUL', 'ADD', '1SUB', 3, 'PICK', 'DUP', 'ADD', 'SUB', FN_M21.CANON17, 'INVOKE',
      3, 'ROLL', 2, 'LSHIFTNUM', '1ADD', FN_M21.P_PK, 'INVOKE', 2, 'LSHIFTNUM', 'ADD',
      4, 'ROLL', 'DUP', 'ADD', 'SUB', 4, 'ROLL', 'DUP', 'ADD', 'SUB', FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 27. EQ2_STEP
  def(FN_M21.EQ2_STEP,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',
    '2DUP', 'MUL', P, 'MOD',
    3, 'PICK', 2, 'LSHIFTNUM', 2, 'ADD',
    'DUP', 'PICK', 'ROT', 'MUL',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'PICK', 'ADD', FN_M21.CANON17, 'INVOKE',
  );

  // 25. EVAL_EQ_POW_BASE: [quads(4*p), nPairs, u_base] -> [quads(4*p), eq_pk17]
  def(FN_M21.EVAL_EQ_POW_BASE,
    0, 'ROT', 'ROT',
    FN_M21.EQ2_STEP, 'INVOKE',
    'ROT', 'DROP', 'SWAP', '1SUB', 'FROMALTSTACK',
    'BEGIN',
      FN_M21.EQ2_STEP, 'INVOKE',
      'ROT', FN_M21.MULE_PK, 'INVOKE',
      'SWAP', '1SUB', 'DUP', 'NOT', 'SWAP', 'FROMALTSTACK', 'ROT',
    'UNTIL',
    '2DROP',
  );

  // 48. PACK_FP_64: [1,536 B = 64 EFs] -> [c_0..c_63] (reusable for 4 x 1,536 B split chunks OR contiguous 6,144 B!)
  {
    const pack1 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 0, 9, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',
      0, 9, 'NUM2BIN', 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
    ];
    def(FN_M21.PACK_FP_64,
      384, 'SPLIT', 384, 'SPLIT', 384, 'SPLIT',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      4, 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'BEGIN',
          24, 'SPLIT', 'TOALTSTACK',
          ...pack1,
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
        'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
  }

  // 19. PACK_FP(256): [a_final_6144B] -> [c_0..c_255] (binary-tree split -> 4 x PACK_FP_64!)
  def(FN_M21.PACK_FP,
    3072, 'SPLIT', 'TOALTSTACK',
    1536, 'SPLIT', 'TOALTSTACK',
    FN_M21.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', FN_M21.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', 1536, 'SPLIT', 'TOALTSTACK',
    FN_M21.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', FN_M21.PACK_FP_64, 'INVOKE',
  );

  // 20. FINAL_EVAL(256): [c_0..c_255, u] -> [c_0..c_255, u^255, v0, v1, v2]
  def(FN_M21.FINAL_EVAL, ...buildFinalEval256Ops(finalEvalVariant));

  // 22. SQZ_Q_VERIFY: [st, Q, H, qUnique_4kB, map_QB] -> [st'] (works for Q <= 31, H <= 30: Q=24/18/14, H=25/24/23!)
  def(FN_M21.SQZ_Q_VERIFY,
    'SIZE', 4, 'PICK', 'NUMEQUALVERIFY',
    'TOALTSTACK',
    'SIZE', 'DUP', 4, 'MOD', 'NOT', 'VERIFY',
    2, 'RSHIFTNUM', 'DUP', 0, 'GREATERTHAN', 'VERIFY',
    'DUP', 4, 'PICK', 'LESSTHANOREQUAL', 'VERIFY',
    -1, 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      'DUP', 3, 'ROLL', 'GREATERTHAN', 'VERIFY',
      'SWAP', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 3, 'PICK', 'LESSTHAN', 'VERIFY',
    3, 'ROLL', 'DROP',
    Uint8Array.of(0, 0, 0, 0), 0, new Uint8Array(0),
    'BEGIN',
      'DROP',
      5, 'PICK', Uint8Array.of(2), 'CAT', 'OVER', 1, 'NUM2BIN', 'CAT', 'SHA256', 'DUP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'IF',
          1, 'SPLIT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
          B0, 'CAT', 'BIN2NUM',
          'DUP', 5, 'PICK', 'LESSTHAN', 'VERIFY',
          'SWAP', 4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 7, 'PICK', 'MOD',
          6, 'PICK', 3, 'PICK', 2, 'LSHIFTNUM',
          'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
          'NUMEQUALVERIFY',
          'SWAP', 1, 'SWAP', 'LSHIFTNUM', 4, 'NUM2BIN',
          3, 'ROLL', 'OR', 'ROT', 'ROT',
        'ELSE',
          'TOALTSTACK', 'TOALTSTACK', 'DROP', new Uint8Array(0),
        'ENDIF',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', '1ADD', 'FROMALTSTACK',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', 'DROP',
    B0, 'CAT', 'BIN2NUM',
    1, 'ROT', 'LSHIFTNUM', '1SUB', 'NUMEQUALVERIFY',
    '2DROP', 'DROP', 'FROMALTSTACK',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

export function buildRecCoreOpsDefsM21() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 35. UNPF_FAST: [24B] -> [a0, a1, a2]
  def(HFN_M21.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
  );

  // 36. GET_PK17: [blob, byte_off] -> [ef_pk17]
  def(HFN_M21.GET_PK17, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNP_PK_CANON, 'INVOKE');

  // 51. PK17_TO_24: [ef_pk17_canon] -> [24B]
  def(HFN_M21.PK17_TO_24,
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );

  // 56. MULE_RAW: [a_pk, b_pk] -> [unreduced (a*b mod X^3-7)]
  def(HFN_M21.MULE_RAW,
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  );

  // 45. SUB_PK, 46. ADD_PK, 47. ONE_M_PK
  def(HFN_M21.SUB_PK, 'SWAP', FN_M21.P_PK, 'INVOKE', 'ADD', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE');
  def(HFN_M21.ADD_PK, 'ADD', FN_M21.CANON17, 'INVOKE');
  def(HFN_M21.ONE_M_PK, FN_M21.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE');

  // 37. UNP_PK_CANON: [24B] -> [ef_pk17] w/ canonical < P check on all 3 limbs
  def(HFN_M21.UNP_PK_CANON,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT',
    '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN', 'VERIFY',
    ...pk17,
  );

  // 38. UNP_FWD_PK: [blob_24nB] -> [v_0_pk..v_{n-1}_pk]
  def(HFN_M21.UNP_FWD_PK,
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 39. HORNER_BLOB_CANON: [blob_96kB(3), A0(2), A1(1), A2(0)] -> [h_24B]
  //     Exact for 64 cols (1,536 B = 16x96B) AND 32 next cols (768 B = 8x96B)!
  def(HFN_M21.HORNER_BLOB_CANON,
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 96, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT',
        'SWAP', 'TOALTSTACK',
        HFN_M21.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
        FN_M21.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
  );

  // 49. EVAL_EQ_POW_EF: [u_24B, z_blob_24mB] -> [eq0, eq1, eq2] (works for M1=16 & M2=12!)
  def(HFN_M21.EVAL_EQ_POW_EF,
    'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      HFN_M21.UNP_PK_CANON, 'INVOKE',
      'OVER', 'DUP', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      '2DUP', FN_M21.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN_M21.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN_M21.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', FN_M21.UNPK_SK, 'INVOKE',
  );

  // 26. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(FN_M21.SC_DEG2,
    ...pk17,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      2, 'ROLL', 48, 'SPLIT',
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      5, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        6, 'PICK', FN_M21.CHK_POW, 'INVOKE',
      'ENDIF',
      FN_M21.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      ...pk17, 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK',
      24, 'SPLIT',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      'ROT', 2, 'PICK', 'DUP', 'ADD', 'SUB', 'OVER', 'SUB',
      FN_M21.P_PK, 'INVOKE', 3, 'MUL', 'ADD',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      'ROT', 'OVER', FN_M21.MULE_PK, 'INVOKE',
      'ROT', 'ADD',
      FN_M21.CANON17, 'INVOKE',
      FN_M21.MULE_PK, 'INVOKE',
      'ADD', FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
    FN_M21.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
  );

  // 29. SC_DEG9: [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  //     Handles 15-round deg-9 Outer Zerocheck (15 x 216 B = 3,240 B)!
  def(FN_M21.SC_DEG9,
    ...pk17,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      2, 'ROLL', 216, 'SPLIT',
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      FN_M21.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      FN_M21.COLSK, 'INVOKE',
      5, 'ROLL', 24, 'SPLIT', 'SWAP',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
      0, 0, 'ROT',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        HFN_M21.UNP_PK_CANON, 'INVOKE',
        'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
        5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL',
        FN_M21.MUL_COL17_PK, 'INVOKE', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD',
      7, 'ROLL', 'SWAP', 'SUB', FN_M21.P_PK, 'INVOKE', 10, 'MUL', 'ADD', FN_M21.CANON17, 'INVOKE',
      4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'ROLL',
      FN_M21.MUL_COL17_PK, 'INVOKE', 'ADD',
      FN_M21.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      FN_M21.CANON17, 'INVOKE',
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    3, 'ROLL', 'DROP', FN_M21.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
  );

  // 30. EVAL_EQ: [a_24kB, b_24kB] -> [eq_pk17] (works for L=15 -> 360 B!)
  def(FN_M21.EVAL_EQ,
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE',
      '2DUP', FN_M21.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN_M21.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN_M21.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 31. EVAL_SHIFT_T_15 (length-agnostic cyclic +1 mod 2^L shift bijection T): [x_360B, y_360B] -> [t_24B]
  def(FN_M21.EVAL_SHIFT_T_15,
    0, 1, 3, 'ROLL', 3, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE',
      '2DUP', FN_M21.MULE_PK, 'INVOKE',
      'DUP', 'DUP', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB',
      FN_M21.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      5, 'ROLL', HFN_M21.MULE_RAW, 'INVOKE',
      'TOALTSTACK',
      3, 'PICK', 3, 'ROLL', 2, 'PICK', 'SUB', FN_M21.P_PK, 'INVOKE', 'ADD',
      FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'SUB', FN_M21.P_PK, 'INVOKE', 'ADD',
      HFN_M21.MULE_RAW, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'FROMALTSTACK', 'ADD', FN_M21.CANON17, 'INVOKE',
      'SWAP',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', 'ADD', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
  );

  // 33. EVAL_W0_M21 (Outer Non-ZK M0=21: LOG_ROWS=15, N_COLS=64, N_NEXT=32):
  //     Stack in:  [z_504B(5), r_zc_360B(4), r_sh_360B(3), gamma_col_24B(2), beta_sh_24B(1), eta_24B(0)]
  //     Stack out: [w0_0, w0_1, w0_2]
  {
    const sb = new StackBuilder(['z', 'rzc', 'rsh', 'gcol', 'bsh', 'eta']);
    const getZ = (i, name = null) => { sb.pick('z'); sb.op(1, name, i * 24, HFN_M21.GET_PK17, 'INVOKE'); };

    // 1. col_w_gamma = prod_{b=0..5} (1 - z[15+b] + gp * z[15+b])
    sb.push(null, 1);
    sb.pick('gcol'); sb.op(1, null, ...pk24To17);
    for (let b = 0; b < LOG_COLS; b++) {
      getZ(LOG_ROWS + b);
      sb.op(3, b < LOG_COLS - 1 ? 2 : 1,
        'DUP', 2, 'PICK', FN_M21.MULE_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', FN_M21.MULE_PK, 'INVOKE', 'SWAP',
        ...(b < LOG_COLS - 1 ? ['DUP', FN_M21.MULE_PK, 'INVOKE'] : ['DROP']),
      );
    }
    sb.renameTop(1, ['cwG']);

    // 2. col_w_beta = (1 - z[20]) * prod_{b=0..4} (1 - z[15+b] + bp * z[15+b])
    getZ(LOG_ROWS + LOG_COLS - 1);
    sb.op(1, null, HFN_M21.ONE_M_PK, 'INVOKE');
    sb.pick('bsh'); sb.op(1, null, ...pk24To17);
    for (let b = 0; b < LOG_NEXT; b++) {
      getZ(LOG_ROWS + b);
      sb.op(3, b < LOG_NEXT - 1 ? 2 : 1,
        'DUP', 2, 'PICK', FN_M21.MULE_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', FN_M21.MULE_PK, 'INVOKE', 'SWAP',
        ...(b < LOG_NEXT - 1 ? ['DUP', FN_M21.MULE_PK, 'INVOKE'] : ['DROP']),
      );
    }
    sb.renameTop(1, ['cwB']);

    // 3. w0 = eq(r_zc, z[0..15]) * cwG + eta * eq(r_sh, z[0..15]) * cwB
    sb.pick('rzc'); sb.pick('z'); sb.op(1, null, LOG_ROWS * 24, 'SPLIT', 'DROP');
    sb.op(2, null, FN_M21.EVAL_EQ, 'INVOKE');
    sb.roll('cwG'); sb.op(2, 't1', HFN_M21.MULE_RAW, 'INVOKE');

    sb.pick('rsh'); sb.pick('z'); sb.op(1, null, LOG_ROWS * 24, 'SPLIT', 'DROP');
    sb.op(2, null, FN_M21.EVAL_EQ, 'INVOKE');
    sb.roll('cwB'); sb.op(2, null, FN_M21.MULE_PK, 'INVOKE');
    sb.pick('eta'); sb.op(1, null, ...pk24To17);
    sb.op(2, null, HFN_M21.MULE_RAW, 'INVOKE');
    sb.roll('t1'); sb.op(2, ['w0', 'w1', 'w2'], 'ADD', FN_M21.CANON17, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE');

    sb.op(3, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    sb.dropTop(sb.frame.length);
    sb.emit('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN_M21.EVAL_W0_M21, ...sb.finish());
  }

  // 34. EVAL_FINAL_MLE (m_fin = 8: 256 EFs = 6,144 B; canonical < P checked on all 768 limbs!):
  //     [a_final_6144B, alpha_fin_192B] -> [v0, v1, v2]
  //     Max lane after 8 rounds <= 8 * 3 * (P-1)^2 + (P-1) < 24*P^2 < 2^133 << 2^135 (zero overflow!).
  def(FN_M21.EVAL_FINAL_MLE,
    24, 'SPLIT', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    3, 'ROLL', -1, 'TOALTSTACK',
    'BEGIN',
      'SIZE', 192, 'SUB', 'SPLIT',
      'BEGIN',
        'SIZE', 48, 'SUB', 'SPLIT',
        24, 'SPLIT',
        FN_M21.UNP_EF, 'INVOKE',
        6, 'PICK', 'MUL', 'SWAP', 7, 'PICK', 'MUL', 'ADD', 'SWAP', 7, 'PICK', 'MUL', 'ADD',
        'SWAP', FN_M21.UNP_EF, 'INVOKE',
        SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
        'ADD', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',
    -1,
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
      -1, 'TOALTSTACK',
      FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'BEGIN',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL',
        FN_M21.MUL_COL17_PK, 'INVOKE',
        4, 'ROLL', 'ADD', 'TOALTSTACK',
        3, 'PICK', 0, 'LESSTHAN',
      'UNTIL',
      '2DROP', 'DROP',
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'NIP',
    FN_M21.UNPK_SK, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

/**
 * Extract ONLY the 22 `RFN` extra helpers (`58..97`) from `buildRecCpuCoreDefs()`
 * (excluding base `FN`/`HFN` IDs `<= 57` already provided by `CODE_CORE`).
 * Wrapping these inside `FN_M21.LOAD_RECCPU_EXTRAS (55)` keeps them in `CODE_CORE`
 * (`IN 1`) with ZERO `OP_DEFINE` op-cost or ID collision on `IN 0, 1, 2, 4..9`!
 */
export function buildRecCpuCoreExtrasOnly() {
  const full = buildRecCpuCoreDefs();
  const {defs} = parseProgramDefs(full);
  const extras = [];
  for (const d of defs) {
    if (d.id >= 58) {
      let bodyLen = 0;
      for (const t of d.body) bodyLen += t.bytes.length;
      const body = new Uint8Array(bodyLen);
      let p = 0;
      for (const t of d.body) { body.set(t.bytes, p); p += t.bytes.length; }
      extras.push(asm(body, d.id, 'DEFINE'));
    }
  }
  return Uint8Array.from(extras.flatMap((x) => [...x]));
}

// =========================================================================
// Hierarchical `CODE_CORE` (`blob1`) Builder w/ `compact_v2.mjs` (`0..9` Global IDs!)
// =========================================================================

/**
 * Build the complete shared `CODE_CORE` (`blob1`) for outer `M0 = 21`:
 *   - `hierarchical = true`:
 *       * Assigns top 10 hottest global kernels (`HOT_GLOBAL_ORDER`) to `GLOBAL_ONE_BYTE_IDS = 0..9`
 *       * Assigns all remaining `CODE_CORE` kernels to Tier 2 (`17..57`), vacating `10..16` completely
 *         for per-input blobs (`blob_gkr4` on `IN 2`, `blob_reccpu_air` on `IN 3`)!
 *       * Remaps `recCpuCoreExtras` (`58..97`) cleanly through `coreIdMap` and wraps in `LOAD_RECCPU_EXTRAS`!
 *       * Compacts `CODE_CORE` via `compactProgramV2` while pinning all exported kernel IDs (`<= 9,600 B`)!
 */
export function buildCodeCoreM21({
  finalEvalVariant = 'looped32',
  includeRecCpuExtras = true,
  dispatchTail = new Uint8Array(0),
  hierarchical = true,
  compact = true,
  compactMode = 'density',
  maxOpDeltaPerByte = 300,
} = {}) {
  const coreRaw = buildCoreDefsM21({finalEvalVariant});
  const recOpsRaw = buildRecCoreOpsDefsM21();
  const baseRaw = Uint8Array.from([...coreRaw, ...recOpsRaw]);

  const parsed = parseProgramDefs(baseRaw);
  const baseIds = parsed.defs.map((d) => d.id);

  // Build coreIdMap: origId -> mappedId
  const coreIdMap = new Map();
  if (hierarchical) {
    // Tier 0: 0..9 for HOT_GLOBAL_ORDER
    for (let i = 0; i < HOT_GLOBAL_ORDER.length; i++) {
      coreIdMap.set(HOT_GLOBAL_ORDER[i], GLOBAL_ONE_BYTE_IDS[i]);
    }
    // Tier 2: 17..57 (100% disjoint from 0..9, 10..16, and 58..127!)
    const used = new Set([...coreIdMap.values(), ...LOCAL_ONE_BYTE_POOL]);
    const freeTier2 = [];
    for (let x = 17; x <= 57; x++) if (!used.has(x)) freeTier2.push(x);
    let ti = 0;
    for (const id of baseIds) {
      if (!coreIdMap.has(id)) {
        if (ti >= freeTier2.length) throw new Error('buildCodeCoreM21: exhausted Tier-2 IDs 17..57');
        coreIdMap.set(id, freeTier2[ti++]);
      }
    }
    if (includeRecCpuExtras) {
      if (ti >= freeTier2.length) throw new Error('buildCodeCoreM21: no free Tier-2 ID for LOAD_RECCPU_EXTRAS');
      coreIdMap.set(FN_M21.LOAD_RECCPU_EXTRAS, freeTier2[ti++]);
    }
  } else {
    for (const id of baseIds) coreIdMap.set(id, id);
    if (includeRecCpuExtras) coreIdMap.set(FN_M21.LOAD_RECCPU_EXTRAS, FN_M21.LOAD_RECCPU_EXTRAS);
  }

  // Remap base defs + optional dispatchTail
  const mappedBase = remapExternalCalls(baseRaw, coreIdMap);
  const mappedTail = dispatchTail.length > 0 ? remapExternalCalls(dispatchTail, coreIdMap) : new Uint8Array(0);

  // Build lazy LOAD_RECCPU_EXTRAS def (remapped through coreIdMap & density-compacted via compact_v2!)
  let extrasDef = new Uint8Array(0);
  let extrasBodyBytes = 0;
  let extrasRawBytes = 0;
  if (includeRecCpuExtras) {
    const extrasRaw = buildRecCpuCoreExtrasOnly();
    const extrasMapped = remapExternalCalls(extrasRaw, coreIdMap);
    extrasRawBytes = extrasMapped.length;
    let extrasFinal = extrasMapped;
    if (compact) {
      const extParsed = parseProgramDefs(extrasMapped);
      const extOrigIds = new Set(extParsed.defs.map((d) => d.id));
      const extPinned = new Set([
        ...coreIdMap.values(), ...extOrigIds, ...LOCAL_ONE_BYTE_POOL,
        -1, -2, -3,
      ]);
      const extCmp = compactProgramV2(extrasMapped, {
        pinnedIds: extPinned,
        localOneBytePool: [],
        mode: 'density',
        maxOpDeltaPerByte: 400,
        minSave: 6,
        maxOutlines: 40,
        skipLoops: true,
      });
      // Relocate any outlined helpers inside recCpuExtras to negative IDs -60..-127 (disjoint from CODE_CORE -20..-59 & AIR 10..127!)
      const extCmpParsed = parseProgramDefs(extCmp.bytecode);
      const extFix = new Map();
      let negE = -60;
      for (const d of extCmpParsed.defs) {
        if (!extOrigIds.has(d.id)) {
          extFix.set(d.id, negE--);
        }
      }
      extrasFinal = extFix.size > 0 ? remapExternalCalls(extCmp.bytecode, extFix) : extCmp.bytecode;
    }
    extrasBodyBytes = extrasFinal.length;
    extrasDef = asm(extrasFinal, coreIdMap.get(FN_M21.LOAD_RECCPU_EXTRAS), 'DEFINE');
  }

  const uncompacted = Uint8Array.from([...mappedBase, ...extrasDef, ...mappedTail]);

  // Compact base defs (keep LOAD_RECCPU_EXTRAS & dispatchTail intact so lazy body stays untouched!)
  let compactedBase = mappedBase;
  let compactStats = null;
  if (compact) {
    const pinnedIds = new Set([
      ...coreIdMap.values(),
      ...LOCAL_ONE_BYTE_POOL, // NEVER steal 10..16 from downstream blobs!
      -1, -2, -3,
    ]);
    // Freeze hot inner-loop kernels so compaction never adds op-cost inside tight loops!
    const hotFreezeOrig = [
      FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
      HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
      FN_M21.UNP_F, FN_M21.OBS, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
      FN_M21.POW25, FN_M21.FINAL_EVAL, FN_M21.MERKLE_PRUNED,
    ];
    const frozenOrigIds = new Set(hotFreezeOrig.map((id) => coreIdMap.get(id)).filter((x) => x !== undefined));
    const res = compactProgramV2(mappedBase, {
      pinnedIds,
      globalIds: hierarchical ? new Set(GLOBAL_ONE_BYTE_IDS) : new Set(),
      localOneBytePool: [], // outlined helpers in CODE_CORE use 2-byte negative IDs (never touch 10..16 or 58..127!)
      frozenOrigIds,
      mode: compactMode,
      maxOpDeltaPerByte,
      minSave: 8,
      maxOutlines: 40,
      skipLoops: true,
    });
    // Move ALL outlined helpers in CODE_CORE into negative Tier-2 (-20..-127) so 17..127 stay 100% clean!
    const parsedCmp = parseProgramDefs(res.bytecode);
    const origMappedSet = new Set(coreIdMap.values());
    const fixMap = new Map();
    let negId = -20;
    const usedAfter = new Set([...origMappedSet, ...LOCAL_ONE_BYTE_POOL, -1, -2, -3]);
    for (const d of parsedCmp.defs) {
      if (!origMappedSet.has(d.id)) {
        while (usedAfter.has(negId)) negId--;
        fixMap.set(d.id, negId);
        usedAfter.add(negId);
        negId--;
      }
    }
    compactedBase = fixMap.size > 0 ? remapExternalCalls(res.bytecode, fixMap) : res.bytecode;
    compactStats = {
      rawBaseBytes: mappedBase.length,
      compactedBaseBytes: compactedBase.length,
      savedBytes: mappedBase.length - compactedBase.length,
      outlinesAdded: res.outlinesAdded,
    };
  }

  const blob = Uint8Array.from([...compactedBase, ...extrasDef, ...mappedTail]);
  const allDefinedIds = new Set(parseProgramDefs(blob).defs.map((d) => d.id));

  // Helper accessor `id(origId)` -> final ID in `blob`
  const id = (origId) => {
    const v = coreIdMap.get(origId);
    if (v === undefined) throw new Error(`buildCodeCoreM21: unknown origId ${origId}`);
    return v;
  };

  return {
    blob,
    bytes: blob.length,
    rawTotalBytes: uncompacted.length,
    coreDefsBytes: coreRaw.length,
    recOpsBytes: recOpsRaw.length,
    extrasBodyBytes,
    extrasDefBytes: extrasDef.length,
    dispatchTailBytes: mappedTail.length,
    coreIdMap,
    allDefinedIds,
    id,
    compactStats,
    hierarchical,
    finalEvalVariant,
  };
}

/**
 * Adapt Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`) to run cleanly on top of hierarchical
 * `CODE_CORE` (`0..9` global IDs, `10..16` local 1-byte pool!) WITHOUT touching `gkr4_cashvm.mjs`!
 */
export function adaptGkr4BlobForCore(coreInfo, {logLeaves = 15, profile = null, maxOpDeltaPerByte = 250} = {}) {
  const {blob: gkrRaw, geometry} = buildGkr4Blob({logLeaves});
  if (!coreInfo.hierarchical) {
    return {blob: gkrRaw, rawBytes: gkrRaw.length, entryId: GFN.GKR4_VERIFY, geometry};
  }
  // Only remap GKR4's actual imported CODE_CORE IDs + move local SQZ_EF_PK (0) to 69!
  const gkrCoreImports = [FN_M21.UNP_F, FN_M21.SQZ_EF, FN_M21.OBS, HFN_M21.UNP_PK_CANON, FN_M21.CANON17, HFN_M21.PK17_TO_24, FN_M21.P_PK, HFN_M21.MULE_RAW, FN_M21.MULE_PK];
  const gkrMap = new Map([[0, 69]]);
  for (const cid of gkrCoreImports) gkrMap.set(cid, coreInfo.id(cid));
  const gkrMapped = remapExternalCalls(gkrRaw, gkrMap);
  const pinnedIds = new Set([...coreInfo.allDefinedIds, GFN.GKR4_VERIFY, -1, -2]);
  const res = compactProgramV2(gkrMapped, {
    pinnedIds,
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool: [...LOCAL_ONE_BYTE_POOL],
    profile,
    mode: 'density',
    maxOpDeltaPerByte,
    minSave: 4,
    maxOutlines: 40,
    skipLoops: false,
  });
  return {
    blob: res.bytecode,
    rawBytes: gkrRaw.length,
    savedBytes: gkrRaw.length - res.bytecode.length,
    entryId: GFN.GKR4_VERIFY,
    oneByteAssigned: res.oneByteAssigned,
    geometry,
  };
}

/**
 * Adapt Wave 1A `reccpu_air_cashvm.mjs` (`LOG_ROWS = 15`) to run cleanly on top of hierarchical
 * `CODE_CORE` (`0..9` global IDs, `10..16` local 1-byte pool!) WITHOUT touching `reccpu_air_cashvm.mjs`!
 */
export function adaptRecCpuAirBlobForCore(coreInfo, {romHash, logRows = LOG_ROWS, entryId = 98} = {}) {
  if (!coreInfo.hierarchical) {
    const blob = buildRecCpuAirBlob({romHash, logRows, compact: true, entryId});
    return {blob, rawBytes: blob.length, entryId};
  }
  // Build raw with 0..9 reserved so runtime hPushId uses 124, then remap ONLY reccpu_air's 11 core imports
  // (never touching local MUL_HPUSH=16!) plus 124 -> 13 (1-byte local ID!), then compact with compact_v2!
  const raw = buildRecCpuAirBlob({
    romHash,
    logRows,
    compact: false,
    reservedIds: new Set(GLOBAL_ONE_BYTE_IDS),
    entryId,
  });
  const airCoreImports = [
    FN_M21.COLSK, FN_M21.UNPK_SK, HFN_M21.UNPF_FAST, FN_M21.CANON17,
    HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.ONE_M_PK, HFN_M21.PK17_TO_24,
    FN_M21.P_PK, HFN_M21.MULE_RAW, FN_M21.MULE_PK,
  ];
  const combinedMap = new Map([[124, 13]]);
  for (const cid of airCoreImports) combinedMap.set(cid, coreInfo.id(cid));
  const mapped = remapExternalCalls(raw, combinedMap);

  // Pin all CODE_CORE IDs, RFN extras (58..97), runtime hPushId (13), MUL_HPUSH (16), entryId (98)
  const rfnExtrasIds = [58, 59, 60, 61, 62, 63, 64, 65, 68, 76, 80, 84, 85, 87, 88, 89, 90, 93, 94, 95, 96, 97];
  const pinnedIds = new Set([
    ...coreInfo.allDefinedIds,
    ...rfnExtrasIds,
    13, 16, entryId, 99, 125, 126, 127, -1, -2, -3,
  ]);
  // Freeze hot DM-GL16 / AIR local helpers (identical to reccpu_air_cashvm.mjs!)
  const frozenOrigIds = new Set([16, 70, 71, 72, 73, 74, 75, 69, 77, 78, 79, 67, 66, 83, 86, 91, 92]);
  const res = compactProgramV2(mapped, {
    pinnedIds,
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool: [10, 11, 12, 14, 15], // 5 free 1-byte local IDs (13=hPush, 16=MUL_HPUSH)!
    frozenOrigIds,
    mode: 'density',
    minSave: 6,
    maxOutlines: 3,
    skipLoops: true,
  });
  return {
    blob: res.bytecode,
    rawBytes: raw.length,
    savedBytes: raw.length - res.bytecode.length,
    entryId,
    oneByteAssigned: res.oneByteAssigned,
  };
}

// =========================================================================
// Pure-JS Reference Functions for Outer M0 = 21 (Bit-Exact Verification)
// =========================================================================

export function evalW0M21JS(z, rZc, rSh, gammaCol, betaSh, eta) {
  if (z.length !== M0) throw new Error(`evalW0M21JS: z.length=${z.length} != ${M0}`);
  if (rZc.length !== LOG_ROWS || rSh.length !== LOG_ROWS) {
    throw new Error(`evalW0M21JS: rZc/rSh length != ${LOG_ROWS}`);
  }
  const om = (v) => efSub(efOne(), v);
  const zRow = z.slice(0, LOG_ROWS);
  const zCol = z.slice(LOG_ROWS, M0);

  let colWGamma = efOne(), gp = gammaCol;
  for (let b = 0; b < LOG_COLS; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(zCol[b]), efMul(gp, zCol[b])));
    gp = efSq(gp);
  }

  let colWBeta = om(zCol[LOG_COLS - 1]), bp = betaSh;
  for (let b = 0; b < LOG_NEXT; b++) {
    colWBeta = efMul(colWBeta, efAdd(om(zCol[b]), efMul(bp, zCol[b])));
    bp = efSq(bp);
  }

  return efAdd(
    efMul(evalEqJS(rZc, zRow), colWGamma),
    efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta)),
  );
}

export function foldLeafBaseK5M21JS(leafBytes, leafIdx, alphas0) {
  let yBaseInv = fPow(W30_INV, leafIdx);
  const w5Inv = fInv(twoAdicGen(K0));
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(LEAF0_ELEMS / 2);
  for (let m = 0; m < LEAF0_ELEMS / 2; m++) {
    const v0 = readU64le(leafBytes, 16 * m);
    const v1 = readU64le(leafBytes, 16 * m + 8);
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(w5Inv, bitrev(m, K0 - 1));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = fInv(twoAdicGen(K0 - s));
    const halfAs = efScale(alphas0[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, K0 - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

export function foldLeafEFM21JS(leafBytes, leafIdx, alphas, logN) {
  const k = alphas.length;
  const n = 1 << k;
  const wInvN = fInv(twoAdicGen(logN));
  let yBaseInv = fPow(wInvN, leafIdx);
  const cur = Array.from({length: n}, (_, i) => readEF(leafBytes, 24 * i));
  for (let s = 0; s < k; s++) {
    const pairs = 1 << (k - 1 - s);
    const wInv = fInv(twoAdicGen(k - s));
    const halfAs = efScale(alphas[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, k - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

/** Reference `FINAL_EVAL(256)`: returns `{uPow255, val}` where `val = sum_{i=0}^{255} c_i * u^(255-i)`. */
export function evalFinalPolyRevJS(coeffs256, u) {
  if (coeffs256.length !== FINAL_LEN) throw new Error(`evalFinalPolyRevJS: expected ${FINAL_LEN} coeffs`);
  let acc = efZero();
  for (let i = 0; i < FINAL_LEN; i++) {
    acc = efAdd(efScale(acc, u), coeffs256[i]);
  }
  return {uPow255: fPow(u, FINAL_LEN - 1), val: acc};
}

/**
 * Generate `k` sorted leaf indices in `[0, 2^height - 1]` achieving the EXACT mathematical
 * worst-case pruned Merkle sibling count `maxSibs(height, k)`!
 */
export function buildWorstCaseMerkleIndices(height, k) {
  const b = Math.ceil(Math.log2(Math.max(2, k)));
  const shift = height - b;
  const indices = [];
  for (let i = 0; i < k; i++) {
    const prefix = bitrev(i, b);
    const low = ((i * 2654435761) >>> 0) & ((1 << shift) - 1);
    indices.push(((prefix << shift) | low) >>> 0);
  }
  indices.sort((a, b2) => a - b2);
  return indices;
}

/**
 * Sparse Merkle tree builder for arbitrary height `H <= 30` (works instantaneously at H=25 = 33.5M leaves!)
 * producing `{root, sibs, sibsBlob, layerBlob}` in exact Post-Order DFS order matching CashVM `MERKLE_PRUNED`!
 */
export function buildPrunedMerkleFixture(height, sortedIndices, leafHashes) {
  if (sortedIndices.length !== leafHashes.length || sortedIndices.length === 0) {
    throw new Error('buildPrunedMerkleFixture: mismatched or empty leaves');
  }
  for (let i = 1; i < sortedIndices.length; i++) {
    if (sortedIndices[i] <= sortedIndices[i - 1]) {
      throw new Error('buildPrunedMerkleFixture: indices must be strictly ascending');
    }
  }
  const empty = new Array(height + 1);
  empty[0] = sha256(Buffer.from(`bch-reccpu-m21-empty-h${height}`));
  for (let d = 0; d < height; d++) empty[d + 1] = sha256(empty[d], empty[d]);

  const nodes = Array.from({length: height + 1}, () => new Map());
  for (let i = 0; i < sortedIndices.length; i++) {
    nodes[0].set(sortedIndices[i], leafHashes[i]);
  }
  for (let lvl = 0; lvl < height; lvl++) {
    const parents = new Set();
    for (const idx of nodes[lvl].keys()) parents.add(idx >>> 1);
    for (const p of parents) {
      const l = nodes[lvl].get(p * 2) ?? empty[lvl];
      const r = nodes[lvl].get(p * 2 + 1) ?? empty[lvl];
      nodes[lvl + 1].set(p, sha256(l, r));
    }
  }
  const root = nodes[height].get(0);

  // Extract Post-Order DFS siblings matching CashVM MERKLE_PRUNED 100%
  const sibs = [];
  const stack = [];
  for (let k = 0; k < sortedIndices.length; k++) {
    let idx = sortedIndices[k];
    const stopLvl = k + 1 < sortedIndices.length
      ? 31 - Math.clz32((idx ^ sortedIndices[k + 1]) >>> 0)
      : height;
    let lvl = 0;
    while (lvl < stopLvl) {
      const savedLvl = stack.length > 0 ? stack[stack.length - 1] : height + 1;
      const target = Math.min(stopLvl, savedLvl);
      while (lvl < target) {
        const sib = nodes[lvl].get(idx ^ 1) ?? empty[lvl];
        sibs.push(sib);
        idx >>>= 1;
        lvl++;
      }
      if (lvl === savedLvl) {
        stack.pop();
        idx >>>= 1;
        lvl++;
      }
    }
    if (k + 1 < sortedIndices.length) stack.push(stopLvl);
  }

  const sibsBlob = Uint8Array.from(Buffer.concat(sibs));
  const layerBlob = Uint8Array.from(Buffer.concat(
    sortedIndices.map((idx, i) => Buffer.concat([u32le(idx), leafHashes[i]])),
  ));
  return {root, sibs, sibsBlob, layerBlob};
}

// =========================================================================
// Reusable Shard Verification Scripts (for Real Patched-libauth Benchmarking!)
// =========================================================================

/**
 * Build a complete `TREE-0` shard verification script (`H=25`, `K0=5`, `M1=16`, `W30_INV`, `256 B` leaves):
 *   Stack in:  [rt0(32), alphas0(120), z1(384), gamma0(24), gpInit(24), qSlice(4k), leaves(256k), sibs(32s), expSumS(24), expSumW(24)]
 *   Stack out: [1] (verified bit-exact, 0 stack leaks!)
 */
export function buildTree0ShardOps(coreInfo) {
  const F = (orig) => coreInfo.id(orig);
  // Input stack: [rt0(9), alphas0(8), z1(7), gamma0(6), gpInit(5), qSlice(4), leaves(3), sibs(2), expSumS(1), expSumW(0)]
  return [
    // Save expSumS, expSumW on altstack? Keep them cleanly at bottom via TOALTSTACK!
    // Actually reorganize inputs cleanly:
    // Start: [expSumS(9), expSumW(8), rt0(7), alphas0(6), z1(5), gamma0(4), gpInit(3), qSlice(2), leaves(1), sibs(0)]
    // 1. Build Merkle layerBlob = concat(u32le(idx) || sha256(leaf_256B))
    new Uint8Array(0), 2, 'PICK', 4, 'PICK',            // [..., qSlice, leaves, sibs, acc="", leaves, qSlice]
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', LEAF0_BYTES, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',             // [..., rt0(8), alphas0(7), z1(6), gamma0(5), gpInit(4), qSlice(3), leaves(2), sibs(1), layerBlob(0)]
    8, 'ROLL', TREE0_H, 'ROT', 3, 'ROLL',               // [..., alphas0(6), z1(5), gamma0(4), gpInit(3), qSlice(2), leaves(1), rt0, H=25, layerBlob, sibs]
    F(FN_M21.MERKLE_PRUNED), 'INVOKE',                  // [expSumS(7), expSumW(6), alphas0(5), z1(4), gamma0(3), gpInit(2), qSlice(1), leaves(0)]

    // 2. Pack gamma0 & gpInit and save copies for sumW & sumS
    3, 'ROLL', ...pk24To17,
    3, 'ROLL', ...pk24To17,                             // [expSumS(7), expSumW(6), alphas0(5), z1(4), qSlice(3), leaves(2), g0(1), gp(0)]
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',                 // alt: [gp, g0]

    // 3. MK_POW(W30_INV, 6) -> [T0..T5, b24] (7 items!)
    W30_INV, 6, F(FN_M21.MK_POW), 'INVOKE',
    // Compute yBaseInv = W30_INV^idx for each idx -> push onto altstack above sentinel -1
    -1, 'TOALTSTACK',
    10, 'PICK',                                         // qSlice
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', F(FN_M21.POW25), 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    // Compute u_base = (W30_INV^((2^25 - idx) mod 2^25))^32 = W25^idx -> pack as 9B entries in uBlob
    new Uint8Array(0), 'TOALTSTACK',
    10, 'PICK',                                         // qSlice
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 'IF', 1 << TREE0_H, 'SWAP', 'SUB', 'ENDIF',
      F(FN_M21.POW25), 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    // Drop [T0..T5, b24] (7 items)
    '2DROP', '2DROP', '2DROP', 'DROP',
    // Stack: [expSumS(7), expSumW(6), alphas0(5), z1(4), qSlice(3), leaves(2), g0(1), gp(0)]
    // alt (top->bot): [uBlob, ybi_{k-1}..ybi_0, -1, g0, gp]
    'FROMALTSTACK',                                     // uBlob
    // 4. Compute sumW = sum gp * eq(pow_16(u_base), z1) and verify == expSumW!
    // Save [g0, gp, acc=0, uBlob] on altstack:
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    // Stack: [expSumS(5), expSumW(4), alphas0(3), z1(2), qSlice(1), leaves(0)]
    'SWAP', 'DROP',                                     // drop qSlice -> [expSumS(4), expSumW(3), alphas0(2), z1(1), leaves(0)]
    'SWAP', F(FN_M21.PREP_EQ2), 'INVOKE',               // pushes 32 packed items (M1=16 -> 8 pairs)!
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', M1 / 2, 'SWAP',
      F(FN_M21.EVAL_EQ_POW_BASE), 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', F(FN_M21.MULE_PK), 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', F(HFN_M21.MULE_RAW), 'INVOKE', 'ADD', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',                             // drop empty uBlob
    'FROMALTSTACK', F(FN_M21.CANON17), 'INVOKE',        // sumW_pk
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',     // drop gp, g0
    'TOALTSTACK',                                       // alt top: sumW_pk
    // Drop 2*M1 = 32 PREP_EQ2 items
    2 * M1, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    // Stack: [expSumS(3), expSumW(2), alphas0(1), leaves(0)]
    'FROMALTSTACK', F(HFN_M21.PK17_TO_24), 'INVOKE',
    3, 'ROLL', 'EQUALVERIFY',                           // expSumW checked!

    // 5. Compute sumS = INV_32 * sum gp * FOLD_T0_BASE_K5(leaf, ybi) and verify == expSumS!
    // Stack: [expSumS(2), alphas0(1), leaves(0)] | alt: [ybi_{k-1}..ybi_0, -1, g0, gp]
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', LEAF0_BYTES, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                     // drop empty & -1 sentinel
    'FROMALTSTACK', 'FROMALTSTACK',                     // [..., g0, gp]
    INV_32, 'MUL', F(FN_M21.CANON17), 'INVOKE', 'SWAP', // [..., gp*INV_32, g0]
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',        // alt: [acc=0, gp', g0]
    // Roll alphas0 to top (depth = 2*k + 1 = DEPTH - 2!)
    'DEPTH', 2, 'SUB', 'ROLL',
    24, 'SPLIT', 'SWAP', F(FN_M21.UNP_EF), 'INVOKE', ...pk17, 'SWAP',
    24, 'SPLIT', 'SWAP', F(FN_M21.UNP_EF), 'INVOKE', ...pk17, 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', F(FN_M21.UNP_EF), 'INVOKE', F(FN_M21.COLSK), 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    'BEGIN',
      12, 'ROLL', 12, 'ROLL', F(FN_M21.FOLD_T0_BASE_K5), 'INVOKE',
      F(FN_M21.CANON17), 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', F(FN_M21.MULE_PK), 'INVOKE', 'TOALTSTACK',
      'ROT', F(HFN_M21.MULE_RAW), 'INVOKE', 'ADD', 'TOALTSTACK',
      11, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', F(FN_M21.CANON17), 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    F(HFN_M21.PK17_TO_24), 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
}

/**
 * Build a complete `TREE-1` shard verification script (`H=24`, `K1=4`, `M2=12`, `W28_INV`, `384 B` leaves):
 *   Stack in:  [expSumS(9), expSumW(8), rt1(7), alphas1(6), z2(5), gamma1(4), gpInit(3), qSlice(2), leaves(1), sibs(0)]
 *   Stack out: [1] (verified bit-exact, 0 stack leaks!)
 */
export function buildTree1ShardOps(coreInfo) {
  const F = (orig) => coreInfo.id(orig);
  return [
    new Uint8Array(0), 2, 'PICK', 4, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', LEAF1_BYTES, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    8, 'ROLL', TREE1_H, 'ROT', 3, 'ROLL',
    F(FN_M21.MERKLE_PRUNED), 'INVOKE',

    3, 'ROLL', ...pk24To17,
    3, 'ROLL', ...pk24To17,
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',

    W28_INV, 6, F(FN_M21.MK_POW), 'INVOKE',
    -1, 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', F(FN_M21.POW25), 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    new Uint8Array(0), 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 'IF', 1 << TREE1_H, 'SWAP', 'SUB', 'ENDIF',
      F(FN_M21.POW25), 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK',

    // sumW (M2 = 12 -> 6 pairs)
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    'SWAP', 'DROP',
    'SWAP', F(FN_M21.PREP_EQ2), 'INVOKE',
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', M2 / 2, 'SWAP',
      F(FN_M21.EVAL_EQ_POW_BASE), 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', F(FN_M21.MULE_PK), 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', F(HFN_M21.MULE_RAW), 'INVOKE', 'ADD', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', F(FN_M21.CANON17), 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    2 * M2, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', F(HFN_M21.PK17_TO_24), 'INVOKE',
    3, 'ROLL', 'EQUALVERIFY',

    // sumS = INV_16 * sum gp * FOLD_EXT_K4(leaf, ybi)
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', LEAF1_BYTES, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
    INV_16, 'MUL', F(FN_M21.CANON17), 'INVOKE', 'SWAP',
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
    'DEPTH', 2, 'SUB', 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', F(FN_M21.UNP_EF), 'INVOKE', F(FN_M21.COLSK), 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    'BEGIN',
      13, 'ROLL', 13, 'ROLL', F(FN_M21.FOLD_EXT_K4), 'INVOKE',
      'DROP',                                           // drop free u_inv (unused in Tree 1!)
      F(FN_M21.CANON17), 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', F(FN_M21.MULE_PK), 'INVOKE', 'TOALTSTACK',
      'ROT', F(HFN_M21.MULE_RAW), 'INVOKE', 'ADD', 'TOALTSTACK',
      12, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', F(FN_M21.CANON17), 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    F(HFN_M21.PK17_TO_24), 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
}

/**
 * Build a complete `TREE-2` shard verification script (`H=23`, `K2=4`, `m_fin=8`, `W27_INV`, `384 B` leaves):
 *   Stack in:  [aFinal(6144), rt2(32), alphas2(96), qSlice(4k), leaves(384k), sibs(32s)]
 *   Stack out: [1] (verifies Merkle + 7x FOLD_EXT_K4 + PACK_FP(256) + 7x FINAL_EVAL(256), 0 stack leaks!)
 */
export function buildTree2ShardOps(coreInfo) {
  const F = (orig) => coreInfo.id(orig);
  // Stack in: [aFinal(5), rt2(4), alphas2(3), qSlice(2), leaves(1), sibs(0)]
  return [
    // Save aFinal on altstack? Better: keep aFinal at bottom of main stack (depth 5)!
    new Uint8Array(0), 2, 'PICK', 4, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', LEAF2_BYTES, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    5, 'ROLL', TREE2_H, 'ROT', 3, 'ROLL',
    F(FN_M21.MERKLE_PRUNED), 'INVOKE',                  // [aFinal(3), alphas2(2), qSlice(1), leaves(0)]

    // Save alphas2 on altstack, compute ybi = W27_INV^idx for each query
    2, 'ROLL', 'TOALTSTACK',                            // alt: [alphas2]
    -1, 'TOALTSTACK',
    W27_INV, 6, F(FN_M21.MK_POW), 'INVOKE',
    8, 'PICK',                                          // qSlice
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', F(FN_M21.POW25), 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP', 'DROP',          // drop rem & [T0..T5, b24]
    'NIP',                                              // drop qSlice -> [aFinal(1), leaves(0)]
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', LEAF2_BYTES, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                     // [aFinal, "", (ybi, leaf) x k]
    'FROMALTSTACK',                                     // alphas2
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', F(FN_M21.UNP_EF), 'INVOKE', F(FN_M21.COLSK), 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    -1, 'TOALTSTACK',
    'BEGIN',
      13, 'ROLL', 13, 'ROLL',
      F(FN_M21.FOLD_EXT_K4), 'INVOKE',
      'TOALTSTACK', F(FN_M21.UNPK_SK), 'INVOKE', 'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      12, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    // Clean everything except aFinal at bottom of stack (DEPTH == 1)!
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    F(FN_M21.PACK_FP), 'INVOKE',                        // pushes c_0..c_255 (256 items!)
    'BEGIN',
      'FROMALTSTACK',                                   // u_inv
      F(FN_M21.FINAL_EVAL), 'INVOKE',                   // [..., u_inv^255, v0, v1, v2]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',   // [..., u_inv^255, v0, v1, v2, f0, f1, f2]
      6, 'ROLL', INV_16, 'MUL', P, 'MOD', F(FN_M21.MULF), 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    // Drop 256 packed coeffs (128 x 2DROP loop!)
    128, 'BEGIN', 'ROT', 'DROP', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
}
