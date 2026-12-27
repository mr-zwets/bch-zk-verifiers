// CashVM (BCH-2026) Core Kernel Library (`CODE_CORE` on IN 1) for `whir-m2-blake3-v2` (B2):
//   - Tier-0 Global 1-Byte IDs (GID 0..9) pinned identically across CODE_CORE, CODE_AIR, CODE_GKR4
//   - Local 1-Byte Pool (10..16) 100% VACATED for downstream lazy blobs (CODE_AIR on IN 2, CODE_GKR4 on IN 3)
//   - FOLD_T0_BASE_K6: 16 QUAD_STEP + 4-level unreduced PAIRK (BIAS = 54*P^2, max lane < 100*P^2 < 128*P^2 = 2^135!)
//   - FOLD_EXT_K4: 4-level unreduced PAIRK for Tree 1 (K1=4, 16 EF + 16B salt, g^64 coset -> free u1_inv!)
//   - MERKLE_PRUNED_N: multi-buffer Post-Order DFS pruned Merkle verifier (H=23, 1/2/3 buffers!)
//   - EVAL_W0_V2: single-pass EXPAND_EQ(7) + COLSK factored Horner for witPart + blk0 + blk1 + blk2 + blk3!
//   - PACK_FP_64 + PACK_FP(256) + FINAL_EVAL(256) ('looped32') + EVAL_FINAL_MLE(256)
//   - POW23 (6-table 23-bit LUT, ZERO squarings), SQZ_Q_VERIFY, SC_DEG9, SC_DEG2, HORNER_BLOB_CANON
import {asm} from './asm.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  UNP_F as IR_UNP_F, UNP_EF as IR_UNP_EF, PK_EF as IR_PK_EF,
} from '../../../cashir/kernels/whir_kernels.mjs';
import {
  GID, P, SL, SHL, P_PACKED, pk17, pk24To17, buildTier0GlobalDefs,
} from './air_v2.mjs';
import {
  LOG_ROWS, LOG_COLS, K0, K1, M0, M1, M_FINAL, TREE0_H, TREE1_H,
  LEAF0_ELEMS, LEAF1_ELEMS, LEAF0_BYTES, LEAF1_BYTES,
  COSET_G_INV, COSET_G64, COSET_G64_INV,
  fInv, fPow, twoAdicGen, bitrev,
} from './js_ref_v2.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls, compactProgramV2,
} from '../../../bch-reccpu/onchain/lib/compact_v2.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const P2 = 2n * P;
const B_SLOT = 1n << BigInt(SHL);
// 4-level PAIRK bias after QUAD_STEP: M_3 <= 53*(P-1)^2 + 32*(P-1) < 54*P^2, M_4 < 109*P^2 < 128*P^2 = 2^135!
export const BIAS54_PACKED = (54n * P * P) * (1n + B_SLOT + B_SLOT * B_SLOT);

export const INV_64 = fInv(64n);
export const INV_16 = fInv(16n);
export const W29_INV = fInv(twoAdicGen(29));
export const W27_INV = fInv(twoAdicGen(27));
export const W23 = twoAdicGen(23);
export const W23_INV = fInv(W23);

// Precompute rotation tables ROTS[ord][m] = w_{2^ord}^{-bitrev(m, ord-1)} for ord = 1..6
const ROTS = {};
for (let ord = 1; ord <= 6; ord++) {
  const wInv = fInv(twoAdicGen(ord));
  const half = 1 << (ord - 1);
  ROTS[ord] = Array.from({length: half}, (_, m) => fPow(wInv, BigInt(bitrev(m, ord - 1))));
}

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

// 16 QUAD_STEP groups for K0 = 6 (64 base elems -> 16 packed EFs, k = 15 down to 0)
const QSH_LIST_K6 = Array.from({length: 16}, (_, idx) => {
  const k = 15 - idx;
  return [
    rotToNegShift(ROTS[5][k]),
    rotToNegShift(ROTS[6][2 * k + 1]),
    rotToNegShift(ROTS[6][2 * k]),
  ];
});

// Unified CODE_CORE IDs:
//   0..9   : Tier-0 Global 1-Byte IDs (GID, shared across CODE_CORE, CODE_AIR, CODE_GKR4!)
//   10..16 : VACATED (Local 1-Byte Pool for CODE_AIR & CODE_GKR4!)
//   17..55 : Core Tier-2 IDs
export const CID = Object.freeze({
  ...GID,
  MULE: 17,
  ADDE: 18,
  SUBE: 19,
  MULF: 20,
  UNP_F: 21,
  UNP_EF: 22,
  PK_EF: 23,
  SQZ_EF: 24,
  CHK_POW: 25,
  MK_POW: 26,
  POW23: 27,
  SQZ_Q_VERIFY: 28,
  SC_DEG9: 29,
  EVAL_EQ: 30,
  SC_DEG2: 31,
  HORNER_BLOB_CANON: 32,
  EVAL_W0_V2: 33,
  EVAL_FINAL_MLE: 34,
  UNPF_FAST: 35,
  PACK_FP_64: 36,
  PACK_FP: 37,
  FINAL_EVAL: 38,
  EVAL_EQ_POW_EF: 39,
  PREP_EQ2: 40,
  MUL_COL17_PK: 41,  // PINNED == gkr4_zk_cashvm.mjs CID_EXT.MUL_COL17_PK
  EQ2_STEP: 42,
  EXPAND_EQ: 43,
  EVAL_EQ_POW_BASE: 44,
  PAIRK: 45,
  QUAD_STEP: 46,
  FOLD_T0_BASE_K6: 47,
  FOLD_EXT_K4: 48,
  MERKLE_PRUNED_N: 49,
  SQZ_EF_PK: 50,     // PINNED == gkr4_zk_cashvm.mjs CID_EXT.SQZ_EF_PK
  ACC_VAR_COLSK: 51,
  UNPACK_SIBS_BUF: 52,
});

/**
 * Standalone lazy `CODE_FIN` loader blob (~3,340 B, loaded ONLY by IN 6 & IN 7 via `-2 DEFINE -2 INVOKE`!).
 * Defines:
 *   - `CID.PACK_FP_64` (unrolled 4x on 96 B chunks, literal Z9 -> -145.5K ops per PACK_FP!)
 *   - `CID.PACK_FP`    (256 EFs)
 *   - `CID.FINAL_EVAL` (`unrolled32`, GH=32, GG=8 -> -431K ops per 7 leaves!)
 * Saves ~1.15M ops across IN 6 + IN 7 AND shrinks `CODE_CORE` by ~130 B!
 */
export function buildCodeFinBlob() {
  const pack1 = [
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', Z9, 'SWAP', 'CAT', 'CAT',
    Z9, 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
  ];
  const pack4 = [
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    ...pack1,
    'FROMALTSTACK', ...pack1,
    'FROMALTSTACK', ...pack1,
    'FROMALTSTACK', ...pack1,
  ];
  const pack64Fast = asm(
    384, 'SPLIT', 384, 'SPLIT', 384, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    4, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      96, 'SPLIT', 96, 'SPLIT', 96, 'SPLIT',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...pack4,
      'FROMALTSTACK', ...pack4,
      'FROMALTSTACK', ...pack4,
      'FROMALTSTACK', ...pack4,
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
  );
  const pack256 = asm(
    3072, 'SPLIT', 'TOALTSTACK',
    1536, 'SPLIT', 'TOALTSTACK',
    CID.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', CID.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', 1536, 'SPLIT', 'TOALTSTACK',
    CID.PACK_FP_64, 'INVOKE',
    'FROMALTSTACK', CID.PACK_FP_64, 'INVOKE',
  );
  const GH = 32;
  const GG = 256 / GH;
  const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];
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
    body.push(g > 0 ? CID.CANON17 : CID.UNPK_SK, 'INVOKE');
  }
  body.push(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
    'TOALTSTACK',
    ...Array.from({length: 15}, () => '2DROP'),
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  const finEval = asm(...body);
  return asm(
    pack64Fast, CID.PACK_FP_64, 'DEFINE',
    pack256, CID.PACK_FP, 'DEFINE',
    finEval, CID.FINAL_EVAL, 'DEFINE',
  );
}
export const buildFinalEval256Unrolled32Blob = buildCodeFinBlob;

function emitLevelDirect(ord, pairs, rOff) {
  const ops = [];
  const baseD = 2 * pairs + rOff;
  ops.push('FROMALTSTACK', baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK');
  for (let m = pairs - 1; m >= 0; m--) {
    const {s, neg} = rotToSignedShift(ROTS[ord][m]);
    ops.push(
      3, 'PICK', ...(s === 0 ? [] : [s, 'LSHIFTNUM', P, 'MOD']),
      ...(neg ? [5, 'ROLL', 6, 'ROLL'] : [6, 'ROLL', 6, 'ROLL']),
      CID.PAIRK, 'INVOKE',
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
}

/**
 * Build raw (uncompacted) `CODE_CORE` definitions (GID 0..9 + CID 17..52).
 */
export function buildCoreDefsRawV2() {
  const defs = [buildTier0GlobalDefs()];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defIR = (id, irFn) => defs.push(asm(compileFn(irFn).bytecode, id, 'DEFINE'));

  const mul = [CID.MULE_PK, 'INVOKE'];
  const mraw = [CID.MULE_RAW, 'INVOKE'];
  const canon = [CID.CANON17, 'INVOKE'];
  const ppk = [CID.P_PK, 'INVOKE'];
  const unp = [CID.UNP_PK_CANON, 'INVOKE'];
  const unpk = [CID.UNPK_SK, 'INVOKE'];
  const colsk = [CID.COLSK, 'INVOKE'];
  const mcol = [CID.MUL_COL17_PK, 'INVOKE'];

  // 17. MULE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(CID.MULE,
    ...pk17, 'TOALTSTACK',
    ...pk17, 'FROMALTSTACK',
    ...mraw, ...unpk,
  );

  // 18. ADDE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(CID.ADDE,
    3, 'ROLL', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 19. SUBE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(CID.SUBE,
    3, 'ROLL', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'SUB', P2, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 20. MULF: [a0, a1, a2, s] -> [r0, r1, r2]
  def(CID.MULF,
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'MUL', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 21..23. UNP_F, UNP_EF, PK_EF (CashIR!)
  defIR(CID.UNP_F, IR_UNP_F);
  defIR(CID.UNP_EF, IR_UNP_EF);
  defIR(CID.PK_EF, IR_PK_EF);

  // 24. SQZ_EF: [st] -> [st', c0, c1, c2]
  def(CID.SQZ_EF,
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

  // 50. SQZ_EF_PK (PINNED == GKR4 CID_EXT.SQZ_EF_PK): [st] -> [st', ef_pk]
  def(CID.SQZ_EF_PK,
    'BEGIN',
      Uint8Array.of(1), 'CAT', 'SHA256', 'DUP',
      8, 'SPLIT', 8, 'SPLIT', 8, 'SPLIT', 'DROP',
      B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT',
      '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN',
      'DUP', 'IF', 'DROP', ...pk17, 1, 'ELSE', 'DROP', '2DROP', 'DROP', 0, 'ENDIF',
    'UNTIL',
  );

  // 25. CHK_POW: [st, nonce_8B, thresh] -> [st']
  def(CID.CHK_POW,
    'ROT', Uint8Array.of(3), 'CAT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 26. MK_POW: [base, nTables] -> [T0..T_{n-1}] (drops base^(16^n) since H=23 <= 24!)
  {
    const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
    def(CID.MK_POW,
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
      'FROMALTSTACK', 'DROP', 'DROP',
    );
  }

  // 27. POW23: [T0..T5, exp_23bit] -> [T0..T5, base^exp mod P] (ZERO squarings!)
  {
    const lut9 = (d) => [
      'DUP', 3, 'LSHIFTNUM', 'ADD',
      d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
    ];
    def(CID.POW23,
      'DUP', 20, 'RSHIFTNUM', ...lut9(2),
      'OVER', 16, 'RSHIFTNUM', 16, 'MOD', ...lut9(4), 'MUL', P, 'MOD',
      'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
      'OVER', 8,  'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
      'OVER', 4,  'RSHIFTNUM', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
      'SWAP', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
    );
  }

  // 28. SQZ_Q_VERIFY: [st, Q, 1<<H, qUniq_4uB, posMap_QB] -> [st']
  def(CID.SQZ_Q_VERIFY,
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

  // 41. MUL_COL17_PK (PINNED == GKR4 CID_EXT.MUL_COL17_PK): [R0, R1, R2, v_pk] -> [prod_pk]
  def(CID.MUL_COL17_PK,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
  );

  // 29. SC_DEG9: [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(CID.SC_DEG9,
    ...pk17,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      2, 'ROLL', 216, 'SPLIT',
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      CID.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', CID.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      ...colsk,
      5, 'ROLL', 24, 'SPLIT', 'SWAP', ...unp, 'TOALTSTACK',
      0, 0, 'ROT',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        ...unp,
        'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
        5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL', ...mcol, 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD',
      7, 'ROLL', 'SWAP', 'SUB', 10n * P_PACKED, 'ADD', ...canon,
      4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'ROLL', ...mcol, 'ADD',
      ...mcol, 'FROMALTSTACK', 'ADD', ...canon,
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    3, 'ROLL', 'DROP', ...unpk, 'FROMALTSTACK',
  );

  // 30. EVAL_EQ: [a_24kB, b_24kB] -> [eq_pk17]
  def(CID.EVAL_EQ,
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...unp, 'SWAP', ...unp,
      '2DUP', ...mul, 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', ...ppk, 'DUP', 'ADD', 'ADD', '1ADD',
      ...mul,
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 31. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(CID.SC_DEG2,
    ...pk17,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      2, 'ROLL', 48, 'SPLIT',
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      5, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        6, 'PICK', CID.CHK_POW, 'INVOKE',
      'ENDIF',
      CID.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', CID.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      ...pk17, 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK',
      24, 'SPLIT', ...unp, 'SWAP', ...unp, 'SWAP',
      'ROT', 2, 'PICK', 'DUP', 'ADD', 'SUB', 'OVER', 'SUB',
      3n * P_PACKED, 'ADD',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      'ROT', 'OVER', ...mul,
      'ROT', 'ADD', ...canon,
      ...mul, 'ADD', ...canon,
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
    ...unpk, 'FROMALTSTACK',
  );

  // 32. HORNER_BLOB_CANON: [blob_96kB, A0, A1, A2] -> [h_24B]
  def(CID.HORNER_BLOB_CANON,
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 96, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        ...unp, 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', ...mcol,
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    ...canon, CID.PK17_TO_24, 'INVOKE',
  );

  // 35. UNPF_FAST: [24B] -> [a0, a1, a2]
  def(CID.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
  );

  // 36/37/38 (PACK_FP_64, PACK_FP, FINAL_EVAL) are defined lazily by CODE_FIN on IN 6 & IN 7!

  // 34. EVAL_FINAL_MLE (works for BOTH m=7 (3,072 B = 128 EFs) & m=8 (6,144 B = 256 EFs)!):
  //   [a_half_3072B, alpha_168B] -> [v0, v1, v2]  (uses GID.UNP_PK_CANON for c_{2i}!)
  def(CID.EVAL_FINAL_MLE,
    24, 'SPLIT', 'TOALTSTACK',
    CID.UNP_EF, 'INVOKE', ...colsk,
    3, 'ROLL', -1, 'TOALTSTACK',
    'BEGIN',
      'SIZE', 192, 'SUB', 'SPLIT',
      'BEGIN',
        'SIZE', 48, 'SUB', 'SPLIT',
        24, 'SPLIT',
        CID.UNP_EF, 'INVOKE',
        6, 'PICK', 'MUL', 'SWAP', 7, 'PICK', 'MUL', 'ADD', 'SWAP', 7, 'PICK', 'MUL', 'ADD',
        'SWAP', CID.UNP_PK_CANON, 'INVOKE',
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
      CID.UNP_EF, 'INVOKE', ...colsk,
      'BEGIN',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', ...mcol,
        4, 'ROLL', 'ADD', 'TOALTSTACK',
        3, 'PICK', 0, 'LESSTHAN',
      'UNTIL',
      '2DROP', 'DROP',
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'NIP', ...unpk,
  );

  // 39. EVAL_EQ_POW_EF: [u_24B, z_blob_24mB] -> [eq0, eq1, eq2]
  def(CID.EVAL_EQ_POW_EF,
    'SWAP', ...unp, 'SWAP',
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', ...unp,
      'OVER', 'DUP', ...mul, 'TOALTSTACK',
      '2DUP', ...mul, 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', ...ppk, 'DUP', 'ADD', 'ADD', '1ADD',
      ...mul,
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', ...unpk,
  );

  // 40. PREP_EQ2: [z1_288B] -> [24 packed quads (M1=12 -> 6 pairs)]
  def(CID.PREP_EQ2,
    'BEGIN',
      48, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT', ...unp, 'SWAP', ...unp, 'SWAP',
      '2DUP', ...mul,
      'DUP', '1ADD', ...ppk, 'DUP', 'ADD', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB', ...canon,
      3, 'PICK', 'DUP', 'ADD', 3, 'PICK', 'ADD', 3n * P_PACKED, 'ADD', '1SUB', 2, 'PICK', 'DUP', 'ADD', 'SUB', ...canon,
      3, 'PICK', 'DUP', 'ADD', 5, 'PICK', 'ADD', 3n * P_PACKED, 'ADD', '1SUB', 3, 'PICK', 'DUP', 'ADD', 'SUB', ...canon,
      3, 'ROLL', 2, 'LSHIFTNUM', '1ADD', 4n * P_PACKED, 'ADD',
      4, 'ROLL', 'DUP', 'ADD', 'SUB', 4, 'ROLL', 'DUP', 'ADD', 'SUB', ...canon,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 42. EQ2_STEP
  def(CID.EQ2_STEP,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',
    '2DUP', 'MUL', P, 'MOD',
    3, 'PICK', 2, 'LSHIFTNUM', 2, 'ADD',
    'DUP', 'PICK', 'ROT', 'MUL',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'PICK', 'ADD', ...canon,
  );

  // 44. EVAL_EQ_POW_BASE: [quads(4*p), nPairs, u_base] -> [quads(4*p), eq_pk17]
  def(CID.EVAL_EQ_POW_BASE,
    0, 'ROT', 'ROT',
    CID.EQ2_STEP, 'INVOKE',
    'ROT', 'DROP', 'SWAP', '1SUB', 'FROMALTSTACK',
    'BEGIN',
      CID.EQ2_STEP, 'INVOKE',
      'ROT', ...mul,
      'SWAP', '1SUB', 'DUP', 'NOT', 'SWAP', 'FROMALTSTACK', 'ROT',
    'UNTIL',
    '2DROP',
  );

  // 45. PAIRK (BIAS = 54*P^2 for 4-level unreduced K0=6 & K1=4!): [R0, R1, R2, xi, v0_pk, v1_pk] -> [R0, R1, R2, out_pk]
  def(CID.PAIRK,
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS54_PACKED, 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 4, 'PICK', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 4, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  );

  // 46. QUAD_STEP
  def(CID.QUAD_STEP,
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

  // 47. FOLD_T0_BASE_K6 (64 base elems = 512 B + 16 B salt dropped before fold!):
  //   Stack in:  [a0_pk(15), a1_pk(14), R2(13..11), R3(10..8), R4(7..5), R5(4..2), leaf512B(1), ybi(0)]
  //   Stack out: [a0_pk..R5, out_pk_x64] (callers multiply gp by INV_64!)
  def(CID.FOLD_T0_BASE_K6,
    'DUP', 'DUP', 'MUL', P, 'MOD',                         // y^2
    'DUP', 'DUP', 'MUL', P, 'MOD',                         // y^4
    'DUP', 'DUP', 'MUL', P, 'MOD',                         // y^8
    'DUP', 'DUP', 'MUL', P, 'MOD',                         // y^16
    'DUP', 'DUP', 'MUL', P, 'MOD',                         // y^32
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt: [y^32, y^16, y^8, y^4] | stack top: [..., leaf512, y, y^2]
    15, 'PICK', 'MUL', ...canon,                           // a1' = a1 * y^2
    'SWAP', 16, 'PICK', 'MUL', ...canon,                   // a0' = a0 * y
    'SWAP', '2DUP', ...mul,                                // [..., leaf512, a0', a1', a01']
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    // Split 512 B into 16 x 32 B chunks (4-way binary split -> minimal stackPushedBytes!)
    256, 'SPLIT',
    'SWAP', 128, 'SPLIT',
    'SWAP', 64, 'SPLIT', 'SWAP', 32, 'SPLIT', 'ROT', 32, 'SPLIT',
    4, 'ROLL', 64, 'SPLIT', 'SWAP', 32, 'SPLIT', 'ROT', 32, 'SPLIT',
    8, 'ROLL', 128, 'SPLIT',
    'SWAP', 64, 'SPLIT', 'SWAP', 32, 'SPLIT', 'ROT', 32, 'SPLIT',
    4, 'ROLL', 64, 'SPLIT', 'SWAP', 32, 'SPLIT', 'ROT', 32, 'SPLIT',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',        // [..., c0..c15, a0', a1', a01']
    ...QSH_LIST_K6.flatMap(([s1, s2, s0]) => [s1, s2, s0, 6, 'ROLL', CID.QUAD_STEP, 'INVOKE', 'TOALTSTACK']),
    '2DROP', 'DROP',
    ...Array.from({length: 16}, () => 'FROMALTSTACK'),
    // 4-level unreduced PAIRK (R2 at baseD+1 -> rOff=11, R3 -> rOff=8, R4 -> rOff=5, R5 -> rOff=2)!
    ...emitLevelDirect(4, 8, 11),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
  );

  // 48. FOLD_EXT_K4 (Tree 1: 16 EF = 384 B, returns [out_pk_x16, u1_inv]):
  //   Stack in:  [R0(13..11), R1(10..8), R2(7..5), R3(4..2), leaf384B(1), ybi(0)]
  //   Stack out: [R0..R3, out_pk_x16, u1_inv]
  def(CID.FOLD_EXT_K4,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'TOALTSTACK',                                          // u1_inv = ybi^16!
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      96, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      ...unp,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    ...emitLevelDirect(4, 8, 11),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
    'FROMALTSTACK',
  );

  // 49. MERKLE_PRUNED_N (Multi-Buffer Post-Order DFS Pruned Merkle Verifier!):
  //   Stack in:  [root_32B, height, layer_blob, nBufs, buf_0, buf_1, ..., buf_{nBufs-1}]
  //              (buf_{nBufs-1} is on TOP, buf_0 is deepest; DFS pops buf_0 || buf_1 || ... || buf_{nBufs-1}!)
  //   Stack out: [] (verifies exact root, exact leaf ordering, 0 trailing siblings!)
  def(CID.MERKLE_PRUNED_N,
    // Roll nBufs to altstack? Wait: put -1 sentinel on altstack FIRST, then split each buf from top down!
    // Stack: [root, height, layer_blob, nBufs, buf_0, ..., buf_{n-1}]
    // Easier: put nBufs ON TOP: [root_32B, height, layer_blob, buf_0, ..., buf_{n-1}, nBufs]!
    -1, 'TOALTSTACK',
    'BEGIN',                                               // [..., buf_i, cnt]
      'SWAP',                                              // [..., cnt, buf_i]
      'DUP', 'SIZE', 'NIP', 'IF',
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
      'ELSE',
        'DROP',
      'ENDIF',
      '1SUB', 'DUP', 'NOT',
    'UNTIL',
    'DROP',
    // Stack is now exact [root_32B(2), height(1), layer_blob(0)], altstack has <=384B chunks above -1!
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

  // 52. UNPACK_SIBS_BUF: Verifies exact buffer size `targetBytes` & exact zero-padding of `[activeBytes, targetBytes]`!
  //   Stack in:  [buf(2), targetBytes(1), activeBytes(0)] -> Stack out: [activeSlice(0)]
  def(CID.UNPACK_SIBS_BUF,
    2, 'PICK', 'SIZE', 'NIP', 2, 'PICK', 'NUMEQUALVERIFY',
    'DUP', 'ROT', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  );

  // 43. EXPAND_EQ: Stack-based 1-mul/elem EQ table expander (deferred CANON17 on levels 1..6 -> saves ~350K ops!):
  //   Stack in:  [zBlob_24kB] -> Stack out: [eq_0 .. eq_{2^k-1}] (all < 8*P; caller canonicalizes only if needed!)
  def(CID.EXPAND_EQ,
    1, 'TOALTSTACK', 'TOALTSTACK', -1, 1,                  // main: [-1, 1] | alt: [L=1, zBlob]
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT', 'SWAP',
      'FROMALTSTACK', 'DUP', 'ADD', 'TOALTSTACK', 'TOALTSTACK',
      ...unp,
      -1, 'TOALTSTACK',
      'BEGIN',
        'OVER', 0, 'LESSTHAN', 'IF', 1, 'ELSE', 'SWAP', 'TOALTSTACK', 0, 'ENDIF',
      'UNTIL',
      'BEGIN',
        'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF',
          'DROP', 1,
        'ELSE',
          'DUP', 2, 'PICK', ...mul,
          'SWAP', ...ppk, 'ADD', 'OVER', 'SUB',
          'ROT', 'ROT', 'SWAP',
          0,
        'ENDIF',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'ROLL', 'DROP',
  );

  // 51. ACC_VAR_COLSK: Ultra-fast COLSK + MUL_COL17_PK factored Libra variable accumulator!
  //   Skips wasted h=0 multiplication on e_D and defers CANON17 on sumV!
  //   Stack in:  [eqSlice(4), sumH(3), sumV(2), r_24B(1), degBytes(0)]
  //   Stack out: [eqSlice'(2), sumH'(1), sumV'(0)]
  def(CID.ACC_VAR_COLSK,
    4, 'ROLL', 'SWAP', 'SPLIT', 'TOALTSTACK',              // alt: [eqSlice'] | [sumH(3), sumV(2), r_24B(1), chunk(0)]
    'SWAP', CID.UNP_EF, 'INVOKE', ...colsk,                // [sumH(5), sumV(4), chunk(3), R0(2), R1(1), R2(0)]
    5, 'ROLL', 4, 'ROLL',                                  // [sumV(5), R0(4), R1(3), R2(2), sumH(1), chunk(0)]
    // Peel e_D directly as initial h (ZERO wasted MUL_COL17_PK(R, 0)!)
    'SIZE', 51, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',      // alt: [eqSlice', chunk'] | [sumV(5), R0(4), R1(3), R2(2), sumH(1), eD51(0)]
    'BIN2NUM', 'DUP', 'ROT', 'ADD', 'SWAP',                // [sumV(5), R0(4), R1(3), R2(2), sumH'(1), h=eD(0)]
    'FROMALTSTACK',                                        // [sumV(6), R0(5), R1(4), R2(3), sumH'(2), h(1), chunk'(0)]
    'BEGIN',
      'SIZE', 51, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',    // alt: [eqSlice', chunk''] | [sumV(6), R0(5), R1(4), R2(3), sumH'(2), h(1), e51(0)]
      'BIN2NUM',
      'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
      5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL', ...mcol, 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',                                                // [sumV(5), R0(4), R1(3), R2(2), sumH'(1), h(0)]
    'SWAP', 'TOALTSTACK',                                  // alt: [eqSlice', sumH'] | [sumV(4), R0(3), R1(2), R2(1), h(0)]
    ...mcol, 'ADD',                                        // [sumV'(0)] = sumV + h*r (< 36*P^2 << 128*P^2!)
    'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',  // [eqSlice'(2), sumH'(1), sumV'(0)]
  );

  // 33. EVAL_W0_V2 (Computes maskPart = z[0]*midZero*laneW*(eqHi0*blk0 + eqHi1*blk1 + eqHi2*blk2 + eqHi3*blk3)):
  //   Stack in:  [z_432B(4), rZc_264B(3), eta_24B(2), betaLu_24B(1), handoffGkr_1520B(0)]
  //   Stack out: [maskPart_24B]  (witPart + OOD0 + T0_W + EVAL_FINAL_MLE run on IN 0!)
  {
    const ops = [];
    const frame = ['z', 'rZc', 'eta', 'betaLu', 'hGkr'];
    const dep = (name, ex = 0) => {
      const idx = frame.lastIndexOf(name);
      if (idx < 0) throw new Error('EVAL_W0_V2 missing var: ' + name);
      return (frame.length - 1 - idx) + ex;
    };
    const roll = (name) => {
      const d = dep(name);
      if (d === 1) ops.push('SWAP');
      else if (d === 2) ops.push('ROT');
      else if (d > 0) ops.push(d, 'ROLL');
      const idx = frame.lastIndexOf(name);
      frame.splice(idx, 1);
      frame.push(name);
    };
    const pick = (name, ex = 0) => ops.push(dep(name, ex), 'PICK');
    const pop = (n = 1) => { for (let i = 0; i < n; i++) frame.pop(); };
    const push = (...names) => frame.push(...names);
    const getZ = (i, name) => { pick('z'); ops.push(i * 24, CID.GET_PK17, 'INVOKE'); push(name); };

    // A. maskPre = z[0] * prod_{b=3..8}(1 - z[b]) * laneW(z[1], z[2]) -> altstack!
    getZ(0, 'z0');
    for (let b = 3; b < 9; b++) {
      getZ(b, 'zb');
      roll('z0'); roll('zb'); ops.push(...ppk, '1ADD', 'SWAP', 'SUB', ...canon, ...mul); pop(2); push('z0');
    }
    getZ(1, 'z1'); getZ(2, 'z2');
    pick('z1'); ops.push(...ppk, '1ADD', 'SWAP', 'SUB', ...canon); push('o1');
    pick('z2'); ops.push(...ppk, '1ADD', 'SWAP', 'SUB', ...canon); push('o2');
    pick('o1'); pick('o2', 1); ops.push(...mraw); push('lw');
    roll('z1'); roll('o2'); ops.push(...mul, B_SLOT, ...mraw); pop(2); push('lw1');
    roll('lw'); roll('lw1'); ops.push('ADD'); pop(2); push('lw');
    roll('o1'); roll('z2'); ops.push(...mul, B_SLOT * B_SLOT, ...mraw); pop(2); push('lw2');
    roll('lw'); roll('lw2'); ops.push('ADD', ...canon); pop(2); push('lw');
    roll('z0'); roll('lw'); ops.push(...mul, 'TOALTSTACK'); pop(2); // alt: [maskPre]

    // C. eqHi[0..3] = eq2(z[16], z[17]) -> altstack [eqHi0, eqHi1, eqHi2, eqHi3]!
    getZ(16, 'z16'); getZ(17, 'z17');
    roll('z16'); roll('z17');
    ops.push(
      'OVER', ...ppk, '1ADD', 'SWAP', 'SUB', ...canon,     // [z16, z17, o16]
      'OVER', ...ppk, '1ADD', 'SWAP', 'SUB', ...canon,     // [z16, z17, o16, o17]
      '2DUP', ...mul, 'TOALTSTACK',                        // alt: [..., eqHi0 = o16*o17]
      3, 'PICK', 'OVER', ...mul, 'TOALTSTACK',             // alt: [..., eqHi0, eqHi1 = z16*o17]
      'DROP', 'OVER', ...mul, 'TOALTSTACK',                // alt: [..., eqHi0, eqHi1, eqHi2 = o16*z17]
      ...mul, 'TOALTSTACK',                                // alt: [..., eqHi0, eqHi1, eqHi2, eqHi3 = z16*z17]
    );
    pop(2);

    // D. Unpack eta, betaLu; expand eq7(z[9..16]) -> 6 tiny slices p0..p5!
    roll('eta'); ops.push(...unp); pop(1); push('eta');
    roll('betaLu'); ops.push(...unp); pop(1); push('betaLu');
    roll('z'); ops.push(9 * 24, 'SPLIT', 'NIP', 7 * 24, 'SPLIT', 'DROP', CID.EXPAND_EQ, 'INVOKE');
    pop(1);
    // Stack top: eq7[127]..eq7[0]; drop eq7[120..127] (8 items)
    ops.push('2DROP', '2DROP', '2DROP', '2DROP');
    // Pack into 7 pieces so BOTH blk0 (100 elts) and blk1/2/3 reuse them cleanly!
    //   p6: eq7[100..119] (20)
    //   p5: eq7[75..99]   (25)
    //   p4: eq7[55..74]   (20)
    //   p3: eq7[48..54]   (7)
    //   p2: eq7[40..47]   (8)
    //   p1: eq7[15..39]   (25)
    //   p0: eq7[0..14]    (15)
    for (const cnt of [20, 25, 20, 7, 8, 25, 15]) {
      ops.push(
        new Uint8Array(0), cnt,
        'BEGIN',
          'ROT', 51, 'NUM2BIN', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT',
        'UNTIL',
        'DROP', 'TOALTSTACK',
      );
    }
    for (const name of ['p0', 'p1', 'p2', 'p3', 'p4', 'p5', 'p6']) {
      ops.push('FROMALTSTACK'); push(name);
    }

    // Build exact slices:
    //   eqB3(48) = p0||p1||p2
    //   eqL4(55) = eqB3||p3
    //   eqL2(35) = p2||p3||p4
    //   eqL3(45) = p5||p6
    //   eqL5(65) = p4||eqL3
    //   eqB0(100) = eqL4||p4||p5
    pick('p0'); push('eqL0');
    pick('p1'); push('eqL1');
    pick('p0'); pick('p1', 1); ops.push('CAT'); pick('p2', 1); ops.push('CAT'); push('eqB3');
    pick('eqB3'); pick('p3', 1); ops.push('CAT'); push('eqL4');
    roll('p2'); roll('p3'); ops.push('CAT'); pop(2); push('p23');
    roll('p23'); pick('p4'); ops.push('CAT'); pop(1); push('eqL2');
    pick('p5'); push('tp5'); roll('tp5'); roll('p6'); ops.push('CAT'); pop(2); push('eqL3');
    pick('p4'); pick('eqL3', 1); ops.push('CAT'); push('eqL5');
    pick('eqL4'); push('te4'); roll('te4'); roll('p4'); ops.push('CAT'); pop(2); push('b0t');
    roll('b0t'); roll('p5'); ops.push('CAT'); pop(2); push('eqB0');
    roll('p0'); ops.push('DROP'); pop(1);
    roll('p1'); ops.push('DROP'); pop(1);

    // E. Compute blk0 (g_zc: 11 vars x deg 9, eH = eta^1, eV = eta^2, nVars = 11!)
    roll('eqB0'); ops.push(51, 'SPLIT', 'SWAP', 'BIN2NUM'); pop(1); push('eqB0', 'eq0');
    pick('eq0'); ops.push('DUP', 'ADD'); push('sumH');
    roll('eq0'); pop(1); push('sumV');
    roll('eqB0'); roll('sumH'); roll('sumV'); roll('rZc');
    ops.push(
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', 9 * 51, CID.ACC_VAR_COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
    );
    pop(4); push('eqB0', 'sumH', 'sumV');
    roll('eqB0'); ops.push('DROP'); pop(1);
    // blk0 = canon(canon(sumH) * (eta << 10) + canon(sumV) * eta^2)
    pick('eta'); ops.push('DUP', ...mul); push('eV'); // eta^2
    roll('sumH'); ops.push(...canon);
    pick('eta'); ops.push(LOG_ROWS - 1, 'LSHIFTNUM', ...canon, ...mraw); pop(1); push('tH');
    roll('sumV'); ops.push(...canon);
    pick('eV'); ops.push(...mraw); pop(1); push('tV');
    roll('tH'); roll('tV'); ops.push('ADD', ...canon); pop(2); push('blk0');
    // Advance eH = eV * eta (= eta^3!)
    roll('eV'); pick('eta'); ops.push(...mul); pop(1); push('eH');

    // F. Extract GKR4 fields from hGkr (1,520 B):
    //   st(32) | sPairs[5](48) | rPrimes[5](288) | sLeaf(24) | muNext[5](24) | claims(24)
    //   | rPrimes[0..4](720) | sPairs[0..4](240) | muNext[0..4](120)
    roll('hGkr');
    ops.push(
      32, 'SPLIT', 'NIP',        // drop st(32)
      48, 'SPLIT', 'SWAP', 'TOALTSTACK', // alt: [..., sp5(48)]
      288, 'SPLIT', 'SWAP', 'TOALTSTACK',// alt: [..., sp5, rp5(288)]
      24, 'SPLIT', 'NIP',        // drop sLeaf(24)
      24, 'SPLIT', 'SWAP', 'TOALTSTACK', // alt: [..., sp5, rp5, mu5(24)]
      24, 'SPLIT', 'NIP',        // drop claims(24)
      720, 'SPLIT',              // rp04(720), rest(360)
      240, 'SPLIT',              // sp04(240), mu04(120)
      // Concatenate layer 5 onto the end of rp04, sp04, mu04!
      'FROMALTSTACK', 'CAT',     // muAll(144 = 6 x 24B)!
      'ROT', 'FROMALTSTACK', 'CAT', // rpAll(1008 = 42 x 24B)!
      'ROT', 'FROMALTSTACK', 'CAT', // spAll(288 = 6 x 48B)!
    );
    pop(1); push('muAll', 'rpAll', 'spAll');

    ops.push(0); push('blk1');
    ops.push(0); push('blk2');
    ops.push(0); push('blk3');

    // G. Loop layers k = 0..5 -> compute blk1, blk2, blk3!
    const layerVars = [2, 4, 6, 8, 10, 12];
    for (let k = 0; k < 6; k++) {
      const nVars = layerVars[k];
      const eqName = `eqL${k}`;
      const blkAccName = k < 4 ? 'blk1' : 'blk2';

      // Slice r0_24B and rTail_24*(nVars-1)B off rpAll!
      roll('rpAll'); ops.push(24, 'SPLIT'); pop(1); push('r0B', 'rpAll');
      roll('rpAll'); ops.push((nVars - 1) * 24, 'SPLIT'); pop(1); push('rTailB', 'rpAll');

      roll(eqName); ops.push(51, 'SPLIT', 'SWAP', 'BIN2NUM'); pop(1); push(eqName, 'eq0');
      pick('eq0'); ops.push('DUP', 'ADD'); push('sumH');
      roll('eq0'); pop(1); push('sumV');
      // Var 0 (deg 9)
      roll(eqName); roll('sumH'); roll('sumV'); pick('r0B');
      ops.push(9 * 51, CID.ACC_VAR_COLSK, 'INVOKE');
      pop(3); push(eqName, 'sumH', 'sumV');
      // Vars 1..nVars-1 (deg 5 each)
      roll(eqName); roll('sumH'); roll('sumV'); roll('rTailB');
      ops.push(
        'BEGIN',
          24, 'SPLIT', 'TOALTSTACK', 5 * 51, CID.ACC_VAR_COLSK, 'INVOKE',
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL', 'DROP',
      );
      pop(4); push(eqName, 'sumH', 'sumV');
      roll(eqName); ops.push('DROP'); pop(1);

      pick('eH'); pick('eta', 1); ops.push(...mul); push('eV');
      roll('sumH'); ops.push(...canon);
      roll('eH'); ops.push(nVars - 1, 'LSHIFTNUM', ...canon, ...mraw); pop(2); push('tH');
      roll('sumV'); ops.push(...canon);
      pick('eV'); ops.push(...mraw); pop(1); push('tV');
      roll(blkAccName); roll('tH'); ops.push('ADD'); pop(2); push(blkAccName);
      roll(blkAccName); roll('tV'); ops.push('ADD', ...canon); pop(2); push(blkAccName);
      roll('eV'); pick('eta'); ops.push(...mul); pop(1); push('eH');

      // blk3 contribution: quad = r0*(1-r0)
      roll('r0B'); ops.push(...unp, 'DUP', ...ppk, '1ADD', 'SWAP', 'SUB', ...canon, ...mul); pop(1); push('quad');
      if (k < 5) {
        roll('quad'); pick('eH'); ops.push(...mul, ...ppk, 'SWAP', 'SUB', ...canon); pop(1); push('cP');
      } else {
        pick('eta'); pick('betaLu', 1); ops.push(...mul); push('eb');
        roll('eb'); roll('quad'); ops.push(...mul, ...ppk, 'SWAP', 'SUB', ...canon); pop(2); push('cP');
      }
      roll('muAll'); ops.push(24, 'SPLIT', 'SWAP', ...unp); pop(1); push('muAll', 'muK');
      roll('muK'); pick('cP'); ops.push(...mul); pop(1); push('cQ');

      roll('spAll'); ops.push(24, 'SPLIT', 'SWAP', ...unp, 'SWAP', 24, 'SPLIT', 'SWAP', ...unp);
      pop(1); push('sk0', 'spAll', 'sk1');
      roll('sk0'); roll('sk1');
      ops.push(
        'OVER', ...ppk, '1ADD', 'SWAP', 'SUB', ...canon,
        'OVER', ...ppk, '1ADD', 'SWAP', 'SUB', ...canon,
        '2DUP', ...mul, 'TOALTSTACK',
        3, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
        'DROP', 'OVER', ...mul, 'TOALTSTACK',
        ...mul,
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      );
      pop(2); push('w3', 'w2', 'w1', 'w0');

      for (const [cName, isLast] of [['cP', false], ['cQ', true]]) {
        ops.push(0); push('dAcc');
        for (let c = 0; c < 4; c++) {
          roll('eqB3'); ops.push(51, 'SPLIT', 'SWAP', 'BIN2NUM'); pop(1); push('eqB3', 'e3');
          roll('dAcc'); roll('e3'); pick(`w${c}`); ops.push(...mul, 'ADD'); pop(2); push('dAcc');
        }
        roll('blk3'); roll('dAcc'); ops.push(...canon); pick(cName); ops.push(...mraw, 'ADD', ...canon);
        pop(2); push('blk3');
        if (isLast) {
          for (const n of ['cP', 'cQ', 'w0', 'w1', 'w2', 'w3']) { roll(n); ops.push('DROP'); pop(1); }
        }
      }
    }

    // H. Combine blk0..blk3 with eqHi[0..3] (popped in reverse order eqHi3, eqHi2, eqHi1, eqHi0 from alt!)
    roll('blk3'); ops.push('FROMALTSTACK', ...mraw); pop(1); push('ms');
    roll('blk2'); ops.push('FROMALTSTACK', ...mraw); pop(1); push('m2');
    roll('ms'); roll('m2'); ops.push('ADD'); pop(2); push('ms');
    roll('blk1'); ops.push('FROMALTSTACK', ...mraw); pop(1); push('m1');
    roll('ms'); roll('m1'); ops.push('ADD'); pop(2); push('ms');
    roll('blk0'); ops.push('FROMALTSTACK', ...mraw); pop(1); push('m0');
    roll('ms'); roll('m0'); ops.push('ADD', ...canon); pop(2); push('ms');
    // maskPart_24B = PK17_TO_24(MULE_PK(maskPre, ms))
    roll('ms'); ops.push('FROMALTSTACK', ...mul, CID.PK17_TO_24, 'INVOKE');
    pop(1); push('out24');
    ops.push('TOALTSTACK'); pop(1);
    const np = Math.floor(frame.length / 2);
    for (let i = 0; i < np; i++) ops.push('2DROP');
    if (frame.length % 2 === 1) ops.push('DROP');
    ops.push('FROMALTSTACK');

    def(CID.EVAL_W0_V2, ...ops);
  }

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}

/**
 * Build compacted `CODE_CORE` blob (with optional dispatch tail!), strictly preserving:
 *   - Global 1-byte IDs `0..9` (`GID`)
 *   - Vacated local 1-byte pool `10..16` (for `CODE_AIR` & `CODE_GKR4`)
 *   - All `CID` IDs `17..52` pinned (outlined helpers relocated to negative IDs `-20..-127`)!
 */
export function buildCodeCoreV2({dispatchTail = new Uint8Array(0), compact = true} = {}) {
  const rawBase = buildCoreDefsRawV2();
  let compactedBase = rawBase;
  let compactStats = null;
  if (compact) {
    const pinnedIds = new Set([
      ...Object.values(CID),
      ...LOCAL_ONE_BYTE_POOL,
      -1, -2, -3,
    ]);
    const frozenOrigIds = new Set([
      CID.MULE_PK, CID.CANON17, CID.P_PK, CID.MULE_RAW, CID.UNP_PK_CANON,
      CID.PK17_TO_24, CID.UNPK_SK, CID.COLSK, CID.GET_PK17, CID.OBS,
      CID.MUL_COL17_PK, CID.PAIRK, CID.QUAD_STEP, CID.EQ2_STEP,
      CID.POW23, CID.FINAL_EVAL, CID.MERKLE_PRUNED_N, CID.ACC_VAR_COLSK,
    ]);
    const res = compactProgramV2(rawBase, {
      pinnedIds,
      globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
      localOneBytePool: [],
      frozenOrigIds,
      mode: 'density',
      maxOpDeltaPerByte: 300,
      minSave: 8,
      maxOutlines: 40,
      skipLoops: true,
    });
    const parsedCmp = parseProgramDefs(res.bytecode);
    const origSet = new Set(Object.values(CID));
    const fixMap = new Map();
    let negId = -20;
    const used = new Set([...origSet, ...LOCAL_ONE_BYTE_POOL, -1, -2, -3]);
    for (const d of parsedCmp.defs) {
      if (!origSet.has(d.id)) {
        while (used.has(negId)) negId--;
        fixMap.set(d.id, negId);
        used.add(negId);
        negId--;
      }
    }
    compactedBase = fixMap.size > 0 ? remapExternalCalls(res.bytecode, fixMap) : res.bytecode;
    compactStats = {
      rawBaseBytes: rawBase.length,
      compactedBaseBytes: compactedBase.length,
      savedBytes: rawBase.length - compactedBase.length,
      outlinesAdded: res.outlinesAdded,
    };
  }
  const blob = Uint8Array.from([...compactedBase, ...dispatchTail]);
  return {blob, bytes: blob.length, rawBaseBytes: rawBase.length, compactStats};
}
