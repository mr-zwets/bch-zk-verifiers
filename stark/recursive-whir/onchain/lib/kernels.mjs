// Optimized CashVM (BCH 2026) OP_DEFINE core library for Recursive-WHIR (Outer Non-ZK M0=19, m_fin=6):
//   - 1-OP_MUL 42Bx42B Kronecker MULE, SQE & MULE_PK (X^3 - 7, 17-byte slots)
//   - CashIR Lean-4-certified MULE_PK, UNP_F, UNP_EF, PK_EF, OBS, CANON17, UNPK_SK
//   - 6-table 24-bit POW6 (exact for 22/21-bit Tree 0/1/2 indices, ZERO squarings!)
//   - Post-Order DFS MERKLE_PRUNED (handles height 22 on Tree 0/1 and height 21 on Tree 2!)
//   - FOLD_T0_BASE_K5 (8x fused QUAD_STEP + 3-level PAIRK for 32 base elems)
//   - FOLD_EXT_K4 (4-level PAIRK for 16 EF elems + free u_inv = ybi^16; shared by Tree 1 & Tree 2! NO FOLD_EXT_K3!)
//   - EVAL_EQ_POW_BASE (fast shift-query eq(pow_m(u_base), z_blob))
//   - PACK_FP + Kronecker-16 grouped Horner FINAL_EVAL (64 EFs = 1,536 B, GH=16, GG=4 -> u^63!)
import {asm} from './asm.mjs';
import {P, fInv, fPow, twoAdicGen, bitrev} from './js_ref.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  MULE_PK as IR_MULE_PK,
  UNP_F as IR_UNP_F, UNP_EF as IR_UNP_EF, PK_EF as IR_PK_EF,
  OBS as IR_OBS, CANON17 as IR_CANON17, UNPK_SK as IR_UNPK_SK,
} from '../../../cashir/kernels/whir_kernels.mjs';

const B0 = Uint8Array.of(0);
const P2 = 2n * P;
export const INV_32 = fInv(32n);
export const INV_16 = fInv(16n);

export const W28_INV = fInv(twoAdicGen(28));
export const W27_INV = fInv(twoAdicGen(27));
export const W26_INV = fInv(twoAdicGen(26));
export const W25_INV = fInv(twoAdicGen(25));
export const W23 = twoAdicGen(23);
export const W22 = twoAdicGen(22);

// 17-byte slot parameters (max bound <= 53*P^2 < 2^135 after 4 unreduced levels!)
export const SL = 17;
export const SHL = 8 * SL; // 136 bits
export const SK = SL;
export const SHK = SHL;
const B_SLOT = 1n << BigInt(SHL);
const BIAS_LANE = 54n * P * P;
export const BIAS_PACKED = BIAS_LANE * (1n + B_SLOT + B_SLOT * B_SLOT);
export const P_PACKED = P * (1n + B_SLOT + B_SLOT * B_SLOT);

function makeRotArray(logOrder) {
  const wInv = fInv(twoAdicGen(logOrder));
  const pairs = 1 << (logOrder - 1);
  const out = [];
  for (let m = 0; m < pairs; m++) out.push(fPow(wInv, bitrev(m, logOrder - 1)));
  return out;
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

export const ROTS = {
  5: makeRotArray(5),
  4: makeRotArray(4),
  3: makeRotArray(3),
  2: makeRotArray(2),
  1: makeRotArray(1),
};

// Precomputed negated-butterfly shifts for 8 fused Level 0+1 quads of K0 = 5 (k = 7 down to 0: [s1, s2, s0])
const QSH_LIST_K5 = Array.from({length: 8}, (_, idx) => {
  const k = 7 - idx;
  return [rotToNegShift(ROTS[4][k]), rotToNegShift(ROTS[5][2 * k + 1]), rotToNegShift(ROTS[5][2 * k])];
});

export const FN = {
  MULE: 1,
  SQE: 2,
  ADDE: 3,
  SUBE: 4,
  MULF: 5,
  UNP_F: 6,
  UNP_EF: 7,
  PK_EF: 8,
  MK_POW: 9,
  SQZ_EF: 10,
  CHK_POW: 11,
  MERKLE_PRUNED: 12,
  COLSK: 13,
  PAIRK: 14,
  UNPK_SK: 15,
  POW6: 16,
  QUAD_STEP: 17,
  FOLD_T0_BASE_K5: 18,
  PACK_FP: 19,
  FINAL_EVAL: 20,
  OBS: 21,
  SQZ_Q_VERIFY: 22,
  FOLD_EXT_K4: 23,
  PREP_EQ2: 24,
  EVAL_EQ_POW_BASE: 25,
  EQ2_STEP: 27,
  // 17B-slot Kronecker primitives
  MUL_COL17_PK: 41,
  CANON17: 42,
  P_PK: 54,
  MULE_PK: 57,
  // Recursive-WHIR outer ops (NO GKR, NO Libra!)
  SC_DEG2: 26,
  SC_DEG8: 29,
  EVAL_EQ: 30,
  EVAL_SHIFT_T_13: 31,
  EVAL_W0_REC: 33,
  EVAL_FINAL_MLE: 34,
};

export function buildCoreDefs() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const defIR = (id, irFn, opts = {}) => defs.push(asm(compileFn(irFn, opts).bytecode, id, 'DEFINE'));

  // 1. MULE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN.MULE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'TOALTSTACK',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'FROMALTSTACK',
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN.UNPK_SK, 'INVOKE',
  );

  // 57. MULE_PK (CashIR Lean-4-certified!)
  defIR(FN.MULE_PK, IR_MULE_PK);

  // 2. SQE: [a0, a1, a2] -> [r0, r1, r2]
  def(FN.SQE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
    'DUP', 'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN.UNPK_SK, 'INVOKE',
  );

  // 3. ADDE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN.ADDE,
    3, 'ROLL', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 4. SUBE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN.SUBE,
    3, 'ROLL', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'SUB', P2, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 5. MULF: [a0, a1, a2, s] -> [r0, r1, r2]
  def(FN.MULF,
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'MUL', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 6..8. UNP_F, UNP_EF, PK_EF (CashIR!)
  defIR(FN.UNP_F, IR_UNP_F);
  defIR(FN.UNP_EF, IR_UNP_EF);
  defIR(FN.PK_EF, IR_PK_EF);

  // 9. MK_POW: [base, nTables] -> [T0..T_{n-1}]
  {
    const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
    def(FN.MK_POW,
      'TOALTSTACK',
      'BEGIN',
        1, 9, 'NUM2BIN', 'OVER', 3, 'TOALTSTACK',
        'BEGIN',
          ...entry, ...entry, ...entry, ...entry, ...entry,
          'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
        'UNTIL',
        'FROMALTSTACK', 'DROP', 'ROT', 'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
    );
  }

  // 16. POW6: [T0..T5, exp_24bit] -> [T0..T5, base^exp mod P] (6 x 4-bit lookups for <= 24-bit indices!)
  {
    const lut9 = (d) => [
      'DUP', 3, 'LSHIFTNUM', 'ADD',
      d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
    ];
    def(FN.POW6,
      'DUP', 20, 'RSHIFTNUM', ...lut9(2),
      'OVER', 16, 'RSHIFTNUM', 16, 'MOD', ...lut9(4), 'MUL', P, 'MOD',
      'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
      'OVER', 8,  'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
      'OVER', 4,  'RSHIFTNUM', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
      'SWAP', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
    );
  }

  // 21. OBS (CashIR!): [st, msg] -> [SHA256(st || 0x00 || msg)]
  defIR(FN.OBS, IR_OBS);

  // 10. SQZ_EF: [st] -> [st', c0, c1, c2]
  def(FN.SQZ_EF,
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
  def(FN.CHK_POW,
    'ROT', Uint8Array.of(3), 'CAT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 12. MERKLE_PRUNED (Post-Order DFS, handles any height h <= 31!): [root_32B, height, layer_blob, sibs_blob] -> []
  def(FN.MERKLE_PRUNED,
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
  def(FN.COLSK,
    'DUP', SHK, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );

  // 14. PAIRK: [R0, R1, R2, xi, v0_pk, v1_pk] -> [R0, R1, R2, out_pk]
  def(FN.PAIRK,
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS_PACKED, 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 4, 'PICK', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 4, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  );

  // 17. QUAD_STEP (Fused Base-Field Level 0+1 butterfly for 4 base elems = 32B):
  //     [C0(6), C1(5), C01(4), s1(3), s2(2), s0(1), quad32B(0)] -> [C0(3), C1(2), C01(1), w_k_pk(0)]
  def(FN.QUAD_STEP,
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
  def(FN.MUL_COL17_PK,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
  );

  // 42. CANON17 (CashIR!)
  defIR(FN.CANON17, IR_CANON17);

  // 54. P_PK: [] -> [P_PACKED]
  def(FN.P_PK, P_PACKED);

  // 15. UNPK_SK (CashIR!)
  defIR(FN.UNPK_SK, IR_UNPK_SK);

  // Shared helper: direct PAIRK level (ord = log2(2*pairs), rOff = depth of R_cur[2] below v0)
  const emitLevelDirect = (ord, pairs, rOff) => {
    const ops = [];
    const baseD = 2 * pairs + rOff;
    ops.push('FROMALTSTACK', baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK');
    for (let m = pairs - 1; m >= 0; m--) {
      const {s, neg} = rotToSignedShift(ROTS[ord][m]);
      ops.push(
        3, 'PICK', ...(s === 0 ? [] : [s, 'LSHIFTNUM', P, 'MOD']),
        ...(neg ? [5, 'ROLL', 6, 'ROLL'] : [6, 'ROLL', 6, 'ROLL']),
        FN.PAIRK, 'INVOKE',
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

  // 18. FOLD_T0_BASE_K5: 32 base elems (256B) -> 8x QUAD_STEP + 3-level PAIRK (4+2+1 pairs)!
  //     Stack in:  [A0_pk(1), A1_pk(1), R2(3), R3(3), R4(3), leaf_256B, ybi] (11 hoisted items!)
  //     Stack out: [11_h, final_pk] (scaled by 32 -> caller multiplies by INV_32!)
  def(FN.FOLD_T0_BASE_K5,
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi1
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi2
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi3
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi4
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',               // alt: [ybi2, ybi3, ybi4] (ybi2 on top!)
    12, 'PICK', 'MUL', FN.CANON17, 'INVOKE',                // C1 = canon(A1_pk * ybi1)
    'SWAP', 13, 'PICK', 'MUL', FN.CANON17, 'INVOKE',        // C0 = canon(A0_pk * ybi0)
    'SWAP', '2DUP', FN.MULE_PK, 'INVOKE',                   // [11_h, leaf_256B(3), C0(2), C1(1), C01(0)]
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',               // alt: [ybi4, ybi3, ybi2, C01, C1, C0]
    128, 'SPLIT',
    'SWAP', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    4, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',       // [11_h, q0..q7] (q7 on top!)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [11_h, q0..q7, C0, C1, C01]
    ...QSH_LIST_K5.flatMap(([s1, s2, s0]) => [s1, s2, s0, 6, 'ROLL', FN.QUAD_STEP, 'INVOKE', 'TOALTSTACK']),
    '2DROP', 'DROP',
    ...Array.from({length: 8}, () => 'FROMALTSTACK'),       // [11_h, w0..w7]
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
  );

  // 23. FOLD_EXT_K4 (shared by Tree 1 AND Tree 2!):
  //     16 EF elems (384B = 4x96B chunked!) -> HFN.UNP_PK_CANON (ID 37) + 4-level PAIRK + free u_inv = ybi^16!
  def(FN.FOLD_EXT_K4,
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi1 = ybi^2
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi2 = ybi^4
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi3 = ybi^8
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // u_inv = ybi^16
    'TOALTSTACK',                                           // alt: [u_inv]
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt (top->bot): [ybi0, ybi1, ybi2, ybi3, u_inv]
    'BEGIN',
      96, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', 37, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', 37, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', 37, 'INVOKE', 'SWAP',
      37, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    ...emitLevelDirect(4, 8, 11),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
    'FROMALTSTACK',                                         // [12_h, final_pk, u_inv]
  );

  // 24. PREP_EQ2: [zBlob_48pB] -> [c00_0, c10_0, c01_0, c11_0, ..., c00_{p-1}, c10_{p-1}, c01_{p-1}, c11_{p-1}]
  //     Precomputes 2-bit eq quads (1 MULE_PK/pair) so EVAL_EQ_POW_BASE cuts MULE_PK & CANON17 in half (-1.83M ops)!
  {
    const Z9 = new Uint8Array(9);
    const pk24To17 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
      'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
    ];
    def(FN.PREP_EQ2,
      'BEGIN',
        48, 'SPLIT', 'TOALTSTACK',
        24, 'SPLIT',
        ...pk24To17, 'SWAP', ...pk24To17, 'SWAP',
        '2DUP', FN.MULE_PK, 'INVOKE',
        'DUP', '1ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB', FN.CANON17, 'INVOKE',
        3, 'PICK', 'DUP', 'ADD', 3, 'PICK', 'ADD', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD', '1SUB', 2, 'PICK', 'DUP', 'ADD', 'SUB', FN.CANON17, 'INVOKE',
        3, 'PICK', 'DUP', 'ADD', 5, 'PICK', 'ADD', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD', '1SUB', 3, 'PICK', 'DUP', 'ADD', 'SUB', FN.CANON17, 'INVOKE',
        3, 'ROLL', 2, 'LSHIFTNUM', '1ADD', FN.P_PK, 'INVOKE', 2, 'LSHIFTNUM', 'ADD',
        4, 'ROLL', 'DUP', 'ADD', 'SUB', 4, 'ROLL', 'DUP', 'ADD', 'SUB', FN.CANON17, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
    );
  }

  // 27. EQ2_STEP: [..., quads(4*p), acc(2), rem(1), u0(0)] -> [..., acc(2), rem(1), g_k(0)] | alt: [uNext]
  def(FN.EQ2_STEP,
    'DUP', 'DUP', 'MUL', P, 'MOD',
    'DUP', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',
    '2DUP', 'MUL', P, 'MOD',
    3, 'PICK', 2, 'LSHIFTNUM', 2, 'ADD',
    'DUP', 'PICK', 'ROT', 'MUL',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'OVER', '1ADD', 'PICK', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'PICK', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 25. EVAL_EQ_POW_BASE (2-bit paired!): [quads(4*p), nPairs, u_base] -> [quads(4*p), eq_pk17]
  def(FN.EVAL_EQ_POW_BASE,
    0, 'ROT', 'ROT',
    FN.EQ2_STEP, 'INVOKE',
    'ROT', 'DROP', 'SWAP', '1SUB', 'FROMALTSTACK',
    'BEGIN',
      FN.EQ2_STEP, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE',
      'SWAP', '1SUB', 'DUP', 'NOT', 'SWAP', 'FROMALTSTACK', 'ROT',
    'UNTIL',
    '2DROP',
  );

  // 19. PACK_FP (m_fin = 6: 64 EFs = 1,536 B): [a_final_1536B] -> [c0_pk, ..., c63_pk]
  {
    const Z9 = new Uint8Array(9);
    const pack1 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', Z9, 'SWAP', 'CAT', 'CAT',
      Z9, 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
    ];
    def(FN.PACK_FP,
      384, 'SPLIT', 384, 'SPLIT', 384, 'SPLIT',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      4, 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'BEGIN',
          96, 'SPLIT', 'TOALTSTACK',
          24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
          24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
          24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
          ...pack1,
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
        'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
  }

  // 20. FINAL_EVAL (m_fin = 6: 64 EFs, GH=16, GG=4): [c0_pk..c63_pk, u_inv] -> [c0_pk..c63_pk, u_inv^63, e0, e1, e2]
  //     Evaluates P_rev(u_inv) = sum_{i=0}^{63} c[63-i] * u_inv^i = u_inv^63 * a_final(u_inv^{-1})!
  {
    const GH = 16, GG = 4;
    const body = [];
    const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];
    body.push('DUP');
    for (let i = 1; i < GH; i++) body.push(...uStep);
    body.push('DROP'); // stack top: [u^1(15), ..., u^15(1), u^16(0)]
    for (let g = GG - 1; g >= 0; g--) {
      if (g === GG - 1) {
        body.push(GH + GH * g, 'PICK');
      } else {
        body.push('OVER', 'MUL', GH + 1 + GH * g, 'PICK', 'ADD');
      }
      for (let j = 1; j < GH; j++) {
        body.push(GH + 1 + GH * g + j, 'PICK', GH + 2 - j, 'PICK', 'MUL', 'ADD');
      }
      body.push(g > 0 ? FN.CANON17 : FN.UNPK_SK, 'INVOKE');
    }
    // Compute u^63 = u^16 * u^16 * u^16 * u^15 = (u^16)^2 * u^16 * u^15!
    body.push(
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'DUP', 'DUP', 'MUL', P, 'MOD',             // u^32
      'MUL', P, 'MOD',                           // u^48
      'MUL', P, 'MOD',                           // u^63 (consumes u^16 and u^15 -> 14 items u^1..u^14 left!)
      'TOALTSTACK',
      ...Array.from({length: 7}, () => '2DROP'), // drop u^1..u^14
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    def(FN.FINAL_EVAL, ...body);
  }

  // 22. SQZ_Q_VERIFY: [st, count, mask1, q_blob, pos_blob] -> [st']
  def(FN.SQZ_Q_VERIFY,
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
