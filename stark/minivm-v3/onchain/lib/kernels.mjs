// Optimized CashVM (BCH 2026) OP_DEFINE library for 1-Round WHIR-M1-D13 (M0=13, LB0=12, K0=6, TREE0_H=19):
//   - 1-OP_MUL 42Bx42B Kronecker MULE, SQE & MULE_PK (X^3 - 7, 17-byte slots)
//   - Zero-altstack UNP_EF with canonical < P MAX check
//   - 5-table 20-bit POW5 (exact for 19-bit Tree 0 indices, ZERO squarings, ZERO MSB branch!)
//   - Post-Order DFS MERKLE_PRUNED (binary 384B pre-chunking + 21.5-op sentinel-bit loop)
//   - Fused Base-Field Level 0+1 QUAD_STEP (16 quads) + T0_FOLD4 (15 pairs, LSHIFTNUM +-2^s, ZERO mid-reductions!)
//   - Kronecker-32 grouped Horner FINAL_EVAL (17-byte slots)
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
export const INV_64 = fInv(64n);

// 17-byte slot parameters:
// After fused Level 0+1: M_1 = 4*P^2 + 4*P.
// After 4 unreduced PAIRK levels (8+4+2+1 pairs): M_2=11*P^2, M_3=25*P^2, M_4=53*P^2, M_5=109*P^2 < 128*2^128 = 2^135!
// With BIAS_LANE = 54*P^2: diff + BIAS in [1*P^2, 107*P^2] < 2^135 (positive signed 17B max)!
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

function rotToPosShift(x) {
  const {s, neg} = rotToSignedShift(x);
  return neg ? s + 96 : s;
}

function rotToNegShift(x) {
  // Compute s in [0, 191] such that -2^s ≡ x (mod P), i.e., 2^s ≡ -x (mod P).
  // Since >50% of ROTS[5] & ROTS[6] are negative (-2^s, s<96), flipping (a-b) -> (b-a)
  // BOTH deletes 2 SWAPs inside QUAD_STEP AND shortens average shift by 18 bits!
  const {s, neg} = rotToSignedShift(x);
  return neg ? s : (s === 0 ? 96 : s + 96);
}

export const ROTS = {
  6: makeRotArray(6),
  5: makeRotArray(5),
  4: makeRotArray(4),
  3: makeRotArray(3),
  2: makeRotArray(2),
  1: makeRotArray(1),
};

// Precomputed negated-butterfly shifts for the 16 fused Level 0+1 quads (k = 15 down to 0: [s1, s2, s0])
const QSH_LIST = Array.from({length: 16}, (_, idx) => {
  const k = 15 - idx;
  return [rotToNegShift(ROTS[5][k]), rotToNegShift(ROTS[6][2 * k + 1]), rotToNegShift(ROTS[6][2 * k])];
});

export const W25_INV = fInv(twoAdicGen(25));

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
  POW5: 50,
  SQZ_EF: 10,
  CHK_POW: 11,
  MERKLE_PRUNED: 12,
  COLSK: 13,
  PAIRK: 14,
  QUAD_STEP: 47,
  UNPK_SK: 15,
  T0_FOLD4: 16,
  FOLD_T0_BASE_K6: 18,
  PACK_FP: 19,
  FINAL_EVAL: 20,
  OBS: 21,
  SQZ_Q_VERIFY: 22,
  // 17B-slot Kronecker primitives
  MUL_COL17_PK: 41,
  CANON17: 42,
  EXPAND_EQ: 43,
  MUL_COL17_CANON: 52,
  P_PK: 54,
  MULE_PK: 57,
  // Head/Code ops (IDs 23..31)
  SC_DEG2: 23,
  SC_DEG8: 24,
  EVAL_EQ: 25,
  EVAL_AIR: 27,
  EVAL_SHIFT_T: 28,
  EVAL_W0: 29,
  EVAL_FINAL_MLE: 31,
};

export function buildCoreDefs() {
  const defs = [];
  const def = (id, ...body) => {
    defs.push(asm(asm(...body), id, 'DEFINE'));
  };
  const defIR = (id, irFn, opts = {}) => {
    const c = compileFn(irFn, opts);
    defs.push(asm(c.bytecode, id, 'DEFINE'));
  };

  // 1. MULE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2] (1-OP_MUL 42Bx42B Kronecker mod X^3 - 7!)
  def(FN.MULE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'TOALTSTACK',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'FROMALTSTACK',
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN.UNPK_SK, 'INVOKE',
  );

  // 57. MULE_PK (CashIR-compiled + Lean-4-certified!)
  defIR(FN.MULE_PK, IR_MULE_PK);

  // 2. SQE: [a0, a1, a2] -> [r0, r1, r2]
  def(FN.SQE,
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
    'DUP', 'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN.UNPK_SK, 'INVOKE',
  );

  // 3. ADDE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2] (tight hand-tuned: -22 B & -420 opCost vs generic IR)
  def(FN.ADDE,
    3, 'ROLL', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 4. SUBE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2] (tight hand-tuned: -47 B & -319 opCost vs generic IR)
  def(FN.SUBE,
    3, 'ROLL', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'SUB', P2, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 5. MULF: [a0, a1, a2, s] -> [r0, r1, r2] (tight hand-tuned: -26 B & -508 opCost vs generic IR)
  def(FN.MULF,
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'MUL', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 6..8. UNP_F, UNP_EF (Lean-4-certified!), PK_EF (-3 B & -116 opCost!) — CashIR-compiled!
  defIR(FN.UNP_F, IR_UNP_F);
  defIR(FN.UNP_EF, IR_UNP_EF);
  defIR(FN.PK_EF, IR_PK_EF);

  // 9. MK_POW: [base, nTables] -> [T0..T_{n-1}] (5-unrolled 4-bit radix 144B tables, 9B/entry = zero B0 CAT!)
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

  // 50. POW5: [T0..T4, exp_20bit] -> [T0..T4, base^exp mod P] (5 x 4-bit lookups, ZERO squarings!)
  {
    const lut9 = (d) => [
      'DUP', 3, 'LSHIFTNUM', 'ADD',
      d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
    ];
    def(FN.POW5,
      'DUP', 16, 'RSHIFTNUM', ...lut9(2),
      'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(4), 'MUL', P, 'MOD',
      'OVER', 8, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
      'OVER', 4, 'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
      'SWAP', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
    );
  }

  // 21. OBS (CashIR-compiled!): [st, msg] -> [SHA256(st || 0x00 || msg)]
  defIR(FN.OBS, IR_OBS);

  // 10. SQZ_EF (M1 exact bias-free rejection sampling over F_{p^3}): [st] -> [st', c0, c1, c2]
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

  // 11. CHK_POW (M3 domain-separated PoW tag 0x03): [st, nonce_8B, thresh] -> [st']
  def(FN.CHK_POW,
    'ROT', Uint8Array.of(3), 'CAT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 12. MERKLE_PRUNED (Post-Order DFS + binary 384B pre-chunking + per-leaf refill + 21.5-op sentinel-bit loop!):
  //     [root_32B, height, layer_blob, sibs_blob] -> []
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

  // 13. COLSK: [a0, a1, a2] -> [R0, R1, R2] (17B-slot rotation columns for X^3 - 7)
  def(FN.COLSK,
    'DUP', SHK, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );

  // 14. PAIRK (keep-R 17B-slot Kronecker for small Levels 1..3 where SCALE_R doesn't pay off!):
  //     [R0, R1, R2, xi, v0_pk, v1_pk] -> [R0, R1, R2, out_pk]
  def(FN.PAIRK,
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS_PACKED, 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 4, 'PICK', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 4, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  );

  // 47. QUAD_STEP (Fused Base-Field Level 0+1 butterfly for 4 base elems = 32B -> 1 packed EF w_k <= 4*P^2!):
  //     Uses negated-butterfly differences (b-a, d-c, d23-d01, s23-s01) with rotToNegShift:
  //     deletes 2 SWAPs per call AND shortens 28/48 shifts by 96 bits (-12 B per shift)!
  //     Stack in:  [C0(6), C1(5), C01(4), s1(3), s2(2), s0(1), quad32B(0)]
  //     Stack out: [C0(3), C1(2), C01(1), w_k_pk(0)]
  def(FN.QUAD_STEP,
    16, 'SPLIT', 'SWAP',
    8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',     // [b(1), a(0)] -> SUB gives (b - a)!
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD', 'TOALTSTACK',
    'SWAP', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',     // [d(1), c(0)] -> SUB gives (d - c)!
    '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    3, 'ROLL', 'LSHIFTNUM', P, 'MOD',
    'FROMALTSTACK',                                          // [d23r2(1), d01r0(0)] -> SUB gives (d23r2 - d01r0)!
    '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
    4, 'PICK', 'LSHIFTNUM', P, 'MOD',
    5, 'PICK', 'MUL',
    'SWAP', 7, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',
    '2DUP', 'ADD', 'ROT', 'ROT', 'SWAP', 'SUB', P2, 'ADD',   // [s01, s23] -> SWAP SUB gives (s23 - s01)!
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

  // 42. CANON17 (CashIR-compiled!): [v_pk] -> [v_pk_canon]
  defIR(FN.CANON17, IR_CANON17);

  // 52. MUL_COL17_CANON: [R0, R1, R2, v_pk] -> [canon(v*R)] (drops 3 redundant input P MODs!)
  def(FN.MUL_COL17_CANON,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD',
  );

  // 54. P_PK: [] -> [P_PACKED]
  def(FN.P_PK, P_PACKED);

  // 43. EXPAND_EQ: [r_blob_24kB] -> [eq_0 .. eq_{2^k - 1}] (k >= 2, branch-free!)
  {
    const unp24 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    ];
    const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
    def(FN.EXPAND_EQ,
      1, 'OVER', 'SIZE', 'NIP', 24, 'DIV', 'LSHIFTNUM', 'TOALTSTACK',
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
      -1, 'SWAP', ...unp24,
      ...pk17, 'DUP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', 'SWAP',
      'BEGIN',
        'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        -1, 'TOALTSTACK',
        ...unp24, FN.COLSK, 'INVOKE',
        'BEGIN',
          3, 'ROLL',
          3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'PICK',
          FN.MUL_COL17_CANON, 'INVOKE',
          'DUP', 'TOALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
          3, 'PICK', 0, 'LESSTHAN',
        'UNTIL',
        '2DROP', 'DROP',
        'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      'FROMALTSTACK', 'ROLL', 'DROP',
    );
  }

  // 15. UNPK_SK (CashIR-compiled!): [v_pk] -> [v0, v1, v2]
  defIR(FN.UNPK_SK, IR_UNPK_SK);

  // Direct PAIRK for Levels 4, 3, 2, 1 (8, 4, 2, 1 pairs): avoids SCALE_R + PAIRK_SH bloat (-180 B & faster!)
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

  // 16. T0_FOLD4 (4-level folder after Fused Level 0+1: 8 + 4 + 2 + 1 = 15 pairs!):
  //     Stack in: [R2(3), R3(3), R4(3), R5(3), w0..w15] | alt (top->bot): [ybi2, ybi3, ybi4, ybi5]
  //     Stack out: [R2..R5, final_pk]
  def(FN.T0_FOLD4,
    ...emitLevelDirect(4, 8, 11),
    ...emitLevelDirect(3, 4, 8),
    ...emitLevelDirect(2, 2, 5),
    ...emitLevelDirect(1, 1, 2),
  );

  // 18. FOLD_T0_BASE_K6 (Pre-split 512B -> 16x32B + 16x QUAD_STEP + T0_FOLD4!):
  //     Also computes u = ybi^64 for FREE from ybi5^2!
  //     Stack in:  [A0_pk(1), A1_pk(1), R2(3), R3(3), R4(3), R5(3), leaf_512B, ybi] (14 hoisted items!)
  //     Stack out: [14_h, final_pk, u]
  def(FN.FOLD_T0_BASE_K6,
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi1
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi2
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi3
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi4
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi5
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // u = ybi^64
    'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt: [ybi2..ybi5, u] | stack top: [leaf(2), ybi0(1), ybi1(0)]
    15, 'PICK', 'MUL', FN.CANON17, 'INVOKE',                // C1 = canon(A1_pk * ybi1)
    'SWAP', 16, 'PICK', 'MUL', FN.CANON17, 'INVOKE',        // C0 = canon(A0_pk * ybi0)
    'SWAP', '2DUP', FN.MULE_PK, 'INVOKE',                   // [14_h, leaf(3), C0(2), C1(1), C01(0)]
    // Pre-split leaf_512B into [q0..q15] BELOW [C0, C1, C01] (15 splits total, zero SIZE SUB!)
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',               // [14_h, leaf_512B] | alt: [..., C01, C1, C0]
    128, 'SPLIT', 128, 'SPLIT', 128, 'SPLIT',
    3, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    6, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    9, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',
    12, 'ROLL', 32, 'SPLIT', 32, 'SPLIT', 32, 'SPLIT',      // [14_h, q0..q15] (q15 on top!)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [14_h, q0..q15, C0(2), C1(1), C01(0)]
    ...QSH_LIST.flatMap(([s1, s2, s0]) => [s1, s2, s0, 6, 'ROLL', FN.QUAD_STEP, 'INVOKE', 'TOALTSTACK']),
    '2DROP', 'DROP',                                        // drop C01, C1, C0
    ...Array.from({length: 16}, () => 'FROMALTSTACK'),      // [14_h, w0..w15]
    FN.T0_FOLD4, 'INVOKE',
    'FROMALTSTACK',                                         // [14_h, final_pk, u]
  );

  // 19. PACK_FP (forward 4-quarter x 4-unrolled, 12-op pack1!): [a_final_3072B] -> [c0_pk, ..., c127_pk]
  {
    const Z9 = new Uint8Array(9);
    const pack1 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', Z9, 'SWAP', 'CAT', 'CAT',
      Z9, 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
    ];
    def(FN.PACK_FP,
      768, 'SPLIT', 768, 'SPLIT', 768, 'SPLIT',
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

  // 20. FINAL_EVAL (GH=16, GG=8, unrolled u^1..u^16, packed 17B-slot accumulator!):
  //     Saves ~60k opCost per Tree input vs looped GH=32 while keeping blob1 <= 9,895 B!
  //     Evaluates sum_{j=0}^{127} c_{127-j} * u^j = u^127 * a_final(u^{-1})!
  {
    const GH = 16;
    const GG = 8;
    const body = [];
    const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];
    // Compute [u^1(15), u^2(14), ..., u^15(1), u^16(0)] with ZERO loop overhead!
    body.push('DUP');
    for (let i = 1; i < GH; i++) body.push(...uStep);
    body.push('DROP');
    // Stack: [c0_pk(143), ..., c127_pk(16), u^1(15), ..., u^15(1), u^16(0)]
    for (let g = GG - 1; g >= 0; g--) {
      if (g === GG - 1) {
        body.push(GH + GH * g, 'PICK');                       // j=0: c_15 -> acc(0), u^16(1)
      } else {
        body.push('OVER', 'MUL', GH + 1 + GH * g, 'PICK', 'ADD'); // acc*u^16 + c_{127-16*g}
      }
      for (let j = 1; j < GH; j++) {
        body.push(GH + 1 + GH * g + j, 'PICK', GH + 2 - j, 'PICK', 'MUL', 'ADD');
      }
      body.push(g > 0 ? FN.CANON17 : FN.UNPK_SK, 'INVOKE');
    }
    // Stack: [..., u^1(18), ..., u^15(4), u^16(3), e0(2), e1(1), e2(0)]
    // Compute u^127 = u^15 * (u^16)^7 = u^15 * u^16 * u^32 * u^64:
    body.push(
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',               // [..., u^1(15), ..., u^15(1), u^16(0)]
      'DUP', 'DUP', 'MUL', P, 'MOD',                          // [..., u^15(2), u^16(1), u^32(0)]
      'DUP', 'DUP', 'MUL', P, 'MOD',                          // [..., u^15(3), u^16(2), u^32(1), u^64(0)]
      'MUL', P, 'MOD',                                        // [..., u^15(2), u^16(1), u^96(0)]
      'MUL', P, 'MOD',                                        // [..., u^15(1), u^112(0)]
      'MUL', P, 'MOD',                                        // [..., u^1(14), ..., u^14(1), u^127(0)]
      'TOALTSTACK',
      ...Array.from({length: 7}, () => '2DROP'),              // drop u^1..u^14 (14 items!)
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [u^127(3), e0(2), e1(1), e2(0)]
    );
    def(FN.FINAL_EVAL, ...body);
  }

  // 22. SQZ_Q_VERIFY (O(1) pos_blob lookup + bitmask!): [st, count, mask1, q_blob, pos_blob] -> []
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
    Uint8Array.of(0, 0, 0, 0), 0,
    'BEGIN',
      5, 'PICK', Uint8Array.of(2), 'CAT', 'OVER', 1, 'NUM2BIN', 'CAT', 'SHA256',
      'BEGIN',
        'FROMALTSTACK', 'SIZE', 'IF',
          1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
          'DUP', 5, 'PICK', 'LESSTHAN', 'VERIFY',
          'SWAP', 4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 7, 'PICK', 'MOD',
          6, 'PICK', 3, 'PICK', 2, 'LSHIFTNUM',
          'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
          'NUMEQUALVERIFY',
          'SWAP', 1, 'SWAP', 'LSHIFTNUM', 4, 'NUM2BIN',
          3, 'ROLL', 'OR', 'ROT', 'ROT',
        'ELSE',
          'TOALTSTACK', 'DROP', new Uint8Array(0),
        'ENDIF',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', '1ADD',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'DROP',
    B0, 'CAT', 'BIN2NUM',
    1, 'ROT', 'LSHIFTNUM', '1SUB', 'NUMEQUALVERIFY',
    '2DROP', 'DROP',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
