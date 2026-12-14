// Compact CashVM (BCH 2026) OP_DEFINE library for whir-m1-d13 HEAD & CODE verification:
//   - SC_DEG2 (7-rd Shift SC + 6-rd R0 SC + 7-rd Final SC)
//   - SC_DEG8 (7-rd deg-8 Zerocheck using fast 17B-slot COLSK + MUL_COL17_PK Horner!)
//   - EVAL_EQ (k=5, k=7)
//   - EVAL_SHIFT_T (128-row 3+1-phase cyclic shift bijection T)
//   - EVAL_AIR (109-constraint 40-S-box D13-d7-3ph: SBOX7_PK, unrolled MI_PK, 4 cached H8/HME!)
//   - EVAL_W0 (M0=13 analytic weight + block-spread Libra masks)
//   - EVAL_FINAL_MLE (128-coeff monomial MLE with canonical < P check on all 384 lanes)
import {asm} from './asm.mjs';
import {P, INV_2, INV_105, u64le, MATRIX_DIAG_8, IV_NF, rcPhaseTable} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';
import {Type, fn} from '../../../cashir/src/ir.mjs';
import {compileFn} from '../../../cashir/src/compile.mjs';
import {
  M4_PK as IR_M4_PK, ME_PK as IR_ME_PK, SBOX7_PK as IR_SBOX7_PK,
} from '../../../cashir/kernels/whir_kernels.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const NEG_INV_2 = P - INV_2; // MATRIX_DIAG_8[5]

// 768 B phase round-constant table (v2: includes t[0][0..8] = RC_INIT[0]! Zero RC_INIT0_BLOB!)
const RCT = rcPhaseTable();
const RC_PHASE_BLOB = Uint8Array.from(Buffer.concat(
  Array.from({length: 32}, (_, c) => Buffer.concat([u64le(RCT[0][c]), u64le(RCT[1][c]), u64le(RCT[2][c])]))
));

// CashIR kernels for 32-S-box Phase-0 M_E^{-1} linear recovery (zero manual stack indices!)
// Cyclic 1-row helper `M4_INV35_ROW(a, b, c, d, bias45) = 3*b + 17*d + bias45 - 4*a - 11*c` (saves ~60 B!)
const IR_M4_INV35_ROW = fn(
  'M4_INV35_ROW',
  [['a', Type.PackedEF], ['y', Type.PackedEF], ['c', Type.PackedEF], ['d', Type.PackedEF], ['bias', Type.PackedEF]],
  [Type.PackedEF],
  (b, {a, y, c, d, bias}) => {
    b.ret(b.sub(b.sub(b.add(b.add(b.mul(y, 3), b.mul(d, 17)), bias), b.mul(a, 4)), b.mul(c, 11)));
  },
);

const IR_M4_INV35_P = fn(
  'M4_INV35_P',
  [['a', Type.PackedEF], ['y', Type.PackedEF], ['c', Type.PackedEF], ['d', Type.PackedEF], ['pPk', Type.PackedEF]],
  [Type.PackedEF, Type.PackedEF, Type.PackedEF, Type.PackedEF],
  (b, {a, y, c, d, pPk}) => {
    const bias = b.let('bias45', b.mul(pPk, 45));
    const r0 = b.call(IR_M4_INV35_ROW, a, y, c, d, bias);
    const r1 = b.call(IR_M4_INV35_ROW, y, c, d, a, bias);
    const r2 = b.call(IR_M4_INV35_ROW, c, d, a, y, bias);
    const r3 = b.call(IR_M4_INV35_ROW, d, a, y, c, bias);
    b.ret(r3, r2, r1, r0); // r0 on TOS -> exact HORNER_PK order!
  },
);

const IR_ME_INV_SPLIT = fn(
  'ME_INV_SPLIT',
  [...Array.from({length: 8}, (_, i) => [`c${i}`, Type.PackedEF]), ['pPk', Type.PackedEF]],
  Array.from({length: 8}, () => Type.PackedEF),
  (b, args) => {
    const pPk = args.pPk;
    const u = [0, 1, 2, 3].map((j) => b.sub(b.add(b.mul(args[`c${j}`], 2), pPk), args[`c${j + 4}`]));
    const v = [0, 1, 2, 3].map((j) => b.sub(b.add(b.mul(args[`c${j + 4}`], 2), pPk), args[`c${j}`]));
    b.ret(v[0], v[1], v[2], v[3], u[0], u[1], u[2], u[3]);
  },
);

export const HFN = {
  UNPF_FAST: 32,
  GET_EF: 33,
  ONE_M: 34,
  UNP_REV_PK: 35,
  HORNER_PK: 36,
  M4_PK: 37,
  ME_PK: 38,
  EQ_STEP: 39,
  COLW_STEP: 40,
  HORNER_ME: 53,
  UNP_FWD_PK: 55,
  SBOX7_PK: 56,
  MI_PK_FAST: 48,
  MI_PK_CANON: 49,
  M4_INV35_P: 51,
  ME_INV_SPLIT: 58,
  M4_INV35_ROW: 59,
};

export function buildHeadDefs(rootLanes) {
  const defs = [];
  const def = (id, ...body) => {
    defs.push(asm(asm(...body), id, 'DEFINE'));
  };
  const irFnIdMap = new Map([
    ['MULE_PK', FN.MULE_PK],
    ['M4_PK', HFN.M4_PK],
    ['M4_INV35_ROW', HFN.M4_INV35_ROW],
  ]);
  const defIR = (id, irFn) => {
    const c = compileFn(irFn, {fnIdMap: irFnIdMap});
    defs.push(asm(c.bytecode, id, 'DEFINE'));
  };

  const pk24To17 = [
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
    'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
  ];
  const pk17To24 = [
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  ];

  // 32. UNPF_FAST: [24B] -> [a0, a1, a2]
  def(HFN.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
  );

  // 33. GET_EF: [blob, byte_off] -> [a0, a1, a2]
  def(HFN.GET_EF, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');

  // 34. ONE_M: [a0, a1, a2] -> [(1-a0)%P, (-a1)%P, (-a2)%P]
  def(HFN.ONE_M,
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P + 1n, 'SWAP', 'SUB', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 35. UNP_REV_PK: [blob_24nB] -> [v_{n-1}_pk, ..., v_0_pk] (v_0 on top!)
  def(HFN.UNP_REV_PK,
    'BEGIN',
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
      ...pk24To17,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 55. UNP_FWD_PK: [blob_24nB] -> [v_0_pk, ..., v_{n-1}_pk] (v_{n-1} on top!)
  def(HFN.UNP_FWD_PK,
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 36. HORNER_PK: [v_{n-1}, ..., v_0, n, A0, A1, A2] -> [h0, h1, h2] (n >= 2)
  def(HFN.HORNER_PK,
    3, 'ROLL', '1SUB',
    4, 'ROLL',
    'BEGIN',
      4, 'PICK', 4, 'PICK', 4, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE',
      5, 'ROLL', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT', 'ROT', 'SWAP',
    'UNTIL',
    'NIP', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.UNPK_SK, 'INVOKE',
  );

  // 37, 38, 51, 58, 59: M4_PK, ME_PK, M4_INV35_ROW, M4_INV35_P, ME_INV_SPLIT — ALL CashIR-compiled!
  defIR(HFN.M4_PK, IR_M4_PK);
  defIR(HFN.ME_PK, IR_ME_PK);
  defIR(HFN.M4_INV35_ROW, IR_M4_INV35_ROW);
  defIR(HFN.M4_INV35_P, IR_M4_INV35_P);
  defIR(HFN.ME_INV_SPLIT, IR_ME_INV_SPLIT);

  // 53. HORNER_ME: [blob_192B, A0, A1, A2] -> [h0, h1, h2]
  def(HFN.HORNER_ME,
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    HFN.UNP_FWD_PK, 'INVOKE',
    HFN.ME_PK, 'INVOKE',
    8, 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    HFN.HORNER_PK, 'INVOKE',
  );

  // 39. EQ_STEP: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(HFN.EQ_STEP,
    5, 'PICK', 5, 'PICK', 5, 'PICK',
    5, 'PICK', 5, 'PICK', 5, 'PICK',
    FN.MULE, 'INVOKE',
    'DUP', 'ADD', 3, 'ROLL', 'SUB', 5, 'ROLL', 'SUB', 2n * P, 'ADD', P, 'MOD', 'TOALTSTACK',
    'DUP', 'ADD', 2, 'ROLL', 'SUB', 3, 'ROLL', 'SUB', 2n * P, 'ADD', P, 'MOD', 'TOALTSTACK',
    'DUP', 'ADD', 'SWAP', 'SUB', 'SWAP', 'SUB', 2n * P + 1n, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 40. COLW_STEP: [acc(3), p(3), z_b(3)] -> [acc' = acc*(1 + (p-1)*z_b), p(3)]
  def(HFN.COLW_STEP,
    5, 'PICK', 5, 'PICK', 5, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
    FN.MULE, 'INVOKE',
    'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
    8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.MULE, 'INVOKE',
    5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
  );

  // 56. SBOX7_PK (CashIR-compiled!): [x_pk(42B)] -> [x^7_pk(42B)]
  defIR(HFN.SBOX7_PK, IR_SBOX7_PK);

  // 48. MI_PK_FAST (unrolled M_I on canonical st7..st0, ZERO DIAG_BLOB loop, ONLY 2 CANON17s on lanes 3 & 5!):
  //     DIAG = [-2, 1, 2, INV_2, 3, -INV_2, -3, -4].
  //     Input: [st7(7)..st0(0)] (all canonical < P) -> Output: [o7..o0] (o3, o5 canonical < P; others in [0, 12*P)!)
  //     (Note: o0 is biased by +2*P_PK so S - 2*st0 >= 0; o6 by +3*P_PK; o7 by +4*P_PK!)
  def(HFN.MI_PK_FAST,
    'DUP', 2, 'PICK', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD',
    5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD', // [st7(8)..st0(1), S(0)]
    // o0 = S - 2*st0 + 2*P_PK
    'DUP', 2, 'PICK', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    // o1 = S + st1
    'DUP', 3, 'PICK', 'ADD', 'TOALTSTACK',
    // o2 = S + 2*st2
    'DUP', 4, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK',
    // o3 = CANON17(S + INV_2 * st3)
    'DUP', 5, 'PICK', INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    // o4 = S + 3*st4
    'DUP', 6, 'PICK', 3, 'MUL', 'ADD', 'TOALTSTACK',
    // o5 = CANON17(S + (-INV_2) * st5)
    'DUP', 7, 'PICK', NEG_INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    // o6 = S - 3*st6 + 3*P_PK
    'DUP', 8, 'PICK', 3, 'MUL', 'SUB', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD', 'TOALTSTACK',
    // o7 = S - 4*st7 + 4*P_PK
    8, 'PICK', 4, 'MUL', 'SUB', FN.P_PK, 'INVOKE', 4, 'MUL', 'ADD', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 49. MI_PK_CANON (unrolled M_I on [0, 12*P) st7..st0 -> ALL 8 outputs canonical < P!):
  //     Uses bias 24*P_PK / 36*P_PK / 48*P_PK so negative coeffs stay positive before CANON17!
  //     Note: st3, st5 are ALREADY canonical < P from MI_PK_FAST, so INV_2 * st3 < P^2!
  def(HFN.MI_PK_CANON,
    'DUP', 2, 'PICK', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD',
    5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD', // [st7(8)..st0(1), S(0)]
    'DUP', 2, 'PICK', 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 24, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 3, 'PICK', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 4, 'PICK', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 5, 'PICK', INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 6, 'PICK', 3, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 7, 'PICK', NEG_INV_2, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    'DUP', 8, 'PICK', 3, 'MUL', 'SUB', FN.P_PK, 'INVOKE', 36, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    8, 'PICK', 4, 'MUL', 'SUB', FN.P_PK, 'INVOKE', 48, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  const getEF = (d, i) => [d, 'PICK', 24 * i, HFN.GET_EF, 'INVOKE'];
  const oneM = [HFN.ONE_M, 'INVOKE'];
  const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

  // 23. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(FN.SC_DEG2,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      4, 'ROLL', 48, 'SPLIT',
      5, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      7, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        8, 'PICK', FN.CHK_POW, 'INVOKE',
      'ENDIF',
      FN.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'ROT', 24, 'SPLIT',
      FN.UNP_EF, 'INVOKE',
      3, 'ROLL', FN.UNP_EF, 'INVOKE',
      10, 'ROLL', 10, 'ROLL', 10, 'ROLL',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      FN.SUBE, 'INVOKE',
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.SUBE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      5, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    6, 'ROLL', 'DROP', 5, 'ROLL', 'DROP', 'FROMALTSTACK',
  );

  // 24. SC_DEG8 (fast 17B-slot COLSK + MUL_COL17_PK Horner, canonical < P checked on all 8 EFs/round!):
  //     [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(FN.SC_DEG8,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      4, 'ROLL', 192, 'SPLIT',
      5, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      FN.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      FN.COLSK, 'INVOKE',
      5, 'ROLL', 24, 'SPLIT', 'SWAP',
      FN.UNP_EF, 'INVOKE', ...pk17, 'TOALTSTACK',
      0, 0, 'ROT',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        FN.UNP_EF, 'INVOKE', ...pk17,
        'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
        5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD',
      FN.UNPK_SK, 'INVOKE',
      11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      ...pk17,
      4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      FN.UNPK_SK, 'INVOKE',
      5, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    5, 'ROLL', 'DROP', 'FROMALTSTACK',
  );

  // 25. EVAL_EQ (any var count k >= 2, 24*k bytes): [a_24kB, b_24kB] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ,
    24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
    HFN.EQ_STEP, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      HFN.EQ_STEP, 'INVOKE',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 28. EVAL_SHIFT_T (128-row 3+1-phase cyclic shift bijection T): [x_168B, y_168B] -> [t0, t1, t2]
  def(FN.EVAL_SHIFT_T,
    120, 'SPLIT', 'TOALTSTACK',
    'SWAP', 120, 'SPLIT', 'TOALTSTACK', 'SWAP',
    '2DUP', FN.EVAL_EQ, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    1, 0, 0, 0, 0, 0, 7, 'ROLL', 7, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE',
      3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      FN.MULE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      8, 'PICK', 8, 'PICK', 8, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    'FROMALTSTACK',
    'FROMALTSTACK', FN.EXPAND_EQ, 'INVOKE',
    'FROMALTSTACK', FN.EXPAND_EQ, 'INVOKE',
    7, 'PICK', FN.UNPK_SK, 'INVOKE', 5, 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
    9, 'PICK', FN.UNPK_SK, 'INVOKE', 7, 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
    FN.ADDE, 'INVOKE',
    11, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
    8, 'PICK', FN.UNPK_SK, 'INVOKE', 9, 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
    10, 'PICK', FN.UNPK_SK, 'INVOKE', 9, 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
    FN.ADDE, 'INVOKE',
    15, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
    FN.ADDE, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 27. EVAL_AIR (D13-d7-3ph: 109 degree-7 constraints, 40 SBOX7_PK, unrolled MI_PK_FAST/CANON, 4 cached H8/HME!):
  //     [r_168B, col_768B, next_288B, nf_32B, alpha0, alpha1, alpha2] -> [acc0, acc1, acc2]
  {
    const frame = ['r', 'col', 'nxt', 'nf', 'al', 'A0', 'A1', 'A2'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const pushA = (extra = 0) => {
      const d = dep('A0', extra);
      return [d, 'PICK', d, 'PICK', d, 'PICK'];
    };
    const hornerSlice = (name, start, len, extra = 0) => [
      dep(name, extra), 'PICK',
      ...(start > 0 ? [start, 'SPLIT', 'NIP'] : []),
      ...(len !== null ? [len, 'SPLIT', 'DROP'] : []),
      HFN.UNP_REV_PK, 'INVOKE',
      len / 24, ...pushA(extra + len / 24 + 1),
      HFN.HORNER_PK, 'INVOKE',
    ];
    const hornerME = (name, start, extra = 0) => [
      dep(name, extra), 'PICK',
      ...(start > 0 ? [start, 'SPLIT', 'NIP'] : []),
      192, 'SPLIT', 'DROP',
      ...pushA(extra + 1), HFN.HORNER_ME, 'INVOKE',
    ];
    const body = [];

    // 0. Save al (24B) + COLSK(alpha) -> [A0, A1, A2]
    body.push(
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.COLSK, 'INVOKE',
    );

    // 1. Phase selectors [sel0_pk, sel1_pk, sel2_pk] via EXPAND_EQ(r[5..7])
    body.push(
      dep('r', 0), 'PICK', 120, 'SPLIT', 'NIP', FN.EXPAND_EQ, 'INVOKE',
      'DROP',
    );
    frame.push('s0', 's1', 's2');

    // 2. Slot selectors `ssl` (72B = is_slot0 || is_slot1 || not_slot0)
    body.push(
      1, 0, 0,
      dep('r', 3), 'PICK', 24, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', ...oneM,
        FN.MULE, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      ...getEF(dep('r', 3), 0),
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...oneM, FN.MULE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'CAT', 'CAT',
    );
    frame.push('ssl');

    // 3. Compute 32 shared S-boxes y[0..32] using packed SBOX7_PK -> 768B blob `yb`!
    //    (Zero UNPK_SK, zero UNPF_FAST, zero ADDE, zero PK_EF!)
    body.push(
      new Uint8Array(0), dep('col', 1), 'PICK', RC_PHASE_BLOB, // [yb(2), col_rem(1), rc_rem(0)]
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK',                         // [yb(2), col_rem(1), rc24(0)] | alt: [rc_rem']
        8, 'SPLIT', 8, 'SPLIT',
        B0, 'CAT', 'BIN2NUM', dep('s2', 5), 'PICK', 'MUL',
        'SWAP', B0, 'CAT', 'BIN2NUM', dep('s1', 5), 'PICK', 'MUL', 'ADD',
        'SWAP', B0, 'CAT', 'BIN2NUM', dep('s0', 4), 'PICK', 'MUL', 'ADD', // [yb(2), col_rem(1), rc_pk(0)]
        'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,    // [yb(2), rc_pk(1), col_pk(0)] | alt: [rc_rem', col_rem']
        'ADD', FN.CANON17, 'INVOKE',                       // x_pk canonical
        HFN.SBOX7_PK, 'INVOKE',                            // y_pk canonical!
        ...pk17To24, 'CAT',                                // yb'
        'FROMALTSTACK', 'FROMALTSTACK',                    // [yb', col_rem', rc_rem']
        'SIZE', 'NOT',
      'UNTIL',
      '2DROP',
    );
    frame.push('yb');

    // 4. Compute Phase-0 s_in = M_E^{-1} · col[0..8] Horner blocks ONCE (ZERO extra S-boxes! 40 -> 32 S-boxes!)
    //    h4s0 = H4(s_in[0..4]), h4s4 = H4(s_in[4..8]) via CashIR ME_INV_SPLIT + M4_INV35_P + INV_105!
    body.push(
      dep('col', 0), 'PICK', 192, 'SPLIT', 'DROP',
      HFN.UNP_FWD_PK, 'INVOKE', FN.P_PK, 'INVOKE', HFN.ME_INV_SPLIT, 'INVOKE', // [v0..v3, u0..u3] (8 items!)
      FN.P_PK, 'INVOKE', HFN.M4_INV35_P, 'INVOKE',                             // [v0..v3, ru3..ru0]
      4, ...pushA(9), HFN.HORNER_PK, 'INVOKE',                                 // [v0..v3, h4_u(3)]
      INV_105, FN.MULF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',            // alt: [h4s0_24B] | stack: [v0..v3]
      FN.P_PK, 'INVOKE', HFN.M4_INV35_P, 'INVOKE',                             // [rv3..rv0]
      4, ...pushA(5), HFN.HORNER_PK, 'INVOKE',                                 // [h4_v(3)]
      INV_105, FN.MULF, 'INVOKE', FN.PK_EF, 'INVOKE',                          // [h4s4_24B]
      'FROMALTSTACK',                                                          // [h4s4_24B, h4s0_24B]
    );
    frame.push('h4s4', 'h4s0');

    // 5. Precompute alpha powers: ap = [a2, a3, a4, a8, a28, a32] (144B)
    body.push(
      ...getEF(dep('al', 0), 0), FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...getEF(dep('al', 6), 0), FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT',
    );
    frame.push('ap');

    // Reusable cached Horner blocks (eliminates 5 duplicate H8/HORNER_ME evaluations between Phase 0 & Phase 2!):
    //   h4po = H4(col[24..28]), h8nx = H8(next[0..8])
    //   hc8  = H8(col[8..16]),  hc16 = H8(col[16..24])
    //   hmy0 = HORNER_ME(y[0..8]) (NOW SHARED between Phase 0 AND Phase 2!),
    //   hmy1 = HORNER_ME(y[8..16]), hmy2 = HORNER_ME(y[16..24])
    body.push(
      ...hornerSlice('col', 576, 96, 0), FN.PK_EF, 'INVOKE', // h4po
      ...hornerSlice('nxt', 0, 192, 1), FN.PK_EF, 'INVOKE',  // h8nx
      ...hornerSlice('col', 192, 192, 2), FN.PK_EF, 'INVOKE',// hc8
      ...hornerSlice('col', 384, 192, 3), FN.PK_EF, 'INVOKE',// hc16
      ...hornerME('yb', 0, 4), FN.PK_EF, 'INVOKE',           // hmy0 (SHARED!)
      ...hornerME('yb', 192, 5), FN.PK_EF, 'INVOKE',         // hmy1
      ...hornerME('yb', 384, 6), FN.PK_EF, 'INVOKE',         // hmy2
    );
    frame.push('h4po', 'h8nx', 'hc8', 'hc16', 'hmy0', 'hmy1', 'hmy2');

    // === 6. Phase 0 (49 constraints, 32-S-box AIR!) ===
    body.push(
      ...getEF(dep('hc8', 0), 0), ...getEF(dep('hmy0', 3), 0), FN.SUBE, 'INVOKE',
      ...getEF(dep('ap', 3), 3), FN.MULE, 'INVOKE',
      ...getEF(dep('hc16', 3), 0), ...getEF(dep('hmy1', 6), 0), FN.SUBE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 3), FN.MULE, 'INVOKE',
      ...getEF(dep('h8nx', 3), 0), ...getEF(dep('hmy2', 6), 0), FN.SUBE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('ssl', 3), 2), ...getEF(dep('col', 6), 28), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('h4s0', 6), 0), ...getEF(dep('h4po', 9), 0), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('ssl', 3), 2), ...getEF(dep('col', 6), 28), FN.MULE, 'INVOKE',
      ...getEF(dep('h4s4', 6), 0), ...getEF(dep('h4po', 9), 0), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('col', 3), 28), 2, 'PICK', 2, 'PICK', 2, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('ssl', 3), 0), ...getEF(dep('ssl', 6), 1), FN.ADDE, 'INVOKE',
      ...getEF(dep('col', 6), 28), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('h4s4', 3), 0), IV_NF[3], 0, 0, FN.SUBE, 'INVOKE',
      ...getEF(dep('ssl', 6), 0), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('h4po', 3), 0),
      rootLanes[3], rootLanes[2], rootLanes[1], rootLanes[0],
      4, ...pushA(11), HFN.HORNER_PK, 'INVOKE', FN.SUBE, 'INVOKE',
      ...getEF(dep('ssl', 6), 0), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('h4po', 3), 0),
      dep('nf', 6), 'PICK', 24, 'SPLIT', 'SWAP', 16, 'SPLIT', 'SWAP', 8, 'SPLIT', 'SWAP',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      4, ...pushA(11), HFN.HORNER_PK, 'INVOKE', FN.SUBE, 'INVOKE',
      ...getEF(dep('ssl', 6), 1), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 3), 1), FN.MULE, 'INVOKE',
      ...hornerSlice('col', 696, 72, 3), FN.ADDE, 'INVOKE',
      dep('s0', 3), 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
    );

    // === 7. Phase 1 (32 constraints): 11 pairs of (MI_PK_FAST + MI_PK_CANON) = ZERO DIAG_BLOB loop & 110 CANON17s! ===
    const miStep = (miFn, diffBiasMul) => [
      // Stack above frame: [acc(3), st7..st0(8), p1_acc(2), c_rem(1), y_rem(0)]  (extra = 14)
      24, 'SPLIT', 'TOALTSTACK',                           // alt: [y_rem']
      ...pk24To17, 'TOALTSTACK',                           // alt: [y_rem', y_r_pk]
      24, 'SPLIT', 'TOALTSTACK',                           // alt: [y_rem', y_r_pk, c_rem']
      ...pk24To17,                                         // [..., st7..st0(8), p1_acc(1), c_r_pk(0)]
      2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', ...(diffBiasMul > 1 ? [diffBiasMul, 'MUL'] : []), 'ADD',
      ...pushA(13), 4, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 'ADD',
      'TOALTSTACK',                                        // alt: [y_rem', y_r_pk, c_rem', p1_acc']
      'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',           // alt: [y_rem', p1_acc', c_rem'] | stack: [acc(3), st7..st1, y_r_pk]
      miFn, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'FROMALTSTACK', // [acc(3), st7..st0, p1_acc', c_rem', y_rem']
    ];
    body.push(
      dep('yb', 3), 'PICK', 192, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE', HFN.ME_PK, 'INVOKE',
      8, 'TOALTSTACK',
      'BEGIN', FN.CANON17, 'INVOKE', 7, 'ROLL', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL',
      'FROMALTSTACK', 'DROP',
      0,
      dep('col', 12), 'PICK', 192, 'SPLIT', 'NIP', 528, 'SPLIT', 'DROP',
      dep('yb', 13), 'PICK', 192, 'SPLIT', 'NIP', 528, 'SPLIT', 'DROP',
      'BEGIN',
        ...miStep(HFN.MI_PK_FAST, 1),                      // even round: st0 canonical < P -> bias 1*P_PK; outputs [0, 12*P)
        ...miStep(HFN.MI_PK_CANON, 12),                    // odd  round: st0 in [0, 12*P) -> bias 12*P_PK; outputs canonical < P!
        'SIZE', 'NOT',
      'UNTIL',
      '2DROP',
      FN.UNPK_SK, 'INVOKE',
      ...getEF(dep('ap', 14), 3), FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      8, ...pushA(12), HFN.HORNER_PK, 'INVOKE',
      ...getEF(dep('h8nx', 6), 0), 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 6), 0), FN.MULE, 'INVOKE',
      ...hornerSlice('col', 720, 48, 6), FN.ADDE, 'INVOKE',
      dep('s1', 6), 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...getEF(dep('ap', 3), 5), FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
    );

    // === 8. Phase 2 (28 constraints, reuses hc8, hc16, hmy0, hmy1, hmy2!) ===
    body.push(
      ...getEF(dep('hc8', 3), 0), ...getEF(dep('hmy0', 6), 0), FN.SUBE, 'INVOKE',
      ...getEF(dep('ap', 6), 3), FN.MULE, 'INVOKE',
      ...getEF(dep('hc16', 6), 0), ...getEF(dep('hmy1', 9), 0), FN.SUBE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 6), 3), FN.MULE, 'INVOKE',
      ...hornerSlice('col', 576, 192, 6), ...getEF(dep('hmy2', 9), 0), FN.SUBE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('ap', 6), 2), FN.MULE, 'INVOKE',
      ...hornerSlice('nxt', 192, 96, 6),
      dep('yb', 9), 'PICK', 576, 'SPLIT', 'NIP', HFN.UNP_FWD_PK, 'INVOKE', HFN.ME_PK, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', '2DROP', '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      4, ...pushA(14), HFN.HORNER_PK, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.ADDE, 'INVOKE',
      dep('s2', 6), 'PICK', FN.UNPK_SK, 'INVOKE', FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...getEF(dep('ap', 3), 4), FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
    );

    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_AIR, ...body);
  }

  // 29. EVAL_W0 (M0=13): [z_312B, r_168B, rp_168B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
  {
    const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    body.push(1, 0, 0, ...getEF(dep('gm', 3), 0));
    for (let b = 0; b < 5; b++) {
      body.push(
        ...getEF(dep('z', 6), 8 + b), HFN.COLW_STEP, 'INVOKE',
        ...(b < 4 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']),
      );
    }
    body.push(
      dep('r', 3), 'PICK', dep('z', 4), 'PICK', 24, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
    );

    body.push(
      1, 0, 0, ...getEF(dep('bt', 6), 0),
      ...getEF(dep('z', 9), 8), HFN.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
      ...getEF(dep('z', 9), 9), HFN.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      ...getEF(dep('z', 12), 10), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 11), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 12), FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      1, 0, 0, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      ...getEF(dep('z', 12), 10), HFN.COLW_STEP, 'INVOKE', '2DROP', 'DROP',
      ...getEF(dep('z', 9), 11), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 12), ...oneM, FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE',
      dep('rp', 6), 'PICK', dep('z', 7), 'PICK', 24, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
      ...getEF(dep('et', 6), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 0), ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
    );
    frame.push('wit');

    body.push(dep('z', 0), 'PICK', 144, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE');
    for (let k = 0; k < 6; k++) body.push('ADD');
    body.push(
      57, 'PICK', 'ADD', FN.UNPK_SK, 'INVOKE', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      56, 'PICK', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    );
    body.push(
      55, 'PICK', 55,
      'BEGIN', 'DUP', '1ADD', 'PICK', 'ROT', 'ADD', 'SWAP', '1SUB', 'DUP', 42, 'NUMEQUAL', 'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    );
    body.push(14, 'BEGIN', 56, 'PICK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP');
    body.push(
      0, dep('rp', 72), 'PICK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        'SWAP', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
        4, 'ROLL', 'ADD',
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    );
    body.push(
      0, dep('r', 58), 'PICK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        'SWAP', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ...[0, 1, 2, 3, 4, 5].flatMap(() => [
          3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ]),
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE',
      3, 'ROLL', 'DROP',
    );

    body.push(
      FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    frame.push('dot_zc', 'dot_sh', 'sum_sh', 'eq0', 'sum_zc');

    body.push(
      ...getEF(dep('et', 0), 0), FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT',
    );
    frame.push('etas');

    body.push(
      ...getEF(dep('eq0', 0), 0), 128, FN.MULF, 'INVOKE',
      ...getEF(dep('sum_zc', 3), 0), 64, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('eq0', 3), 0),
      ...getEF(dep('dot_zc', 6), 0), FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 6), 1), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 12), ...oneM, FN.MULE, 'INVOKE',
    );
    body.push(
      ...getEF(dep('eq0', 3), 0), 128, FN.MULF, 'INVOKE',
      ...getEF(dep('sum_sh', 6), 0), 64, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 6), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('eq0', 6), 0),
      ...getEF(dep('dot_sh', 9), 0), FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 9), 3), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 6), 12), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
    );

    for (const zi of [3, 4, 5]) {
      body.push(...getEF(dep('z', 3), zi), ...oneM, FN.MULE, 'INVOKE');
    }
    body.push(...getEF(dep('z', 3), 0), FN.MULE, 'INVOKE');
    body.push(
      ...getEF(dep('z', 3), 1), ...oneM,
      ...getEF(dep('z', 6), 2), ...oneM,
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      7, 'MUL', P, 'MOD', 'ROT', 'ROT',
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.SUBE, 'INVOKE',
      7, 'MUL', P, 'MOD', 'SWAP', 7, 'MUL', P, 'MOD', 'SWAP', 'ROT',
      FN.ADDE, 'INVOKE', FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE',
      ...getEF(dep('wit', 3), 0), FN.ADDE, 'INVOKE',
    );

    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0, ...body);
  }

  // 31. EVAL_FINAL_MLE (17B-slot COLSK fold, checks canonical < P on all 384 lanes!):
  //     [a_final_3072B, alpha_fin_168B] -> [v0, v1, v2]
  def(FN.EVAL_FINAL_MLE,
    24, 'SPLIT', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    3, 'ROLL', -1, 'TOALTSTACK',
    'BEGIN',
      'SIZE', 192, 'SUB', 'SPLIT',
      'BEGIN',
        'SIZE', 48, 'SUB', 'SPLIT',
        24, 'SPLIT',
        FN.UNP_EF, 'INVOKE',
        6, 'PICK', 'MUL', 'SWAP', 7, 'PICK', 'MUL', 'ADD', 'SWAP', 7, 'PICK', 'MUL', 'ADD',
        'SWAP', FN.UNP_EF, 'INVOKE',
        136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD',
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
      HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
      'BEGIN',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE',
        4, 'ROLL', 'ADD', 'TOALTSTACK',
        3, 'PICK', 0, 'LESSTHAN',
      'UNTIL',
      '2DROP', 'DROP',
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'NIP',
    FN.UNPK_SK, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
