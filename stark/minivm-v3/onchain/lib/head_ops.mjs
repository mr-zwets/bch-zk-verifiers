// CashVM (BCH 2026) OP_DEFINE library for MiniVM-v3 (4 inputs, 1-round WHIR, M0=13, Q0=17, DEG_ZC=8):
//   - SC_DEG2 (7-rd shift SC + 6-rd R0 SC + 7-rd final SC), SC_DEG8 (7-rd zerocheck)
//   - EVAL_EQ, EVAL_SHIFT_T (128-row 64+64 cyclic shift bijection T)
//   - EVAL_AIR (constraints 0..61, without the row selector 1 - r6; tx.mjs HEAD adds the 22 digit checks)
//   - N11 and EVAL_W0 (weight of the 54 opened columns, 11 shifted columns and Libra masks)
//   - EVAL_FINAL_MLE (128-coeff monomial MLE with a canonical < P check on all 384 lanes)
import {asm} from './asm.mjs';
import {P, N_DIG, POW7_22, SHR_WB} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const HFN = {
  UNPF_FAST: 32,
  GET_EF: 33,
  ONE_M: 34,
  UNP_FWD_PK: 55,
  HORNER_PK: 36,
  UPK: 35,
  CUPK: 37,
  GET_PK: 38,
  EQ_PK: 39,
  COLW_PK: 40,
  FOLD17: 51,
  BOOL_CHK: 44,
  EXP_TO_BLOB: 45,
  ACC_STEP: 46,
  DOT_EF_8: 48,
  N11: 49,
};

export function buildHeadDefs() {
  const defs = [];
  const def = (id, ...body) => {
    defs.push(asm(asm(...body), id, 'DEFINE'));
  };

  const pk24To17 = [
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
    'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
  ];
  const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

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

  // Packed F_{p^3} arithmetic: one number with lanes in 17-byte slots (a0 + a1*2^136 + a2*2^272).
  // PP = P in every lane. A product of packed values with lane bounds a*P and b*P folds to lanes
  // <= 15ab*P^2, and a slot holds < 128*P^2. The bound of every unreduced sum is noted where it is used.

  // 35. UPK: [24B] -> [pk] (no range check)
  def(HFN.UPK, ...pk24To17);

  // 37. CUPK: [24B] -> [pk], every lane checked < P
  def(HFN.CUPK, FN.UNP_EF, 'INVOKE', ...pk17);

  // 38. GET_PK: [blob, byte_off] -> [pk]
  def(HFN.GET_PK, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UPK, 'INVOKE');

  // 51. FOLD17: [raw product] -> [pk, lanes unreduced] (X^3 = 7)
  def(HFN.FOLD17, 85, 'NUM2BIN', 51, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');

  // 39. EQ_PK: [x, y] -> [1 - x - y + 2xy + 2PP] (canonical inputs; lanes <= 4P + 1)
  def(HFN.EQ_PK,
    '2DUP', FN.MULE_PK, 'INVOKE', FN.P_PK, 'INVOKE', 'ADD', 'DUP', 'ADD', '1ADD',
    'SWAP', 'SUB', 'SWAP', 'SUB',
  );

  // 40. COLW_PK: [acc, p, z] -> [acc * (1 + (p-1)*z), p] (canonical inputs and outputs)
  def(HFN.COLW_PK,
    '2DUP', FN.MULE_PK, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', '1ADD',
    'ROT', FN.MULE_PK, 'INVOKE', 'SWAP',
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

  // 44. BOOL_CHK: [x0, x1, x2] -> [x*(x-1)]
  def(HFN.BOOL_CHK,
    2, 'PICK', 2, 'PICK', 2, 'PICK',
    'ROT', P - 1n, 'ADD', P, 'MOD', 'ROT', 'ROT',
    FN.MULE, 'INVOKE',
  );

  // 45. EXP_TO_BLOB: [bits_24kB] -> [blob_(2^k * 24)B] where entry i is at byte offset 24*i
  def(HFN.EXP_TO_BLOB,
    1, 'OVER', 'SIZE', 'NIP', 24, 'DIV', 'LSHIFTNUM', 'TOALTSTACK',
    FN.EXPAND_EQ, 'INVOKE',
    new Uint8Array(0), 'FROMALTSTACK',
    'BEGIN',
      'TOALTSTACK', 'TOALTSTACK',
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'CAT',
      'FROMALTSTACK', '1SUB', 'DUP', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 46. ACC_STEP: [A0(6), A1(5), A2(4), acc_pk(3), e0(2), e1(1), e2(0)] -> [A0(3), A1(2), A2(1), acc'_pk(0)]
  //     Computes acc' = acc * alpha + e in 17B-slot packed Kronecker representation (1 MUL_COL17_PK, 0 ADDE!)
  def(HFN.ACC_STEP,
    ...pk17, 'TOALTSTACK',
    3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
    FN.MUL_COL17_PK, 'INVOKE',
    'FROMALTSTACK', 'ADD',
  );

  // 48. DOT_EF_8: [blobA_192B, blobB_192B] -> [dot0, dot1, dot2]
  def(HFN.DOT_EF_8,
    0, 0, 0,
    'BEGIN',
      4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
      6, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
      'SIZE', 'NOT', 'TOALTSTACK',
      4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
  );

  const getEF = (d, i) => [d, 'PICK', 24 * i, HFN.GET_EF, 'INVOKE'];
  const oneM = [HFN.ONE_M, 'INVOKE'];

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

  // 24. SC_DEG8: [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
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

  // 25. EVAL_EQ (k >= 1 variables): [a_24kB, b_24kB] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ,
    1,
    'BEGIN',
      'ROT', 24, 'SPLIT', 'TOALTSTACK', HFN.UPK, 'INVOKE',
      'ROT', 24, 'SPLIT', 'TOALTSTACK', HFN.UPK, 'INVOKE',
      HFN.EQ_PK, 'INVOKE', 'MUL', HFN.FOLD17, 'INVOKE', FN.CANON17, 'INVOKE', // 4 * 15 P^2
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'NIP', 'NIP', FN.UNPK_SK, 'INVOKE',
  );

  // 28. EVAL_SHIFT_T (128-row 64+64 cyclic shift): [x_168B, y_168B] -> [t0, t1, t2]
  //     per variable, m = xy: acc' = acc*(1-x-y+2m) + carry*(y-m), carry' = carry*(x-m)
  def(FN.EVAL_SHIFT_T,
    0, 1,
    'BEGIN',
      2, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UPK, 'INVOKE',
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UPK, 'INVOKE',   // [acc, carry, Y, X]
      '2DUP', FN.MULE_PK, 'INVOKE',
      'TUCK', 'SUB', FN.P_PK, 'INVOKE', 'ADD',                   // [acc, carry, Y, M, U = X-M+PP]
      'ROT', 'ROT', 'SUB', FN.P_PK, 'INVOKE', 'ADD',             // [acc, carry, U, V = Y-M+PP]
      '2DUP', 'ADD', FN.P_PK, 'INVOKE', 2, 'LSHIFTNUM', '1ADD', 'SWAP', 'SUB', // eq + 4PP-ish, lanes < 5P
      4, 'ROLL', 'MUL', 'SWAP', 3, 'PICK', 'MUL', 'ADD',         // (5 + 2) * 15 P^2 = 105 P^2
      HFN.FOLD17, 'INVOKE', FN.CANON17, 'INVOKE',
      'ROT', 'ROT', FN.MULE_PK, 'INVOKE',                        // 2 * 15 P^2
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 24, 'NUMEQUAL', 'TOALTSTACK', '2SWAP', 'FROMALTSTACK',
    'UNTIL',
    'ADD', 'TOALTSTACK',
    HFN.UPK, 'INVOKE', 'SWAP', HFN.UPK, 'INVOKE', HFN.EQ_PK, 'INVOKE',
    'FROMALTSTACK', 'MUL', HFN.FOLD17, 'INVOKE', FN.UNPK_SK, 'INVOKE', // 4 * 2 * 15 P^2 = 120 P^2
  );

  // 27. EVAL_AIR (constraints 0..61 of the 84, batched by alpha; no factor 1 - r6):
  //     [r_168B, nxt_264B, col_768B, dig_528B, prog_320B, stIn_32B, stOut_32B, a0, a1, a2] -> [air0, air1, air2]
  {
    const frame = ['r', 'nxt', 'col', 'dig', 'prog', 'stin', 'stout', 'al'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    // Pack alpha into 24B blob so frame has uniform 1-item slots
    body.push(FN.PK_EF, 'INVOKE');

    // 1. Compute isFirstB = prod_{i=0..5}(1 - r[i]) and isLastB = prod_{i=0..5} r[i], notLastB = 1 - isLast
    body.push(
      dep('r', 0), 'PICK', 144, 'SPLIT', 'DROP', 'TOALTSTACK',
      1, 0, 0,
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP', FN.PK_EF, 'INVOKE',
    );
    frame.push('isF');

    body.push(
      dep('r', 0), 'PICK', 144, 'SPLIT', 'DROP', 'TOALTSTACK',
      1, 0, 0,
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...oneM, FN.PK_EF, 'INVOKE', 'FROMALTSTACK', 'SWAP',
    );
    frame.push('isL', 'notL');

    // 2. 32-instruction ROM lookup via EXPAND_EQ on col[11..16] (120B):
    body.push(
      dep('col', 0), 'PICK', 264, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
      FN.EXPAND_EQ, 'INVOKE',
      dep('prog', 32), 'PICK', 64, 'SPLIT',
      0, 0,
      'BEGIN',
        3, 'ROLL', 'SIZE', 2, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
        3, 'ROLL', 'SIZE', 8, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
        4, 'ROLL',
        'DUP', 'FROMALTSTACK', 'MUL', 4, 'ROLL', 'ADD',
        'SWAP', 'FROMALTSTACK', 'MUL', 4, 'ROLL', 'ADD',
        'SWAP',
        2, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE',
      'NIP', 'NIP',
      'FROMALTSTACK',
    );
    frame.push('ctlV', 'immV');

    // 2b. s7 = sum 7^i * (x_i + 3) + is_zero * (SHR_WB + aux) mod p, the SHR2 quotient.
    //     Unreduced packed Horner: lanes stay below 7^22 * 2^64 < 2^126 in 135-bit slots.
    body.push(
      dep('dig', 0), 'PICK', HFN.UNP_FWD_PK, 'INVOKE',
      0, N_DIG,
      'BEGIN',
        'SWAP', 7, 'MUL', 'ROT', 'ADD',
        'SWAP', '1SUB', 'DUP', 'NOT',
      'UNTIL', 'DROP',
      (POW7_22 - 1n) / 2n, 'ADD',
      FN.UNPK_SK, 'INVOKE',
      ...getEF(dep('col', 3), 31), ...getEF(dep('col', 6), 30), 'ROT', SHR_WB, 'ADD', 'ROT', 'ROT', FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    );
    frame.push('s7');

    // 3. Expand isOp (col[16..20], 96B -> 384B) & isDst (col[20..23], 72B -> 192B)
    body.push(
      dep('col', 0), 'PICK', 384, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
      HFN.EXP_TO_BLOB, 'INVOKE',
    );
    frame.push('isOp');

    body.push(
      dep('col', 0), 'PICK', 480, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP',
      HFN.EXP_TO_BLOB, 'INVOKE',
    );
    frame.push('isDst');

    // 4. muxDst = DOT_EF_8(isDst, col[0..8]) & muxSrc = DOT_EF_8(EXP_TO_BLOB(col[23..26]), col[0..8])
    body.push(
      dep('isDst', 0), 'PICK',
      dep('col', 1), 'PICK', 192, 'SPLIT', 'DROP',
      HFN.DOT_EF_8, 'INVOKE', FN.PK_EF, 'INVOKE',
    );
    frame.push('muxDst');

    body.push(
      dep('col', 0), 'PICK', 552, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP',
      HFN.EXP_TO_BLOB, 'INVOKE',
      dep('col', 1), 'PICK', 192, 'SPLIT', 'DROP',
      HFN.DOT_EF_8, 'INVOKE', FN.PK_EF, 'INVOKE',
    );
    frame.push('muxSrc');

    // 5. Hoist COLSK(alpha) = [A0, A1, A2] onto the TOP of the frame for 2-byte ACC_STEP!
    body.push(...getEF(dep('al', 0), 0), FN.COLSK, 'INVOKE');
    frame.push('A0', 'A1', 'A2');

    // Helpers when [..., A0(3), A1(2), A2(1), acc_pk(0)] is on top of stack (frame extra = 1!):
    const accPush = (...exprOps) => [...exprOps, HFN.ACC_STEP, 'INVOKE'];
    const colAt = (i, ex = 1) => getEF(dep('col', ex), i);
    const nxtAt = (i, ex = 1) => getEF(dep('nxt', ex), i);
    const opAt = (i, ex = 1) => getEF(dep('isOp', ex), i);

    // Initialize packed Horner accumulator acc_ABC_pk = 0
    body.push(0);

    // === Group A: 17 boolean checks (16-elem loop over col[10..26] + col[31]) ===
    body.push(
      dep('col', 1), 'PICK', 240, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', HFN.BOOL_CHK, 'INVOKE',
        HFN.ACC_STEP, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
    body.push(...accPush(...colAt(31), HFN.BOOL_CHK, 'INVOKE'));

    // === Group B: 7 decode, ROM fetch & register read checks ===
    body.push(
      ...accPush(...colAt(19), ...colAt(18, 4), FN.MULE, 'INVOKE', ...colAt(16, 4), FN.MULE, 'INVOKE'),
      ...accPush(...colAt(19), ...colAt(18, 4), FN.MULE, 'INVOKE', ...colAt(17, 4), FN.MULE, 'INVOKE'),
    );
    // c19: pc - (pc0 + 2*pc1 + 4*pc2 + 8*pc3 + 16*pc4) via loop over col[11..16] reversed
    body.push(...accPush(
      ...colAt(8),
      dep('col', 4), 'PICK', 264, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP', 'TOALTSTACK',
      0, 0, 0,
      'BEGIN',
        2, FN.MULF, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      FN.SUBE, 'INVOKE',
    ));
    // c20: ctl_word - prog_ctl_v via loop over col[16..26] reversed (10 bits!)
    body.push(...accPush(
      dep('col', 1), 'PICK', 384, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP', 'TOALTSTACK',
      0, 0, 0,
      'BEGIN',
        2, FN.MULF, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      ...getEF(dep('ctlV', 4), 0), FN.SUBE, 'INVOKE',
    ));
    body.push(...accPush(...colAt(26), ...getEF(dep('immV', 4), 0), FN.SUBE, 'INVOKE'));
    body.push(...accPush(...colAt(27), ...getEF(dep('muxDst', 4), 0), FN.SUBE, 'INVOKE'));
    body.push(...accPush(...colAt(28), ...getEF(dep('muxSrc', 4), 0), FN.SUBE, 'INVOKE'));

    // === Group C: 11 opcode execution & helper checks ===
    body.push(...accPush(...colAt(10), ...opAt(0, 4), ...oneM, FN.MULE, 'INVOKE'));
    // c25: Unified ALU res constraint
    body.push(...accPush(
      ...opAt(0), ...opAt(8, 4), FN.ADDE, 'INVOKE', ...opAt(10, 4), FN.ADDE, 'INVOKE',
      ...colAt(29, 4), ...colAt(27, 7), FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
      ...opAt(1, 4), ...colAt(29, 7), ...colAt(27, 10), FN.SUBE, 'INVOKE', ...colAt(28, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(2, 4), ...colAt(29, 7), ...colAt(27, 10), FN.SUBE, 'INVOKE', ...colAt(28, 10), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(3, 4), ...colAt(29, 7), ...colAt(27, 10), ...colAt(28, 13), FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(4, 4), ...colAt(29, 7), ...colAt(27, 10), FN.SUBE, 'INVOKE', ...colAt(26, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(5, 4), ...colAt(29, 7), ...colAt(28, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(6, 4), ...colAt(29, 7), ...colAt(26, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(7, 4), ...colAt(29, 7), ...colAt(31, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...opAt(12, 4),
      ...colAt(29, 7),
      ...colAt(30, 10), FN.SQE, 'INVOKE',
      ...colAt(27, 13), ...colAt(28, 16), FN.ADDE, 'INVOKE', ...colAt(26, 16), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      ...colAt(27, 10), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 4), FN.ADDE, 'INVOKE',
      ...colAt(28, 4), FN.MULE, 'INVOKE',
      ...colAt(31, 4), FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 4), FN.ADDE, 'INVOKE',
      ...colAt(28, 4), ...colAt(30, 7), FN.MULE, 'INVOKE',
      ...colAt(31, 7), ...oneM, FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(...opAt(10), ...colAt(28, 4), FN.MULE, 'INVOKE'));
    // SHR2, with d = src - 4*res and u = d - 2: 6*aux + u*(u^2 - 1) = 0, then aux*d = 0
    const shrD = (ex) => [...colAt(28, ex), ...colAt(29, ex + 3), 4, FN.MULF, 'INVOKE', FN.SUBE, 'INVOKE'];
    body.push(...accPush(
      ...opAt(11),
      ...colAt(30, 4), 6, FN.MULF, 'INVOKE',
      ...shrD(7), 'ROT', P - 2n, 'ADD', P, 'MOD', 'ROT', 'ROT',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', 'ROT', P - 1n, 'ADD', 'ROT', 'ROT',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(11), ...colAt(30, 4), FN.MULE, 'INVOKE',
      ...shrD(4), FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(12),
      ...colAt(30, 4),
      ...colAt(27, 7), ...colAt(28, 10), FN.ADDE, 'INVOKE', ...colAt(26, 10), FN.ADDE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 4), FN.ADDE, 'INVOKE',
      ...opAt(11, 4), FN.ADDE, 'INVOKE', ...opAt(12, 4), FN.ADDE, 'INVOKE',
      ...oneM, ...colAt(30, 4), FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 4), FN.ADDE, 'INVOKE', ...opAt(11, 4), FN.ADDE, 'INVOKE',
      ...oneM, ...colAt(31, 4), FN.MULE, 'INVOKE',
    ));
    // SHR2 quotient range: res = s7
    body.push(...accPush(
      ...opAt(11),
      ...colAt(29, 4), ...getEF(dep('s7', 7), 0), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
    ));

    // Stash acc_ABC_pk on altstack (as 1 item!)
    body.push('TOALTSTACK');

    // === Group D: 11 state transitions (all gated by notLast, factored out!) ===
    body.push(0); // acc_D_pk = 0
    // 8 register updates k=0..7 in a loop: nxt[k] - (col[k] + isDst[k] * (res - col[k]))
    body.push(
      dep('isDst', 1), 'PICK', 'TOALTSTACK',
      dep('col', 1), 'PICK', 192, 'SPLIT', 'DROP', 'TOALTSTACK',
      dep('nxt', 1), 'PICK', 192, 'SPLIT', 'DROP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT',                    // [acc(2), nK(1), rN(0)]
        'FROMALTSTACK', 24, 'SPLIT',                    // [acc(4), nK(3), rN(2), cK(1), rC(0)]
        'FROMALTSTACK', 24, 'SPLIT',                    // [acc(6), nK(5), rN(4), cK(3), rC(2), dK(1), rD(0)]
        'TOALTSTACK',                                   // alt: [..., rD] | [nK(4), rN(3), cK(2), rC(1), dK(0)]
        'SWAP', 'TOALTSTACK',                           // alt: [..., rD, rC] | [nK(3), rN(2), cK(1), dK(0)]
        2, 'ROLL', 'TOALTSTACK',                        // alt: [..., rD, rC, rN] | [acc(3), nK(2), cK(1), dK(0)]
        // Compute nK - (cK + dK * (res - cK)):
        // First unpack nK, cK, dK:
        'ROT', HFN.UNPF_FAST, 'INVOKE',                 // [acc(5), cK(4), dK(3), nK(2..0)]
        4, 'PICK', HFN.UNPF_FAST, 'INVOKE',             // [acc(8), cK(7), dK(6), nK(5..3), cK(2..0)]
        6, 'ROLL', HFN.UNPF_FAST, 'INVOKE',             // [acc(10), cK(9), nK(8..6), cK(5..3), dK(2..0)]
        ...colAt(29, 11),                               // [..., res(2..0)] (extra = 11!)
        12, 'ROLL', HFN.UNPF_FAST, 'INVOKE',            // [acc(12), nK(11..9), cK(8..6), dK(5..3), res(2..0), cK(2..0)] -> wait cK was at 12!
        FN.SUBE, 'INVOKE',                              // [acc(9), nK(8..6), cK(5..3), dK(2..0), (res-cK)(2..0)] -> wait check depths!
        FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',           // [acc(6), nK(5..3), target(2..0)]
        FN.SUBE, 'INVOKE',                              // [acc(3), (nK - target)(2..0)]
        HFN.ACC_STEP, 'INVOKE',                         // [acc'(0)]
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    );

    // pc', clk', halted' (un-gated!)
    body.push(...accPush(
      ...nxtAt(8),
      ...colAt(8, 4), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      ...opAt(0, 7), FN.SUBE, 'INVOKE',
      ...opAt(8, 7), ...colAt(31, 10), ...oneM, FN.MULE, 'INVOKE',
      ...colAt(26, 10), ...colAt(8, 13), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      FN.SUBE, 'INVOKE',
    ));
    body.push(...accPush(
      ...nxtAt(9),
      ...colAt(9, 4), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      FN.SUBE, 'INVOKE',
    ));
    body.push(...accPush(...nxtAt(10), ...opAt(0, 4), FN.SUBE, 'INVOKE'));

    // Stash acc_D_pk on altstack (alt now: [acc_ABC_pk, acc_D_pk])
    body.push('TOALTSTACK');

    // === Group E1: 11 isFirst boundary constraints (factored out!) ===
    body.push(0); // acc_E1_pk = 0
    // 4x (col[k] - stIn[k]) in a loop!
    body.push(
      dep('stin', 1), 'PICK', 'TOALTSTACK',
      dep('col', 1), 'PICK', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',      // [acc(1), cK(0)] | alt: [..., rSt, rCol]
        HFN.UNPF_FAST, 'INVOKE',                        // [acc(3), cK(2..0)]
        'FROMALTSTACK', 'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', // [acc(5), cK(4..2), rCol(1), stK(0)] | alt: [..., rSt']
        'SWAP', 'TOALTSTACK',                           // [acc(4), cK(3..1), stK(0)] | alt: [..., rSt', rCol]
        B0, 'CAT', 'BIN2NUM', 0, 0,
        FN.SUBE, 'INVOKE',
        HFN.ACC_STEP, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    );
    // 7x col[4..10] in a loop (col[96..264], 168 B)!
    body.push(
      dep('col', 1), 'PICK', 96, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE',
        HFN.ACC_STEP, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
    // Stash acc_E1_pk on altstack (alt now: [acc_ABC_pk, acc_D_pk, acc_E1_pk])
    body.push('TOALTSTACK');

    // === Group E2: 5 isLast boundary constraints (factored out!) ===
    body.push(0); // acc_E2_pk = 0
    // 4x (col[k] - stOut[k]) in a loop!
    body.push(
      dep('stout', 1), 'PICK', 'TOALTSTACK',
      dep('col', 1), 'PICK', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK',
        'SWAP', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', 0, 0,
        FN.SUBE, 'INVOKE',
        HFN.ACC_STEP, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    );
    // 1 - isOp[0]
    body.push(...accPush(...opAt(0), ...oneM));
    // Stash acc_E2_pk on altstack (alt now: [acc_ABC_pk, acc_D_pk, acc_E1_pk, acc_E2_pk])
    body.push('TOALTSTACK');

    // === Combine all 4 Horner blocks: ===
    //   acc_ALL = (((acc_ABC * a^11 + notL * acc_D) * a^11 + isF * acc_E1) * a^5 + isL * acc_E2
    // Compute al5 = a^5 and al11 = a^11 from al (pack into 24B blobs -> frame)!
    body.push(
      ...getEF(dep('al', 0), 0),                        // a
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', // [a, a^2]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', // [a, a^2, a^4]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', // [a, a^2, a^4, a^8]
      // al11 = a^8 * a^2 * a:
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE', // [a, a^2, a^4, a^10]
      11, 'PICK', 11, 'PICK', 11, 'PICK', FN.MULE, 'INVOKE', // [a, a^2, a^4, a^11]
      FN.PK_EF, 'INVOKE',                                 // [a(9..7), a^2(6..4), a^4(3..1), al11B(0)]
      // al5 = a^4 * a:
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                    // [a(9..7), a^2(6..4), al11B(3), a^4(2..0)]
      9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.MULE, 'INVOKE', // [a^2(6..4), al11B(3), a^5(2..0)]
      FN.PK_EF, 'INVOKE',                                 // [a^2(4..2), al11B(1), al5B(0)]
      4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP', 2, 'ROLL', 'DROP', // [al11B(1), al5B(0)]
    );
    frame.push('al11', 'al5');

    // Pop acc_E2, acc_E1, acc_D, acc_ABC from altstack and combine!
    // Altstack (top -> bot): [acc_E2, acc_E1, acc_D, acc_ABC]
    body.push(
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      // Stack top: [acc_E2(3), acc_E1(2), acc_D(1), acc_ABC(0)] (extra = 4!)
      FN.UNPK_SK, 'INVOKE',                               // [acc_E2(5), acc_E1(4), acc_D(3), ABC(2..0)]
      ...getEF(dep('al11', 6), 0), FN.MULE, 'INVOKE',     // [..., ABC*a^11(2..0)]
      3, 'ROLL', FN.UNPK_SK, 'INVOKE',                    // [acc_E2(7), acc_E1(6), ABC*a^11(5..3), D(2..0)]
      ...getEF(dep('notL', 8), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',                                  // [acc_E2(4), acc_E1(3), ABCD(2..0)]
      ...getEF(dep('al11', 5), 0), FN.MULE, 'INVOKE',     // [..., ABCD*a^11(2..0)]
      3, 'ROLL', FN.UNPK_SK, 'INVOKE',                    // [acc_E2(6), ABCD*a^11(5..3), E1(2..0)]
      ...getEF(dep('isF', 7), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',                                  // [acc_E2(3), ABCDE1(2..0)]
      ...getEF(dep('al5', 4), 0), FN.MULE, 'INVOKE',      // [acc_E2(3), ABCDE1*a^5(2..0)]
      3, 'ROLL', FN.UNPK_SK, 'INVOKE',                    // [ABCDE1*a^5(5..3), E2(2..0)]
      ...getEF(dep('isL', 6), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',                                  // [acc_ALL(2..0)]
    );

    // Clean frame and return [air0, air1, air2]
    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_AIR, ...body);
  }

  const omPk = [FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB']; // 1 - x + PP, lanes <= P + 1
  const mulPk = [FN.MULE_PK, 'INVOKE'];
  const sqPk = ['DUP', FN.MULE_PK, 'INVOKE'];
  const colw = [HFN.COLW_PK, 'INVOKE'];

  // 49. N11: [v_96B, g_pk] -> [sum_{j<11} g^j * eq(j; v0..v3)] (packed, lanes < 2P)
  {
    const v = (d, i) => [d, 'PICK', 24 * i, HFN.GET_PK, 'INVOKE'];
    def(HFN.N11,
      1, 'OVER',
      ...v(3, 0), ...colw, ...sqPk,
      ...v(3, 1), ...colw,                                  // [v, g, p01, g2]
      'DUP', 3, 'ROLL', ...mulPk,
      ...v(3, 0), ...mulPk, ...v(3, 1), ...mulPk,           // [v, p01, g2, g^3 v0 v1]
      2, 'PICK', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      ...sqPk, 'DUP', ...sqPk, 'TOALTSTACK',                // [v, p01, g4]
      ...v(2, 2), ...colw, 'DROP',
      ...v(1, 3), ...omPk, ...mulPk,                        // [v, lo]
      'FROMALTSTACK', 'FROMALTSTACK', ...mulPk,
      ...v(2, 2), ...omPk, ...mulPk, ...v(2, 3), ...mulPk,
      'ADD', 'NIP',
    );
  }

  // 29. EVAL_W0 (variable layout: prover/src/whir_vm.rs, module header):
  //     [z_312B, r_168B, rp_168B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
  {
    const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];
    const slice = (name, ex, from, len) => [dep(name, ex), 'PICK', from, 'SPLIT', 'NIP', ...(len ? [len, 'SPLIT', 'DROP'] : [])];
    const pkAt = (name, ex, i) => [dep(name, ex), 'PICK', 24 * i, HFN.GET_PK, 'INVOKE'];
    const times = (rn, ri, zi, ex) => [...pkAt(rn, ex, ri), ...pkAt('z', ex + 1, zi), HFN.EQ_PK, 'INVOKE', ...mulPk];

    // main columns: prod_b (1 + (gamma^(2^b) - 1) z_{7+b}), leaving gamma^32
    body.push(1, ...pkAt('gm', 1, 0));
    for (let b = 0; b < 5; b++) body.push(...pkAt('z', 2, 7 + b), ...colw, ...sqPk);
    body.push(
      // digit columns: gamma^32 (1 + (gamma - 1) z8) N11(gamma^2; z9..z12) z0 eq(r6, z1) eq(r0, z7)
      ...pkAt('gm', 2, 0), ...pkAt('z', 3, 8), ...colw, ...sqPk,
      ...slice('z', 3, 216, 0), 'SWAP', HFN.N11, 'INVOKE', ...mulPk,
      ...pkAt('z', 2, 0), ...mulPk,
      ...times('r', 6, 1, 2), ...times('r', 0, 7, 2),
      // main columns: (1 - z0) eq(r0, z1) eq(r6, z12)
      'SWAP',
      ...pkAt('z', 2, 0), ...omPk, ...mulPk,
      ...times('r', 0, 1, 2), ...times('r', 6, 12, 2),
      'ADD', FN.UNPK_SK, 'INVOKE',
      ...slice('r', 3, 24, 120), ...slice('z', 4, 48, 120), FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
      // shifted columns: eta (1 - z0) eq(r', (z1..z6, z12)) (1 - z11) N11(beta; z7..z10)
      ...slice('z', 3, 168, 96), ...pkAt('bt', 4, 0), HFN.N11, 'INVOKE',
      ...pkAt('et', 4, 0), ...mulPk,
      ...pkAt('z', 4, 0), ...omPk, ...mulPk,
      ...pkAt('z', 4, 11), ...omPk, ...mulPk,
      ...times('rp', 6, 12, 4), FN.UNPK_SK, 'INVOKE',
      dep('rp', 6), 'PICK', 144, 'SPLIT', 'DROP', ...slice('z', 7, 24, 144), FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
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

    // Libra masks sit at z0 = z1 = 1, z4 = z5 = 0, lane = (z2, z3)
    for (const zi of [4, 5]) {
      body.push(...getEF(dep('z', 3), zi), ...oneM, FN.MULE, 'INVOKE');
    }
    for (const zi of [0, 1]) body.push(...getEF(dep('z', 3), zi), FN.MULE, 'INVOKE');
    body.push(
      ...getEF(dep('z', 3), 2), ...oneM,
      ...getEF(dep('z', 6), 3), ...oneM,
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

  // 31. EVAL_FINAL_MLE: [a_final_3072B, alpha_fin_168B] -> [v0, v1, v2]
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
