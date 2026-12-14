// Compact CashVM (BCH 2026) OP_DEFINE library for MiniVM-v2 (4-input 1-round WHIR, M0=13, Q0=17, DEG_ZC=8):
//   - SC_DEG2 (7-rd Shift SC + 6-rd R0 SC + 7-rd Final SC)
//   - SC_DEG8 (7-rd deg-8 Zerocheck using fast 17B-slot COLSK + MUL_COL17_PK Horner)
//   - EVAL_EQ (k=6, k=7)
//   - EVAL_SHIFT_T (128-row 64+64 cyclic shift bijection T)
//   - EVAL_AIR (62-constraint universal MiniVM AIR optimized with packed 17B ACC_STEP,
//     DOT_EF_8, looped Groups A/D/E, and factored notLast/isFirst/isLast Horner blocks!)
//   - EVAL_W0 (M0=13 analytic weight for N_COLS=32, N_NEXT=11 + block-spread Libra masks)
//   - EVAL_FINAL_MLE (128-coeff monomial MLE with canonical < P check on all 384 lanes)
import {asm} from './asm.mjs';
import {P} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const HFN = {
  UNPF_FAST: 32,
  GET_EF: 33,
  ONE_M: 34,
  UNP_FWD_PK: 55,
  HORNER_PK: 36,
  EQ_STEP: 39,
  COLW_STEP: 40,
  BOOL_CHK: 44,
  EXP_TO_BLOB: 45,
  ACC_STEP: 46,
  DOT_EF_8: 48,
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

  // 28. EVAL_SHIFT_T (128-row 64+64 cyclic shift): [x_168B, y_168B] -> [t0, t1, t2]
  def(FN.EVAL_SHIFT_T,
    144, 'SPLIT', 'TOALTSTACK',
    'SWAP', 144, 'SPLIT',
    HFN.UNPF_FAST, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    HFN.EQ_STEP, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    new Uint8Array(24), Uint8Array.of(1, ...new Array(23).fill(0)),
    'BEGIN',
      2, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',
      3, 'PICK', HFN.UNPF_FAST, 'INVOKE',
      4, 'PICK', HFN.UNPF_FAST, 'INVOKE',
      6, 'PICK', HFN.UNPF_FAST, 'INVOKE',
      HFN.EQ_STEP, 'INVOKE', FN.MULE, 'INVOKE',
      5, 'PICK', HFN.UNPF_FAST, 'INVOKE',
      7, 'PICK', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE',
      6, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      5, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
      4, 'ROLL', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
      'ROT', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    HFN.UNPF_FAST, 'INVOKE',
    3, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
  );

  // 27. EVAL_AIR (Universal MiniVM 62-constraint AIR — optimized packed ACC_STEP + factored gates!):
  //     [r_168B, col_768B, nxt_264B, prog_320B, stIn_32B, stOut_32B, a0, a1, a2] -> [air0, air1, air2]
  {
    const frame = ['r', 'col', 'nxt', 'prog', 'stin', 'stout', 'al'];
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
    body.push(...accPush(
      ...opAt(11),
      ...colAt(30, 4),
      ...colAt(28, 7), ...colAt(29, 10), 4, FN.MULF, 'INVOKE', FN.SUBE, 'INVOKE',
      HFN.BOOL_CHK, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(
      ...opAt(11), ...colAt(30, 4), FN.MULE, 'INVOKE',
      ...colAt(28, 4), ...colAt(29, 7), 4, FN.MULF, 'INVOKE', FN.SUBE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      'ROT', P - 2n, 'ADD', P, 'MOD', 'ROT', 'ROT',
      5, 'ROLL', P - 3n, 'ADD', P, 'MOD', 5, 'ROLL', 5, 'ROLL',
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE',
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
      ...opAt(7), ...opAt(8, 4), FN.ADDE, 'INVOKE',
      ...oneM, ...colAt(31, 4), FN.MULE, 'INVOKE',
    ));
    body.push(...accPush(...colAt(31), ...colAt(30, 4), FN.MULE, 'INVOKE'));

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
    //   acc_ALL = (((acc_ABC * a^11 + notL * acc_D) * a^11 + isF * acc_E1) * a^5 + isL * acc_E2) * (1 - r[6])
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
      FN.ADDE, 'INVOKE',                                  // [acc_ALL(2..0)] (extra = 3!)
      // Multiply by is_wit = 1 - r[6]
      ...getEF(dep('r', 3), 6), ...oneM, FN.MULE, 'INVOKE',
    );

    // Clean frame and return [air0, air1, air2]
    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_AIR, ...body);
  }

  // 29. EVAL_W0 (M0=13, N_COLS=32, N_NEXT=11 = cols 0..10):
  //     [z_312B, r_168B, rp_168B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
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
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      ...getEF(dep('z', 15), 10), HFN.COLW_STEP, 'INVOKE', '2DROP', 'DROP',
      ...getEF(dep('z', 12), 11), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 12), ...oneM, FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      FN.SQE, 'INVOKE',
      ...getEF(dep('z', 9), 10), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 11), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 12), ...oneM, FN.MULE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      ...getEF(dep('bt', 9), 0), 2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 8), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 9), FN.MULE, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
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
