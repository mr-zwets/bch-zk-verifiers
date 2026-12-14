// Compact CashVM (BCH 2026) OP_DEFINE library for MiniVM-v1 (1-round WHIR, M0=13, DEG_ZC=8):
//   - SC_DEG2 (7-rd Shift SC + 6-rd R0 SC + 7-rd Final SC)
//   - SC_DEG8 (7-rd deg-8 Zerocheck using fast 17B-slot COLSK + MUL_COL17_PK Horner)
//   - EVAL_EQ (k=6, k=7)
//   - EVAL_SHIFT_T (128-row 64+64 cyclic shift bijection T)
//   - EVAL_AIR (62-constraint universal MiniVM-v1 AIR with 32-instr ROM, 8 regs, 13 opcodes)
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
    1, 'OVER', 'SIZE', 'NIP', 24, 'DIV', 'LSHIFTNUM', 'TOALTSTACK', // alt: [count = 2^k]
    FN.EXPAND_EQ, 'INVOKE',                                        // [eq_0, ..., eq_{n-1}] (eq_{n-1} on top!)
    new Uint8Array(0), 'FROMALTSTACK',                             // [eq_0..eq_{n-1}, out(1), rem(0)]
    'BEGIN',
      'TOALTSTACK', 'TOALTSTACK',                                  // alt: [rem, out]
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE',                    // eq_i_24B
      'FROMALTSTACK', 'CAT',                                       // out' = eq_i || out
      'FROMALTSTACK', '1SUB', 'DUP', 'NOT',
    'UNTIL',
    'DROP',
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
  //     T(x, y) = eq(x6, y6) * inc6(x[0..6], y[0..6])
  def(FN.EVAL_SHIFT_T,
    // Split x6, y6 and compute eq6 -> stash on altstack
    144, 'SPLIT', 'TOALTSTACK',           // [x_168B, y_144B] | alt: [y6]
    'SWAP', 144, 'SPLIT',                 // [y_144B, x_144B, x6]
    HFN.UNPF_FAST, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    HFN.EQ_STEP, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [eq6B] | stack: [y_144B(1), x_144B(0)]
    // Init acc = 0 (24B), carry = 1 (24B)
    new Uint8Array(24), Uint8Array.of(1, ...new Array(23).fill(0)),
    // Stack: [y_rem(3), x_rem(2), accB(1), carryB(0)]
    'BEGIN',
      2, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', // x_i (24B) | alt: [eq6B, x_rest]
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', // y_i (24B) | alt: [eq6B, x_rest, y_rest]
      // Stack: [accB(3), carryB(2), xiB(1), yiB(0)]
      // 1. eq_i = EQ_STEP(xi, yi), acc * eq_i
      1, 'PICK', HFN.UNPF_FAST, 'INVOKE',
      1, 'PICK', HFN.UNPF_FAST, 'INVOKE',   // wait: after 3 pushes yiB is at 3!
      '2DROP', 'DROP', '2DROP', 'DROP',     // (replaced below with clean explicit offsets)
    'UNTIL',
  );
  // Replace 28 cleanly without dummy code!
  defs.pop();
  def(FN.EVAL_SHIFT_T,
    144, 'SPLIT', 'TOALTSTACK',
    'SWAP', 144, 'SPLIT',
    HFN.UNPF_FAST, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    HFN.EQ_STEP, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [eq6B] | stack: [y_144B, x_144B]
    new Uint8Array(24), Uint8Array.of(1, ...new Array(23).fill(0)),
    // Stack: [y_rem(3), x_rem(2), accB(1), carryB(0)]
    'BEGIN',
      2, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',   // [y_rem(3), accB(2), carryB(1), xiB(0)] | alt: [eq6B, x_rest]
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',   // [accB(3), carryB(2), xiB(1), yiB(0)] | alt: [eq6B, x_rest, y_rest]
      // acc_part1 = acc * EQ_STEP(xi, yi)
      3, 'PICK', HFN.UNPF_FAST, 'INVOKE',     // [..., acc(3)] (xiB@4, yiB@3)
      4, 'PICK', HFN.UNPF_FAST, 'INVOKE',     // [..., acc(3), xi(3)] (yiB@6)
      6, 'PICK', HFN.UNPF_FAST, 'INVOKE',     // [..., acc(3), xi(3), yi(3)]
      HFN.EQ_STEP, 'INVOKE', FN.MULE, 'INVOKE', // [accB(6), carryB(5), xiB(4), yiB(3), acc*eq(2..0)]
      // acc_part2 = carry * (1 - xi) * yi
      5, 'PICK', HFN.UNPF_FAST, 'INVOKE',     // carry (xiB@7, yiB@6)
      7, 'PICK', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE', // carry*(1-xi) (yiB@6)
      6, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',  // [accB(4), carryB(3), xiB(2), yiB(1), acc'B(0)]
      // carry' = carry * xi * (1 - yi)
      3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',     // [accB(6), xiB(5), yiB(4), acc'B(3), carry(2..0)]
      5, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', // [accB(5), yiB(4), acc'B(3), carry*xi(2..0)]
      4, 'ROLL', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',                     // [accB(2), acc'B(1), carry'B(0)]
      'ROT', 'DROP',                          // [acc'B(1), carry'B(0)]
      'FROMALTSTACK', 'FROMALTSTACK',         // [acc'B(3), carry'B(2), y_rest(1), x_rest(0)]
      'SIZE', 'NOT', 'TOALTSTACK',            // alt: [eq6B, done]
      3, 'ROLL', 3, 'ROLL',                   // [y_rest(3), x_rest(2), acc'B(1), carry'B(0)]
      'FROMALTSTACK',
    'UNTIL',
    // Stack: [y_empty(3), x_empty(2), accB(1), carryB(0)] | alt: [eq6B]
    HFN.UNPF_FAST, 'INVOKE',
    3, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
  );

  // 27. EVAL_AIR (Universal MiniVM-v1 62-constraint AIR):
  //     [r_168B, col_768B, nxt_264B, prog_320B, stIn_32B, stOut_32B, a0, a1, a2] -> [air0, air1, air2]
  {
    const frame = ['r', 'col', 'nxt', 'prog', 'stin', 'stout', 'al'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    // Pack alpha into 24B blob so frame has uniform 1-item slots
    body.push(FN.PK_EF, 'INVOKE');

    // 1. Compute isFirstB = prod_{i=0..5}(1 - r[i]) and isLastB = prod_{i=0..5} r[i]
    body.push(1, 0, 0);
    for (let i = 0; i < 6; i++) {
      body.push(...getEF(dep('r', 3), i), ...oneM, FN.MULE, 'INVOKE');
    }
    body.push(FN.PK_EF, 'INVOKE');
    frame.push('isF');

    body.push(1, 0, 0);
    for (let i = 0; i < 6; i++) {
      body.push(...getEF(dep('r', 3), i), FN.MULE, 'INVOKE');
    }
    body.push(
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
      ...oneM, FN.PK_EF, 'INVOKE', 'FROMALTSTACK', 'SWAP',
    );
    frame.push('isL', 'notL');

    // 2. 32-instruction ROM lookup via EXPAND_EQ on col[11..16] (120B):
    //    Compute progCtlV (24B) and progImmV (24B) directly from [isPc[0]..isPc[31]]!
    body.push(
      dep('col', 0), 'PICK', 264, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
      FN.EXPAND_EQ, 'INVOKE',                                 // [..., isPc[0]..isPc[31]] (32 items)
      dep('prog', 32), 'PICK', 64, 'SPLIT',                   // [..., isPc[0..31], ctl64(1), imm256(0)]
      0, 0,                                                   // [..., isPc[0..31], ctl64(3), imm256(2), ctlAcc(1), immAcc(0)]
      'BEGIN',
        // Split last 2B from ctl64 and last 8B from imm256, pop isPc[k] (at depth 4!)
        3, 'ROLL', 'SIZE', 2, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', // ctl64', alt:[ctl_k]
        3, 'ROLL', 'SIZE', 8, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', // imm256', alt:[ctl_k, imm_k]
        // Stack: [..., isPc[k](4), ctlAcc(3), immAcc(2), ctl64'(1), imm256'(0)]
        4, 'ROLL',                                            // isPc[k]
        'DUP', 'FROMALTSTACK', 'MUL', 4, 'ROLL', 'ADD',       // [..., ctlAcc(4), ctl64'(3), imm256'(2), isPc[k](1), immAcc'(0)]
        'SWAP', 'FROMALTSTACK', 'MUL', 4, 'ROLL', 'ADD',      // [..., ctl64'(3), imm256'(2), immAcc'(1), ctlAcc'(0)]
        'SWAP',                                               // [..., ctl64'(3), imm256'(2), ctlAcc'(1), immAcc'(0)]
        2, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [immV_B]
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE',               // ctlV_B
      'NIP', 'NIP',                                           // drop empty ctl64', imm256'
      'FROMALTSTACK',                                         // [..., ctlV_B, immV_B]
    );
    frame.push('ctlV', 'immV');

    // 3. Expand isOp (col[16..20], 96B -> 384B blob) & isDst (col[20..23], 72B -> 192B blob)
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

    // 4. Compute muxDst = sum_{k=0..7} isDst[k] * col[k] and muxSrc = sum_{k=0..7} isSrc[k] * col[k]
    body.push(0, 0, 0);
    for (let k = 0; k < 8; k++) {
      body.push(
        ...getEF(dep('isDst', 3), k),
        ...getEF(dep('col', 6), k),
        FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      );
    }
    body.push(FN.PK_EF, 'INVOKE');
    frame.push('muxDst');

    body.push(
      dep('col', 0), 'PICK', 552, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP',
      HFN.EXP_TO_BLOB, 'INVOKE',
    );
    frame.push('isSrc');
    body.push(0, 0, 0);
    for (let k = 0; k < 8; k++) {
      body.push(
        ...getEF(dep('isSrc', 3), k),
        ...getEF(dep('col', 6), k),
        FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      );
    }
    body.push(FN.PK_EF, 'INVOKE', 'NIP'); // drop isSrc immediately!
    frame.pop();
    frame.push('muxSrc');

    // Helper: accumulate constraint into [acc0, acc1, acc2] on top of stack!
    // Before exprOps runs, stack top is [..., acc0(2), acc1(1), acc2(0)], so frame items are at extra = 3!
    const accPush = (...exprOps) => [
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...exprOps,
      FN.ADDE, 'INVOKE',
    ];
    const colAt = (i, ex = 3) => getEF(dep('col', ex), i);
    const nxtAt = (i, ex = 3) => getEF(dep('nxt', ex), i);
    const opAt = (i, ex = 3) => getEF(dep('isOp', ex), i);
    const dstAt = (i, ex = 3) => getEF(dep('isDst', ex), i);

    // Initialize Horner accumulator acc = [0, 0, 0]
    body.push(0, 0, 0);

    // === Group A: 17 boolean checks ===
    body.push(...accPush(...colAt(10), HFN.BOOL_CHK, 'INVOKE'));
    for (let i = 11; i < 26; i++) {
      body.push(...accPush(...colAt(i), HFN.BOOL_CHK, 'INVOKE'));
    }
    body.push(...accPush(...colAt(31), HFN.BOOL_CHK, 'INVOKE'));

    // === Group B: 7 decode, ROM fetch & register read checks ===
    // c17: op3 * op2 * op0; c18: op3 * op2 * op1
    body.push(
      ...accPush(...colAt(19), ...colAt(18, 6), FN.MULE, 'INVOKE', ...colAt(16, 6), FN.MULE, 'INVOKE'),
      ...accPush(...colAt(19), ...colAt(18, 6), FN.MULE, 'INVOKE', ...colAt(17, 6), FN.MULE, 'INVOKE'),
    );
    // c19: pc - (pc0 + 2*pc1 + 4*pc2 + 8*pc3 + 16*pc4)
    body.push(...accPush(
      ...colAt(8),
      ...colAt(15, 6), 2, FN.MULF, 'INVOKE', ...colAt(14, 9), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(13, 9), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(12, 9), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(11, 9), FN.ADDE, 'INVOKE',
      FN.SUBE, 'INVOKE',
    ));
    // c20: ctl_word - prog_ctl_v
    // ctl_word = op0 + 2*op1 + 4*op2 + 8*op3 + 16*dst0 + 32*dst1 + 64*dst2 + 128*src0 + 256*src1 + 512*src2
    body.push(...accPush(
      ...colAt(25), 2, FN.MULF, 'INVOKE', ...colAt(24, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(23, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(22, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(21, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(20, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(19, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(18, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(17, 6), FN.ADDE, 'INVOKE',
      2, FN.MULF, 'INVOKE', ...colAt(16, 6), FN.ADDE, 'INVOKE',
      ...getEF(dep('ctlV', 6), 0), FN.SUBE, 'INVOKE',
    ));
    // c21: imm - prog_imm_v
    body.push(...accPush(...colAt(26), ...getEF(dep('immV', 6), 0), FN.SUBE, 'INVOKE'));
    // c22: val_dst - muxDst
    body.push(...accPush(...colAt(27), ...getEF(dep('muxDst', 6), 0), FN.SUBE, 'INVOKE'));
    // c23: val_src - muxSrc
    body.push(...accPush(...colAt(28), ...getEF(dep('muxSrc', 6), 0), FN.SUBE, 'INVOKE'));

    // === Group C: 11 opcode execution & helper checks ===
    // c24: halted * (1 - isOp[0])
    body.push(...accPush(...colAt(10), ...opAt(0, 6), ...oneM, FN.MULE, 'INVOKE'));
    // c25: Unified ALU res constraint
    body.push(...accPush(
      // isKeep * (res - val_dst)
      ...opAt(0), ...opAt(8, 6), FN.ADDE, 'INVOKE', ...opAt(10, 6), FN.ADDE, 'INVOKE',
      ...colAt(29, 6), ...colAt(27, 9), FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
      // + isOp[1] * (res - val_dst - val_src)
      ...opAt(1, 6), ...colAt(29, 9), ...colAt(27, 12), FN.SUBE, 'INVOKE', ...colAt(28, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[2] * (res - val_dst + val_src)
      ...opAt(2, 6), ...colAt(29, 9), ...colAt(27, 12), FN.SUBE, 'INVOKE', ...colAt(28, 12), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[3] * (res - val_dst * val_src)
      ...opAt(3, 6), ...colAt(29, 9), ...colAt(27, 12), ...colAt(28, 15), FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[4] * (res - val_dst - imm)
      ...opAt(4, 6), ...colAt(29, 9), ...colAt(27, 12), FN.SUBE, 'INVOKE', ...colAt(26, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[5] * (res - val_src)
      ...opAt(5, 6), ...colAt(29, 9), ...colAt(28, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[6] * (res - imm)
      ...opAt(6, 6), ...colAt(29, 9), ...colAt(26, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[7] * (res - is_zero)
      ...opAt(7, 6), ...colAt(29, 9), ...colAt(31, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // + isOp[12] * (res - aux^2 * (val_dst + val_src + imm) - val_dst)
      ...opAt(12, 6),
      ...colAt(29, 9),
      ...colAt(30, 12), FN.SQE, 'INVOKE',
      ...colAt(27, 15), ...colAt(28, 18), FN.ADDE, 'INVOKE', ...colAt(26, 18), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      ...colAt(27, 12), FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ));
    // c26: (isOp[7] + isOp[8]) * val_src * is_zero
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 6), FN.ADDE, 'INVOKE',
      ...colAt(28, 6), FN.MULE, 'INVOKE',
      ...colAt(31, 6), FN.MULE, 'INVOKE',
    ));
    // c27: (isOp[7] + isOp[8]) * (val_src * aux - (1 - is_zero))
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 6), FN.ADDE, 'INVOKE',
      ...colAt(28, 6), ...colAt(30, 9), FN.MULE, 'INVOKE',
      ...colAt(31, 9), ...oneM, FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
    ));
    // c28: isOp[10] * val_src
    body.push(...accPush(...opAt(10), ...colAt(28, 6), FN.MULE, 'INVOKE'));
    // c29: isOp[11] * (aux - d*(d-1)) where d = val_src - 4*res
    body.push(...accPush(
      ...opAt(11),
      ...colAt(30, 6),
      ...colAt(28, 9), ...colAt(29, 12), 4, FN.MULF, 'INVOKE', FN.SUBE, 'INVOKE',
      HFN.BOOL_CHK, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    // c30: isOp[11] * aux * (d - 2) * (d - 3)
    body.push(...accPush(
      ...opAt(11), ...colAt(30, 6), FN.MULE, 'INVOKE',
      ...colAt(28, 6), ...colAt(29, 9), 4, FN.MULF, 'INVOKE', FN.SUBE, 'INVOKE', // d
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      'ROT', P - 2n, 'ADD', P, 'MOD', 'ROT', 'ROT', // d - 2
      5, 'ROLL', P - 3n, 'ADD', P, 'MOD', 5, 'ROLL', 5, 'ROLL', // d - 3
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    // c31: isOp[12] * (aux - t^3)
    body.push(...accPush(
      ...opAt(12),
      ...colAt(30, 6),
      ...colAt(27, 9), ...colAt(28, 12), FN.ADDE, 'INVOKE', ...colAt(26, 12), FN.ADDE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    // c32: (1 - isOp[7] - isOp[8] - isOp[11] - isOp[12]) * aux
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 6), FN.ADDE, 'INVOKE',
      ...opAt(11, 6), FN.ADDE, 'INVOKE', ...opAt(12, 6), FN.ADDE, 'INVOKE',
      ...oneM, ...colAt(30, 6), FN.MULE, 'INVOKE',
    ));
    // c33: (1 - isOp[7] - isOp[8]) * is_zero
    body.push(...accPush(
      ...opAt(7), ...opAt(8, 6), FN.ADDE, 'INVOKE',
      ...oneM, ...colAt(31, 6), FN.MULE, 'INVOKE',
    ));
    // c34 (c_extra): is_zero * aux
    body.push(...accPush(...colAt(31), ...colAt(30, 6), FN.MULE, 'INVOKE'));

    // === Group D: 11 state transitions gated by notLast ===
    for (let k = 0; k < 8; k++) {
      body.push(...accPush(
        ...getEF(dep('notL', 3), 0),
        ...nxtAt(k, 6),
        ...colAt(k, 9),
        ...dstAt(k, 12), ...colAt(29, 15), ...colAt(k, 18), FN.SUBE, 'INVOKE',
        FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
        FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
      ));
    }
    // pc' transition: notLast * (nxt[8] - (pc + 1 - isOp[0] + isOp[8]*(1-is_zero)*(imm - (pc+1))))
    body.push(...accPush(
      ...getEF(dep('notL', 3), 0),
      ...nxtAt(8, 6),
      ...colAt(8, 9), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT', // pc+1
      ...opAt(0, 12), FN.SUBE, 'INVOKE',
      ...opAt(8, 12), ...colAt(31, 15), ...oneM, FN.MULE, 'INVOKE',
      ...colAt(26, 15), ...colAt(8, 18), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    // clk' transition: notLast * (nxt[9] - (clk + 1))
    body.push(...accPush(
      ...getEF(dep('notL', 3), 0),
      ...nxtAt(9, 6),
      ...colAt(9, 9), 'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));
    // halted' transition: notLast * (nxt[10] - isOp[0])
    body.push(...accPush(
      ...getEF(dep('notL', 3), 0),
      ...nxtAt(10, 6), ...opAt(0, 9), FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',
    ));

    // === Group E: 16 boundary constraints ===
    const getBaseLane = (name, k, ex) => [
      dep(name, ex), 'PICK', 8 * k, 'SPLIT', 'NIP', 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 0, 0,
    ];
    for (let k = 0; k < 4; k++) {
      body.push(...accPush(
        ...getEF(dep('isF', 3), 0),
        ...colAt(k, 6), ...getBaseLane('stin', k, 9), FN.SUBE, 'INVOKE',
        FN.MULE, 'INVOKE',
      ));
    }
    for (let k = 4; k < 8; k++) {
      body.push(...accPush(...getEF(dep('isF', 3), 0), ...colAt(k, 6), FN.MULE, 'INVOKE'));
    }
    for (const cIdx of [8, 9, 10]) {
      body.push(...accPush(...getEF(dep('isF', 3), 0), ...colAt(cIdx, 6), FN.MULE, 'INVOKE'));
    }
    for (let k = 0; k < 4; k++) {
      body.push(...accPush(
        ...getEF(dep('isL', 3), 0),
        ...colAt(k, 6), ...getBaseLane('stout', k, 9), FN.SUBE, 'INVOKE',
        FN.MULE, 'INVOKE',
      ));
    }
    body.push(...accPush(...getEF(dep('isL', 3), 0), ...opAt(0, 6), ...oneM, FN.MULE, 'INVOKE'));

    // Multiply final acc by is_wit = 1 - r[6]
    body.push(...getEF(dep('r', 3), 6), ...oneM, FN.MULE, 'INVOKE');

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

    // col_w_gamma * eq(r, z_row)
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

    // col_w_beta for NEXT_COLS = 0..10:
    //   p01 = (1-z8+b1*z8)*(1-z9+b2*z9)
    //   lo8 = (1-z11)*(1-z12)*p01*(1-z10+b4*z10)
    //   hi3 = b8*(1-z10)*z11*(1-z12)*(p01 - b3*z8*z9)
    body.push(
      // Compute p01 and b4 on stack
      1, 0, 0, ...getEF(dep('bt', 6), 0),
      ...getEF(dep('z', 9), 8), HFN.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
      ...getEF(dep('z', 9), 9), HFN.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
      // Stack top: [..., eqR*colG(6..8), p01(5..3), b4(2..0)]
      // Compute lo8 = p01 * (1-z10+b4*z10) * (1-z11)*(1-z12)
      5, 'PICK', 5, 'PICK', 5, 'PICK',                       // p01
      5, 'PICK', 5, 'PICK', 5, 'PICK',                       // b4
      ...getEF(dep('z', 15), 10), HFN.COLW_STEP, 'INVOKE', '2DROP', 'DROP',
      ...getEF(dep('z', 12), 11), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 12), ...oneM, FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',              // alt: [lo8(3)] | top: [p01(5..3), b4(2..0)]
      // Compute hi3 = b8 * (1-z10) * z11 * (1-z12) * (p01 - b3*z8*z9)
      FN.SQE, 'INVOKE',                                      // b8 (top: [p01(5..3), b8(2..0)])
      ...getEF(dep('z', 9), 10), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 11), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 12), ...oneM, FN.MULE, 'INVOKE', // [p01(5..3), hi_pref(2..0)]
      // p01 - b3*z8*z9
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                       // [hi_pref(5..3), p01(2..0)]
      ...getEF(dep('bt', 9), 0), 2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE', // b3
      ...getEF(dep('z', 12), 8), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 12), 9), FN.MULE, 'INVOKE',
      FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE',                  // hi3
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE', // col_w_beta = hi3 + lo8
      dep('rp', 6), 'PICK', dep('z', 7), 'PICK', 24, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
      ...getEF(dep('et', 6), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 0), ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
    );
    frame.push('wit');

    // Mask part (identical to whir-m1-d13!)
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
