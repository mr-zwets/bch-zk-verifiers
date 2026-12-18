// CashVM (BCH 2026) OP_DEFINE library for REC3-RV32IM-v1 (Outer Non-ZK M0=19, m_fin=6, N_NEXT=32, DEG_ZC=9):
//   - SC_DEG2 (13-rd Shift SC + 13-rd WHIR Fold SC + 6-rd Final SC)
//   - SC_DEG9 (13-rd deg-9 Outer Zerocheck: 9 EFs = 216 B/round, c1 = cl - 2*c0 - sum(c2..c9), deg-9 Horner!)
//   - EVAL_EQ (any k >= 1, packed MULE_PK)
//   - EVAL_SHIFT_T_13 (any L-bit cyclic +1 mod 2^L shift bijection T in 17B packed MULE_PK: works for L=13 AND L=9!)
//   - EVAL_W0_REC (Non-ZK M0=19 analytic weight: OUTER_LOG_ROWS=13, OUTER_N_COLS=64, OUTER_N_NEXT=32!)
//   - EVAL_FINAL_MLE (works for ANY m_fin >= 1: outer m_fin=6 (64 EFs = 1,536 B) AND inner m_fin=5 (32 EFs = 768 B)!)
//   - HORNER_BLOB_CANON (streaming 96B-chunked Horner + canonical < P check: works for 64 cols (1,536 B) & 32 next cols (768 B)!)
//   - checkInnerChalCanon (validates 619 u64le < P + 39 u24le < 2^20 in INNER_CHAL_RV32 = 5,069 B)
import {asm} from './asm.mjs';
import {P, OUTER_LOG_COLS, OUTER_LOG_NEXT, OUTER_LOG_ROWS, INNER_CHAL_BYTES, INNER_CHAL_F_BYTES} from './js_ref.mjs';
import {FN, SHL, SL} from './kernels.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const HFN = {
  UNPF_FAST: 35,
  GET_PK17: 36,
  UNP_PK_CANON: 37,
  UNP_FWD_PK: 38,
  HORNER_BLOB_CANON: 39,
  SUB_PK: 45,
  ADD_PK: 46,
  ONE_M_PK: 47,
  EVAL_EQ_POW_EF: 49,
  PK17_TO_24: 51,
  MULE_RAW: 56,
};

export const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
export const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

// Clean StackBuilder for zero-bug CashVM generation with automatic stack depth tracking!
export class StackBuilder {
  constructor(initFrame = []) {
    this.frame = [...initFrame];
    this.ops = [];
  }
  depth(name) {
    const idx = this.frame.lastIndexOf(name);
    if (idx < 0) throw new Error(`StackBuilder: unknown var '${name}' (frame: [${this.frame.join(', ')}])`);
    return this.frame.length - 1 - idx;
  }
  emit(...ops) {
    this.ops.push(...ops);
  }
  push(name, ...ops) {
    this.ops.push(...ops);
    this.frame.push(name);
  }
  pushMany(names, ...ops) {
    this.ops.push(...ops);
    this.frame.push(...names);
  }
  pick(name) {
    const d = this.depth(name);
    if (d === 0) this.ops.push('DUP');
    else if (d === 1) this.ops.push('OVER');
    else this.ops.push(d, 'PICK');
    this.frame.push(null);
  }
  roll(name) {
    const d = this.depth(name);
    if (d === 1) this.ops.push('SWAP');
    else if (d === 2) this.ops.push('ROT');
    else if (d > 2) this.ops.push(d, 'ROLL');
    const [v] = this.frame.splice(this.frame.length - 1 - d, 1);
    this.frame.push(v);
  }
  drop(name) {
    this.roll(name);
    this.ops.push('DROP');
    this.frame.pop();
  }
  dropTop(n = 1) {
    for (let i = 0; i < Math.floor(n / 2); i++) this.ops.push('2DROP');
    if (n % 2 === 1) this.ops.push('DROP');
    this.frame.splice(this.frame.length - n, n);
  }
  renameTop(n, names) {
    if (names.length !== n) throw new Error('renameTop length mismatch');
    for (let i = 0; i < n; i++) this.frame[this.frame.length - n + i] = names[i];
  }
  op(nIn, outNames, ...ops) {
    this.frame.splice(this.frame.length - nIn, nIn);
    this.ops.push(...ops);
    if (outNames === null || outNames === undefined) {
      this.frame.push(null);
    } else if (typeof outNames === 'number') {
      for (let i = 0; i < outNames; i++) this.frame.push(null);
    } else if (typeof outNames === 'string') {
      this.frame.push(outNames);
    } else {
      this.frame.push(...outNames);
    }
  }
  finish() {
    return this.ops;
  }
}

export function buildRecCoreOpsDefs() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 35. UNPF_FAST: [24B] -> [a0, a1, a2]
  def(HFN.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
    B0, 'CAT', 'BIN2NUM', 'ROT',
  );

  // 36. GET_PK17: [blob, byte_off] -> [ef_pk17]
  def(HFN.GET_PK17, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', ...pk24To17);

  // 51. PK17_TO_24: [ef_pk17_canon] -> [24B]
  def(HFN.PK17_TO_24,
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP', 'TOALTSTACK',
    8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );

  // 56. MULE_RAW: [a_pk, b_pk] -> [unreduced (a*b mod X^3-7), lanes < 15*P^2 < 2^132]
  def(HFN.MULE_RAW,
    'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
  );

  // 45. SUB_PK: [a_pk, b_pk] -> [canon(a - b)]
  def(HFN.SUB_PK, 'SWAP', FN.P_PK, 'INVOKE', 'ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  // 46. ADD_PK: [a_pk, b_pk] -> [canon(a + b)]
  def(HFN.ADD_PK, 'ADD', FN.CANON17, 'INVOKE');

  // 47. ONE_M_PK: [a_pk] -> [canon(1 - a)]
  def(HFN.ONE_M_PK, FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  // 37. UNP_PK_CANON: [24B] -> [ef_pk17] with canonical < P check on all 3 lanes!
  def(HFN.UNP_PK_CANON,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT', B0, 'CAT', 'BIN2NUM', 'ROT',
    '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN', 'VERIFY',
    ...pk17,
  );

  // 38. UNP_FWD_PK: [blob_24nB] -> [v_0_pk, ..., v_{n-1}_pk]
  def(HFN.UNP_FWD_PK,
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 39. HORNER_BLOB_CANON: [blob_96kB(3), A0(2), A1(1), A2(0)] -> [h_24B]
  //     Streaming 96B-chunked reverse Horner using HFN.UNP_PK_CANON (exact for BOTH 64 cols = 1536 B AND 28 next = 672 B!)
  def(HFN.HORNER_BLOB_CANON,
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 96, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT',
        'SWAP', 'TOALTSTACK',
        HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  );

  // 49. EVAL_EQ_POW_EF: [u_24B, z_blob_24mB] -> [eq0, eq1, eq2]
  def(HFN.EVAL_EQ_POW_EF,
    'SWAP', ...pk24To17, 'SWAP',
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17,
      'OVER', 'DUP', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', FN.UNPK_SK, 'INVOKE',
  );

  // 26. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(FN.SC_DEG2,
    ...pk17,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      2, 'ROLL', 48, 'SPLIT',
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',
      5, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        6, 'PICK', FN.CHK_POW, 'INVOKE',
      'ENDIF',
      FN.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      ...pk17, 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK',
      24, 'SPLIT',
      HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',
      'ROT', 2, 'PICK', 'DUP', 'ADD', 'SUB', 'OVER', 'SUB',
      FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      'ROT', 'OVER', FN.MULE_PK, 'INVOKE',
      'ROT', 'ADD',
      FN.CANON17, 'INVOKE',
      FN.MULE_PK, 'INVOKE',
      'ADD', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
    FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
  );

  // 29. SC_DEG9 (REC3-RV32IM-v1 Outer Deg-9 Zerocheck: 9 EFs = 216 B/round: c0, c2..c9):
  //     [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(FN.SC_DEG9,
    ...pk17,                                                  // [rounds(3), stream(2), st(1), cl_pk(0)]
    new Uint8Array(0), 'TOALTSTACK',                          // alt: [r_blob]
    'BEGIN',
      2, 'ROLL', 216, 'SPLIT',                                // [rounds(4), st(3), cl_pk(2), msg216(1), remStream(0)]
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',       // [rounds(4), cl_pk(3), msg216(2), remStream(1), st'(0)]
      FN.SQZ_EF, 'INVOKE',                                    // [rounds(7), cl_pk(6), msg216(5), remStream(4), st''(3), r0, r1, r2]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',            // r_blob ||= pk(r)
      FN.COLSK, 'INVOKE',                                     // [rounds(7), cl_pk(6), msg216(5), remStream(4), st''(3), R0, R1, R2]
      5, 'ROLL', 24, 'SPLIT', 'SWAP',
      HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',               // alt: [r_blob, c0_pk] | [rounds(7), cl_pk(6), remStream(5), st''(4), R0..2, msg192(0)]
      0, 0, 'ROT',                                            // [..., R0(5), R1(4), R2(3), sum=0(2), acc=0(1), msg192(0)]
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        HFN.UNP_PK_CANON, 'INVOKE',
        'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
        5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',                                                 // [rounds(8), cl_pk(7), remStream(6), st''(5), R0..2(4..2), sum(1), acc(0)]
      'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD', // sum + 2*c0 (< 10*P!)
      7, 'ROLL', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 10, 'MUL', 'ADD', FN.CANON17, 'INVOKE', // c1 = canon(cl - sum - 2*c0)
      4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD',                       // c1 + r*acc
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',       // c0 + r*(c1 + r*acc)
      FN.CANON17, 'INVOKE',                                   // [rounds(3), remStream(2), st''(1), cl_new(0)]
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    3, 'ROLL', 'DROP', FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
  );

  // 30. EVAL_EQ (handles ANY k >= 1, packed MULE_PK, zero CANON17 in loop!): [a_24kB, b_24kB] -> [eq_pk17]
  def(FN.EVAL_EQ,
    1, 'ROT', 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17, 'SWAP', ...pk24To17,
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 31. EVAL_SHIFT_T_13 (any L-bit cyclic +1 mod 2^L shift bijection T): [x_24LB, y_24LB] -> [t_24B]
  def(FN.EVAL_SHIFT_T_13,
    0, 1, 3, 'ROLL', 3, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17, 'SWAP', ...pk24To17,
      '2DUP', FN.MULE_PK, 'INVOKE',
      'DUP', 'DUP', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB',
      FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      5, 'ROLL', HFN.MULE_RAW, 'INVOKE',
      'TOALTSTACK',
      3, 'PICK', 3, 'ROLL', 2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
      FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'SUB', FN.P_PK, 'INVOKE', 'ADD',
      HFN.MULE_RAW, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE',
      'SWAP',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', 'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  );

  // 33. EVAL_W0_REC (Outer Non-ZK M0=19: OUTER_LOG_ROWS=13, OUTER_N_COLS=64, OUTER_N_NEXT=32 power-of-2!):
  //     Stack in:  [z_456B(5), r_zc_312B(4), r_sh_312B(3), gamma_col_24B(2), beta_sh_24B(1), eta_24B(0)]
  //     Stack out: [w0_0, w0_1, w0_2]
  {
    const sb = new StackBuilder(['z', 'rzc', 'rsh', 'gcol', 'bsh', 'eta']);
    const getZ = (i, name = null) => { sb.pick('z'); sb.op(1, name, i * 24, HFN.GET_PK17, 'INVOKE'); };

    // 1. col_w_gamma = prod_{b=0..5} (1 - z[13+b] + gp * z[13+b])
    sb.push(null, 1);
    sb.pick('gcol'); sb.op(1, null, ...pk24To17);
    for (let b = 0; b < OUTER_LOG_COLS; b++) {
      getZ(OUTER_LOG_ROWS + b);
      sb.op(3, b < OUTER_LOG_COLS - 1 ? 2 : 1,
        'DUP', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', FN.MULE_PK, 'INVOKE', 'SWAP',
        ...(b < OUTER_LOG_COLS - 1 ? ['DUP', FN.MULE_PK, 'INVOKE'] : ['DROP']),
      );
    }
    sb.renameTop(1, ['cwG']);

    // 2. col_w_beta = (1 - z[18]) * prod_{b=0..4} (1 - z[13+b] + bp * z[13+b]) (N_NEXT = 32 power-of-2!)
    getZ(OUTER_LOG_ROWS + OUTER_LOG_COLS - 1);
    sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
    sb.pick('bsh'); sb.op(1, null, ...pk24To17);
    for (let b = 0; b < OUTER_LOG_NEXT; b++) {
      getZ(OUTER_LOG_ROWS + b);
      sb.op(3, b < OUTER_LOG_NEXT - 1 ? 2 : 1,
        'DUP', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', FN.MULE_PK, 'INVOKE', 'SWAP',
        ...(b < OUTER_LOG_NEXT - 1 ? ['DUP', FN.MULE_PK, 'INVOKE'] : ['DROP']),
      );
    }
    sb.renameTop(1, ['cwB']);

    // 3. w0 = eq(r_zc, z[0..13]) * cwG + eta * eq(r_sh, z[0..13]) * cwB
    sb.pick('rzc'); sb.pick('z'); sb.op(1, null, OUTER_LOG_ROWS * 24, 'SPLIT', 'DROP');
    sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
    sb.roll('cwG'); sb.op(2, 't1', HFN.MULE_RAW, 'INVOKE');

    sb.pick('rsh'); sb.pick('z'); sb.op(1, null, OUTER_LOG_ROWS * 24, 'SPLIT', 'DROP');
    sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
    sb.roll('cwB'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('eta'); sb.op(1, null, ...pk24To17);
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.roll('t1'); sb.op(2, ['w0', 'w1', 'w2'], 'ADD', FN.CANON17, 'INVOKE', FN.UNPK_SK, 'INVOKE');

    sb.op(3, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    sb.dropTop(sb.frame.length);
    sb.emit('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0_REC, ...sb.finish());
  }

  // 34. EVAL_FINAL_MLE (works for ANY m_fin >= 3: 64 EFs = 1,536 B OR 32 EFs = 768 B; canonical < P checked!):
  //     [a_final_24*2^mB, alpha_fin_24mB] -> [v0, v1, v2]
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

/**
 * REC3-RV32IM-v1 INNER_CHAL_RV32 canonical validator:
 *   Stack in:  [innerChal_5069B]
 *   Stack out: [innerChal_5069B] (preserved intact!)
 * Verifies exact length 5,069 B:
 *   - First 4,952 B (619 u64le = 8 B + 206 * 24 B): every lane < P
 *   - Last    117 B (39 u24le): every index < 2^20 (top byte < 16)
 */
export function buildCheckInnerChalCanonOps() {
  return [
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY',
    'DUP', INNER_CHAL_F_BYTES, 'SPLIT', 'TOALTSTACK',         // alt: [q117] | [ic, f4952]
    8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', P, 'LESSTHAN', 'VERIFY', // first F < P; rem = 4944 B = 20*240 + 144
    'BEGIN',
      'SIZE', 240, 'GREATERTHAN', 'IF',
        240, 'SPLIT',
      'ELSE',
        new Uint8Array(0),
      'ENDIF',
      'SWAP',
      'BEGIN',
        24, 'SPLIT', 'SWAP',
        8, 'SPLIT', 8, 'SPLIT',
        B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'MAX',
        'SWAP', B0, 'CAT', 'BIN2NUM', 'MAX', P, 'LESSTHAN', 'VERIFY',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    'FROMALTSTACK',                                           // q117 (39 x 3 B)
    'BEGIN',
      3, 'SPLIT', 'SWAP', 2, 'SPLIT', 'NIP',
      B0, 'CAT', 'BIN2NUM', 16, 'LESSTHAN', 'VERIFY',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  ];
}
