// CashVM (BCH 2026) OP_DEFINE library for Recursive-WHIR (Outer Non-ZK M0=19, m_fin=6):
//   - Zero GKR-LogUp, Zero Libra masks, Zero B2 blinding selectors!
//   - SC_DEG2 (13-rd Shift SC + 13-rd WHIR Fold SC + 6-rd Final SC)
//   - SC_DEG8 (13-rd deg-8 Outer Zerocheck with COLSK + MUL_COL17_PK Horner & canonical < P checks)
//   - EVAL_EQ (any k >= 1, packed MULE_PK)
//   - EVAL_SHIFT_T_13 (full 13-bit cyclic +1 mod 8,192 shift bijection T in 17B packed MULE_PK)
//   - EVAL_W0_REC (Non-ZK M0=19 analytic weight: LOG_ROWS=13, N_COLS=64, N_NEXT=32 — > 4M op lighter!)
//   - EVAL_FINAL_MLE (64-EF = 1,536 B monomial MLE with canonical < P check on all 192 lanes)
//   - HORNER_BLOB_CANON (streaming 192B-chunked Horner + canonical < P check for 64 cols & 32 next cols)
//   - checkInnerChalCanon (Fix A: validates all 222 u64le elements of INNER_CHAL < P on IN 2)
//   - buildMockRecAirBody (pluggable EVAL_REC_AIR slot for IN 2; replaced by Agent B's outer_air.rs emitter!)
import {asm} from './asm.mjs';
import {P, LOG_COLS, LOG_NEXT, LOG_ROWS, INNER_CHAL_BYTES} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';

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
};

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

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

  // 39. HORNER_BLOB_CANON: [blob_192kB(3), A0(2), A1(1), A2(0)] -> [h_24B]
  //     Streaming 192B-chunked reverse Horner using HFN.UNP_PK_CANON (saves ~115k ops!)
  def(HFN.HORNER_BLOB_CANON,
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 192, 'SUB', 'SPLIT',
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

  // 26. SC_DEG2 (Packed pk17 inner loop — ZERO ADDE/SUBE/MULE, cuts ~0.75M ops & ~80 B!):
  //     [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(FN.SC_DEG2,
    ...pk17,                                                  // [thresh(4), rounds(3), stream(2), st(1), cl_pk(0)]
    new Uint8Array(0), 'TOALTSTACK',                          // alt: [chals]
    'BEGIN',
      2, 'ROLL', 48, 'SPLIT',                                 // [thresh(5), rounds(4), st(3), cl_pk(2), msg48(1), remStream(0)]
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',       // [thresh(5), rounds(4), cl_pk(3), msg48(2), remStream(1), st'(0)]
      5, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        6, 'PICK', FN.CHK_POW, 'INVOKE',
      'ENDIF',                                                // [thresh(5), rounds(4), cl_pk(3), msg48(2), remStream(1), st''(0)]
      FN.SQZ_EF, 'INVOKE',                                    // [thresh(8), rounds(7), cl_pk(6), msg48(5), remStream(4), st'''(3), r0(2), r1(1), r2(0)]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',            // chals ||= pk(r)
      ...pk17, 'TOALTSTACK',                                  // alt: [chals, r_pk] | [thresh(5), rounds(4), cl_pk(3), msg48(2), remStream(1), st'''(0)]
      'TOALTSTACK', 'TOALTSTACK',                             // alt: [chals, r_pk, st''', remStream] | [thresh(3), rounds(2), cl_pk(1), msg48(0)]
      24, 'SPLIT',
      HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',                     // [..., cl_pk(2), c2_pk(1), c0_24(0)]
      HFN.UNP_PK_CANON, 'INVOKE', 'SWAP',                     // [..., cl_pk(2), c0_pk(1), c2_pk(0)]
      // c1 = cl - 2*c0 - c2 + 3*P_PK (< 4*P -> safe for MULE_PK!)
      'ROT', 2, 'PICK', 'DUP', 'ADD', 'SUB', 'OVER', 'SUB',
      FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD',                     // [..., c0_pk(2), c2_pk(1), c1_raw(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [..., c0(5), c2(4), c1(3), remStream(2), st(1), r_pk(0)]
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',              // alt: [chals, remStream, st] | [..., c0(3), c2(2), c1(1), r_pk(0)]
      'ROT', 'OVER', FN.MULE_PK, 'INVOKE',                    // [..., c0(3), c1(2), r_pk(1), r*c2(0)]
      'ROT', 'ADD',                                           // [..., c0(2), r_pk(1), c1 + r*c2(0)] (< 5*P)
      FN.CANON17, 'INVOKE',                                   // (< P!)
      FN.MULE_PK, 'INVOKE',                                   // [..., c0(1), r*(c1 + r*c2)(0)] (< P)
      'ADD', FN.CANON17, 'INVOKE',                            // [thresh(2), rounds(1), cl_new(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',          // [thresh(4), rounds(3), remStream(2), st(1), cl_new(0)]
      3, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP',
    FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
  );

  // 29. SC_DEG8 (Packed cl_pk + HFN.UNP_PK_CANON — cuts ~350k ops & ~60 B!):
  //     [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(FN.SC_DEG8,
    ...pk17,                                                  // [rounds(3), stream(2), st(1), cl_pk(0)]
    new Uint8Array(0), 'TOALTSTACK',                          // alt: [r_blob]
    'BEGIN',
      2, 'ROLL', 192, 'SPLIT',                                // [rounds(4), st(3), cl_pk(2), msg192(1), remStream(0)]
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',       // [rounds(4), cl_pk(3), msg192(2), remStream(1), st'(0)]
      FN.SQZ_EF, 'INVOKE',                                    // [rounds(7), cl_pk(6), msg192(5), remStream(4), st''(3), r0, r1, r2]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',            // r_blob ||= pk(r)
      FN.COLSK, 'INVOKE',                                     // [rounds(7), cl_pk(6), msg192(5), remStream(4), st''(3), R0, R1, R2]
      5, 'ROLL', 24, 'SPLIT', 'SWAP',
      HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',               // alt: [r_blob, c0_pk] | [rounds(7), cl_pk(6), remStream(5), st''(4), R0..2, msg168(0)]
      0, 0, 'ROT',                                            // [..., R0(5), R1(4), R2(3), sum=0(2), acc=0(1), msg168(0)]
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        HFN.UNP_PK_CANON, 'INVOKE',
        'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',
        5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',                                                 // [rounds(8), cl_pk(7), remStream(6), st''(5), R0..2(4..2), sum(1), acc(0)]
      'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD', // sum + 2*c0 (< 9*P!)
      7, 'ROLL', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 9, 'MUL', 'ADD', FN.CANON17, 'INVOKE', // c1 = canon(cl - sum - 2*c0)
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

  // 31. EVAL_SHIFT_T_13: [x_312B, y_312B] -> [t_24B]
  //     Reuses xy = xi*yi across eq1, xi*(1-yi) = xi - xy, (1-xi)*yi = yi - xy -> 2 MULE_PK + 2 raw MUL/bit (-430k ops)!
  def(FN.EVAL_SHIFT_T_13,
    0, 1, 3, 'ROLL', 3, 'ROLL',                               // [nc=0(3), c=1(2), x(1), y(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                              // alt: [y_rem] | [nc(3), c(2), x(1), yi_24(0)]
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',                      // alt: [y_rem, x_rem] | [nc(3), c(2), yi_24(1), xi_24(0)]
      ...pk24To17, 'SWAP', ...pk24To17,                       // [nc(3), c(2), xi(1), yi(0)]
      '2DUP', FN.MULE_PK, 'INVOKE',                           // [nc(4), c(3), xi(2), yi(1), xy(0)]
      // eq1 = 2*xy - xi - yi + 2*P_PK + 1 (< 4*P); nc*eq1 raw (< 60*P^2) -> alt
      'DUP', 'DUP', 'ADD', 3, 'PICK', 'SUB', 2, 'PICK', 'SUB',
      FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      5, 'ROLL', 'MUL', 85, 'NUM2BIN', 51, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
      'TOALTSTACK',                                           // alt: [y_rem, x_rem, nc*eq1_raw] | [c(3), xi(2), yi(1), xy(0)]
      // c' = c * (xi - xy + P_PK) via MULE_PK -> alt
      3, 'PICK', 3, 'ROLL', 2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
      FN.MULE_PK, 'INVOKE', 'TOALTSTACK',                     // alt: [y_rem, x_rem, nc*eq1_raw, c'] | [c(2), yi(1), xy(0)]
      // nc' = canon(c * (yi - xy + P_PK) raw + nc*eq1_raw) (< 90*P^2!)
      'SUB', FN.P_PK, 'INVOKE', 'ADD',
      'MUL', 85, 'NUM2BIN', 51, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
      'FROMALTSTACK', 'SWAP', 'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE', // [c'(1), nc'(0)]
      'SWAP',
      'FROMALTSTACK', 'FROMALTSTACK',                         // [nc'(3), c'(2), x_rem(1), y_rem(0)]
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', 'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  );

  // 33. EVAL_W0_REC (Outer Non-ZK M0=19: LOG_ROWS=13, N_COLS=64, N_NEXT=32, ZERO Libra masks!):
  //     Stack in:  [z_456B(5), r_zc_312B(4), r_sh_312B(3), gamma_col_24B(2), beta_sh_24B(1), eta_24B(0)]
  //     Stack out: [w0_0, w0_1, w0_2]
  {
    const frame = ['z', 'rzc', 'rsh', 'gcol', 'bsh', 'eta'];
    const ops = [];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.lastIndexOf(name)) + extra;
    const pk = (name, extra = 0) => [dep(name, extra), 'PICK'];
    const getZ = (i, extra = 0) => [dep('z', extra), 'PICK', i * 24, HFN.GET_PK17, 'INVOKE'];
    const mul = [FN.MULE_PK, 'INVOKE'];
    const add = [HFN.ADD_PK, 'INVOKE'];
    const om = [HFN.ONE_M_PK, 'INVOKE'];

    // 1. col_w_gamma = prod_{b=0..5} (1 - z[13+b] + gp * z[13+b]) (raw 1 + gp*z - z + P_PK -> saves 12 CANON17!)
    ops.push(1, ...pk('gcol', 1), ...pk24To17);
    for (let b = 0; b < LOG_COLS; b++) {
      ops.push(
        ...getZ(LOG_ROWS + b, 2),
        'DUP', 2, 'PICK', ...mul, 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', ...mul, 'SWAP',
        ...(b < LOG_COLS - 1 ? ['DUP', ...mul] : ['DROP']),
      );
    }
    frame.push('cwG');

    // 2. col_w_beta = (1 - z[18]) * prod_{b=0..4} (1 - z[13+b] + bp * z[13+b]) (saves 10 CANON17!)
    ops.push(...getZ(LOG_ROWS + LOG_COLS - 1, 0), ...om, ...pk('bsh', 1), ...pk24To17);
    for (let b = 0; b < LOG_NEXT; b++) {
      ops.push(
        ...getZ(LOG_ROWS + b, 2),
        'DUP', 2, 'PICK', ...mul, 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', '1ADD',
        'ROT', ...mul, 'SWAP',
        ...(b < LOG_NEXT - 1 ? ['DUP', ...mul] : ['DROP']),
      );
    }
    frame.push('cwB');

    // 3. w0 = eq(r_zc, z[0..13]) * cwG + eta * eq(r_sh, z[0..13]) * cwB
    ops.push(
      ...pk('rzc', 0), ...pk('z', 1), LOG_ROWS * 24, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', ...pk('cwG', 1), ...mul,
      ...pk('rsh', 1), ...pk('z', 2), LOG_ROWS * 24, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', ...pk('cwB', 2), ...mul,
      ...pk('eta', 2), ...pk24To17, ...mul,
      ...add,
      FN.UNPK_SK, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    );
    const np = Math.floor(frame.length / 2);
    for (let i = 0; i < np; i++) ops.push('2DROP');
    if (frame.length % 2 === 1) ops.push('DROP');
    ops.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0_REC, ...ops);
  }

  // 34. EVAL_FINAL_MLE (m_fin = 6: 64 EFs = 1,536 B, alpha_fin = 144 B, canonical < P checked on all 192 lanes!):
  //     [a_final_1536B, alpha_fin_144B] -> [v0, v1, v2]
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
 * Fix A INNER_CHAL canonical validator:
 *   Stack in:  [innerChal_2808B]
 *   Stack out: [innerChal_2808B] (preserved intact!)
 * Verifies exact length 2,808 B (351 u64le = 117 x 24 B = 9 x 312 B) and < P on ALL 351 elements via chunked FN.UNP_EF!
 */
export function buildCheckInnerChalCanonOps() {
  // 2,808 = 9 x 312 B (every 312 B = 13 x 24 B!): inline 3-word MAX < P (zero UNP_F invokes -> -150k ops!)
  return [
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY',
    'DUP',
    'BEGIN',
      312, 'SPLIT', 'SWAP',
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
  ];
}

/**
 * Pluggable EVAL_REC_AIR stub (`buildMockRecAirBody`) for IN 2 (CODE_AIR), matching `mockRecAirJS()` bit-for-bit!
 *
 * Agent B replaces ONLY this function (passed via `buildProgram(cfg, {evalRecAirBuilder})`) with the exact
 * 4-ary DM-GL20 + Inner WHIR recursive AIR evaluator once `outer_air.rs` is finalized.
 *
 * Contract (FIXED INTERFACE):
 *   Stack in:  [r_zc(312B)(7), col(1536B)(6), next(768B)(5), prog320(320B)(4),
 *               stateIn(32B)(3), stateOut(32B)(2), innerChal(1776B)(1), alphaAir(24B)(0)]
 *   Stack out: [air_v_24B]
 *
 * Optional stress-test parameters (`stressOps`, `stressPadBytes`) let us simulate a realistic ~5.2 KB / ~5.0M op
 * recursive AIR payload on IN 2 to verify patched op-cost & byte budgets BEFORE Agent B finishes!
 */
export function buildMockRecAirBody({stressWorkIters = 0, stressPadBytes = 0} = {}) {
  const frame = ['rzc', 'col', 'nxt', 'prog', 'stin', 'stout', 'ichal', 'al'];
  const ops = [];
  const dep = (name, extra = 0) => (frame.length - 1 - frame.lastIndexOf(name)) + extra;
  const pk = (name, extra = 0) => [dep(name, extra), 'PICK'];

  // Hoist COLSK(alphaAir) = [A0, A1, A2] onto frame for fast MUL_COL17_PK Horner folding!
  ops.push(...pk('al', 0), HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  frame.push('A0', 'A1', 'A2');

  // Helper: forward-fold a 24*n B EF blob (multiple of 192 B) in 4-EF groups (96 B = 4 EFs):
  //   s = s * alpha + (v0 + 2*v1 + 4*v2 + 8*v3)
  // Stack in:  [s_pk(1), blob(0)] -> [s_pk'(0)]
  const foldEfBlob192 = [
    'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 192, 'SPLIT', 'TOALTSTACK',
      'BEGIN',
        96, 'SPLIT', 'TOALTSTACK',
        24, 'SPLIT', 'SWAP', ...pk24To17, 'SWAP',
        24, 'SPLIT', 'SWAP', ...pk24To17, 1, 'LSHIFTNUM', 'ROT', 'ADD', 'SWAP',
        24, 'SPLIT', 'SWAP', ...pk24To17, 2, 'LSHIFTNUM', 'ROT', 'ADD', 'SWAP',
        ...pk24To17, 3, 'LSHIFTNUM', 'ADD', 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
  ];

  // Helper: forward-fold a 16*k B u64le blob (2 words/iter) in base field F_p: [a0(2), sb(1), blob(0)] -> [a0(1), sb'(0)]
  const foldU64Base16 = [
    'BEGIN',
      16, 'SPLIT', 'TOALTSTACK',
      8, 'SPLIT', 'SWAP',
      B0, 'CAT', 'BIN2NUM', 'ROT',
      3, 'PICK', 'MUL', 'ADD', P, 'MOD',
      'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',
      2, 'PICK', 'MUL', 'ADD', P, 'MOD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  ];

  // Helper: forward-fold a 2*k B u16le blob in base field F_p: [a0(2), sb(1), blob(0)] -> [a0(1), sb'(0)]
  const foldU16Base = [
    'BEGIN',
      2, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'SWAP',
      2, 'PICK', 'MUL', 'ADD', P, 'MOD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  ];

  // 1. Compute binding scalar S: fold col & nxt in EF, fold stateIn/stateOut/prog320/innerChal in F_p, combine!
  ops.push(1); // s = 1 (extra = 1 above frame!)
  ops.push(...pk('col', 1), ...foldEfBlob192);
  ops.push(...pk('nxt', 1), ...foldEfBlob192);
  // s = MUL_COL17_PK(A0, A1, A2, s)
  ops.push(3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
  // Base-field fold: [a0, sb=1]
  ops.push(...pk('al', 1), 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 1); // [s*al(2), a0(1), sb(0)] (extra = 3!)
  ops.push(...pk('stin', 3), ...foldU64Base16);
  ops.push(...pk('stout', 3), ...foldU64Base16);
  ops.push(...pk('prog', 3), 64, 'SPLIT', 'TOALTSTACK', ...foldU16Base);
  ops.push('FROMALTSTACK', 128, 'SPLIT', 'TOALTSTACK', ...foldU64Base16);
  ops.push('FROMALTSTACK', ...foldU64Base16);
  // innerChal (1,776 B = 896 + 880 = (448 + 448) + (448 + 432), all multiples of 16 B!)
  ops.push(
    ...pk('ichal', 3), 896, 'SPLIT', 448, 'SPLIT', 'TOALTSTACK', 'TOALTSTACK',
    448, 'SPLIT', 'TOALTSTACK',
    ...foldU64Base16,
    'FROMALTSTACK', ...foldU64Base16,
    'FROMALTSTACK', ...foldU64Base16,
    'FROMALTSTACK', ...foldU64Base16,
    'NIP', 'ADD', FN.CANON17, 'INVOKE',
  );
  frame.push('S');

  // 2. Compute boolPoly = sum_{j=0..12} alpha^(12 - j) * (r[j]*(1-r[j]))^3 * (r[j] + 2) via Horner + COLSK(alpha)!
  ops.push(
    0,                                                        // bp = 0 (extra = 1 above frame!)
    ...pk('rzc', 1),                                          // r_rem (312 B) (extra = 2)
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                              // alt: [r_rem] | [..., A0(4), A1(3), A2(2), bp(1), rj_24B(0)]
      ...pk24To17,                                            // [bp(1), rj(0)]
      'DUP', HFN.ONE_M_PK, 'INVOKE',                          // [bp(2), rj(1), 1-rj(0)]
      1, 'PICK', FN.MULE_PK, 'INVOKE',                        // [bp(2), rj(1), b(0)]
      'DUP', 'DUP', FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE', // [bp(2), rj(1), b^3(0)]
      'SWAP', 2, 'ADD', FN.CANON17, 'INVOKE',                 // [bp(2), b^3(1), rj+2(0)]
      FN.MULE_PK, 'INVOKE', 'TOALTSTACK',                     // alt: [r_rem, term] | [..., A0(3), A1(2), A2(1), bp(0)]
      ...pk('A0', 1), ...pk('A1', 2), ...pk('A2', 3), 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',                                  // [bp'(0)]
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE',                             // [bp]
  );
  frame.push('bp');

  // 3. chk0 = col[0] - stateIn[0], chk1 = col[32] - stateOut[0], chk2 = (col[0] - next[0])^7
  ops.push(
    ...pk('S', 0), ...pk('bp', 1), FN.MULE_PK, 'INVOKE',      // [S*bp]
    // + chk0 = col[0] - stateIn[0]
    ...pk('col', 1), 0, HFN.GET_PK17, 'INVOKE',
    ...pk('stin', 2), 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    HFN.SUB_PK, 'INVOKE', HFN.ADD_PK, 'INVOKE',
    // + alpha * (col[32] - stateOut[0])
    ...pk('col', 1), 32 * 24, HFN.GET_PK17, 'INVOKE',
    ...pk('stout', 2), 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    HFN.SUB_PK, 'INVOKE',
    ...pk('al', 2), ...pk24To17, FN.MULE_PK, 'INVOKE',
    HFN.ADD_PK, 'INVOKE',
    // + alpha^2 * (col[0] - next[0])^7
    ...pk('col', 1), 0, HFN.GET_PK17, 'INVOKE',
    ...pk('nxt', 2), 0, HFN.GET_PK17, 'INVOKE',
    HFN.SUB_PK, 'INVOKE',                                     // d
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [d, d^2]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [d, d^2, d^4]
    FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE',               // [d^7]
    ...pk('al', 2), ...pk24To17, 'DUP', FN.MULE_PK, 'INVOKE', // [d^7, alpha^2]
    FN.MULE_PK, 'INVOKE',
    HFN.ADD_PK, 'INVOKE',
  );

  // Optional stress-test simulation of realistic ~5.2 KB / ~5.0M op recursive AIR budget on IN 2:
  if (stressWorkIters > 0) {
    // Runs `stressWorkIters` real MULE_PK ops in a loop (preserving TOS unchanged!) to benchmark exact IN 2 op-cost headroom.
    ops.push(
      'TOALTSTACK',
      ...pk('al', 0), ...pk24To17, stressWorkIters,
      'BEGIN',
        'SWAP', 'DUP', FN.MULE_PK, 'INVOKE', 'SWAP',
        '1SUB', 'DUP', 'NOT',
      'UNTIL',
      '2DROP',
      'FROMALTSTACK',
    );
  }
  if (stressPadBytes > 0) {
    // Verified pinned bytecode block (hashed inside hAir -> 0 B malleability!) simulating ~5.2 KB blob2 size
    ops.push(new Uint8Array(stressPadBytes), 'DROP');
  }

  // Pack result to 24B, clean frame, return [air_v_24B]
  ops.push(HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
  const np = Math.floor(frame.length / 2);
  for (let i = 0; i < np; i++) ops.push('2DROP');
  if (frame.length % 2 === 1) ops.push('DROP');
  ops.push('FROMALTSTACK');

  return asm(...ops);
}
