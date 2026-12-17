// CashVM (BCH 2026) OP_DEFINE library for M2-BLAKE3 HEAD, CODE, and GKR-LogUp verification:
//   - SC_DEG2 (13-rd Shift SC + 12-rd WHIR Fold SC + 7-rd Final SC)
//   - SC_DEG3_STEP & GKR_LAYER_FULL (1-phase d=15 GKR-LogUp with canonical < P checks!)
//   - SC_DEG6 (13-rd deg-6 Batched AIR + GKR-Leaf Zerocheck)
//   - EVAL_EQ (any k >= 1), EVAL_SHIFT_T_M2 (cyclic +1 mod 8 on bits 0..2)
//   - EVAL_M2_AIR_AND_LEAF (ALL 38 BLAKE3 AIR constraints + ALL 16 LogUp slots / 4 GKR leaf groups!)
//   - EVAL_W0_M2 (M0=19 analytic weight + B1/B3 Libra masks on z[12..19])
//   - EVAL_FINAL_MLE (128-coeff monomial MLE with canonical < P check)
import {asm} from './asm.mjs';
import {P, BLAKE3_IV, G_INDICES, MSG_SCHED, u32le} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const HFN = {
  UNPF_FAST: 35,
  GET_PK17: 36,
  UNP_PK_CANON: 37,
  UNP_FWD_PK: 38,
  HORNER_PK: 39,
  RECON_NIB8: 40,
  COMBINE4_PK: 44,
  SUB_PK: 45,
  ADD_PK: 46,
  ONE_M_PK: 47,
  EQ3_PK: 48,
  ENC4_PK: 49, // EVAL_EQ_POW_EF: [u_24B, z_blob_24mB] -> [eq0, eq1, eq2]
  PK17_TO_24: 51,
};

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

export function buildM2CoreOpsDefs() {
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

  // 39. HORNER_PK: [v_{n-1}, ..., v_0, n, A0, A1, A2] -> [h0, h1, h2] (n >= 2)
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

  // 40. RECON_NIB8: [blob, start_byte_off] -> [sum_{j=0}^7 16^j * ef_j] (canonical packed 17B EF)
  def(HFN.RECON_NIB8,
    'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',
    'SIZE', 24, 'SUB', 'SPLIT', ...pk24To17,
    'BEGIN',
      'SWAP', 'SIZE', 24, 'SUB', 'SPLIT', ...pk24To17,
      'ROT', 4, 'LSHIFTNUM', 'ADD',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'NIP', FN.CANON17, 'INVOKE',
  );

  // 44. COMBINE4_PK: [n0(7), n1(6), n2(5), n3(4), d0(3), d1(2), d2(1), d3(0)] -> [P_pk, Q_pk]
  def(HFN.COMBINE4_PK,
    // d01 = d0*d1, d23 = d2*d3
    3, 'PICK', 3, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', // alt: [d01]
    1, 'PICK', 1, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', // alt: [d01, d23]
    // p23 = n2*d3 + n3*d2
    5, 'ROLL', 'SWAP', FN.MULE_PK, 'INVOKE',                  // [n0(6), n1(5), n3(4), d0(3), d1(2), d2(1), n2*d3(0)]
    'SWAP', 4, 'ROLL', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK', // alt: [d01, d23, p23]
    // [n0(3), n1(2), d0(1), d1(0)] -> p01 = n0*d1 + n1*d0
    3, 'ROLL', 'SWAP', FN.MULE_PK, 'INVOKE',                  // [n1(2), d0(1), n0*d1(0)]
    'ROT', 'ROT', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', // [p01]
    // P = p01*d23 + p23*d01; Q = d01*d23
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [p01(3), p23(2), d23(1), d01(0)]
    '2DUP', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',               // alt: [Q] | [p01(3), p23(2), d23(1), d01(0)]
    'ROT', FN.MULE_PK, 'INVOKE',                              // [p01(2), d23(1), p23*d01(0)]
    'ROT', 'ROT', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', // [P]
    'FROMALTSTACK',                                           // [P, Q]
  );

  // 48. EQ3_PK: [x0_pk, x1_pk, x2_pk] -> [eq0_pk..eq7_pk] (eq7 on top!)
  //     Uses EXPAND_EQ-style 3-step tensor product on 3 packed 17B EFs.
  def(HFN.EQ3_PK,
    'TOALTSTACK',                                             // alt: [x2] | [x0, x1]
    'OVER', HFN.ONE_M_PK, 'INVOKE',                           // [x0, x1, o0]
    'OVER', HFN.ONE_M_PK, 'INVOKE',                           // [x0, x1, o0, o1]
    '2DUP', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',               // alt: [x2, e00]
    3, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // alt: [x2, e00, e10]
    'DROP',                                                   // [x0, x1, o0]
    'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',               // alt: [x2, e00, e10, e01]
    FN.MULE_PK, 'INVOKE',                                     // [e11]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [e11(4), e01(3), e10(2), e00(1), x2(0)]
    'DUP', HFN.ONE_M_PK, 'INVOKE',                            // [e11(5), e01(4), e10(3), e00(2), x2(1), o2(0)]
    2, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // eq0 = e00*o2
    3, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // eq1 = e10*o2
    4, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // eq2 = e01*o2
    5, 'PICK', 'SWAP', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // eq3 = e11*o2 | [e11(4), e01(3), e10(2), e00(1), x2(0)]
    'SWAP', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',       // eq4 = e00*x2
    'SWAP', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',       // eq5 = e10*x2
    'SWAP', 'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',       // eq6 = e01*x2
    FN.MULE_PK, 'INVOKE',                                     // eq7 = e11*x2
    // alt (top->bot): [eq6, eq5, eq4, eq3, eq2, eq1, eq0] -> pop in order so [eq0..eq7] with eq7 on top!
    'TOALTSTACK',
    // reverse 8 items? Wait: alt has eq7 on top! Popping 8 times gives [eq7..eq0] (eq0 on top).
    // Let's keep eq0 on top? No, let's check: easier to push eq7..eq0 to alt so pop gives [eq0..eq7] (eq7 on top)
    // OR return [eq7..eq0] (eq0 on top)! Let's return [eq7(7), eq6(6), ..., eq1(1), eq0(0)] — eq0 on TOP!
    // Wait: alt currently has (top->bot): [eq7, eq6, eq5, eq4, eq3, eq2, eq1, eq0].
    // Popping 8 times puts eq7 at depth 7, eq0 at depth 0 (TOS)! That's super clean: `k PICK` gives `eq[k]`!!
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 49. EVAL_EQ_POW_EF (stored at HFN.ENC4_PK): [u_24B, z_blob_24mB] -> [eq0, eq1, eq2]
  //     Evaluates eq(pow_m(u_ef), z) in 17B-slot packed MULE_PK (no CANON17 per step!).
  def(HFN.ENC4_PK,
    'SWAP', ...pk24To17, 'SWAP',                              // [u_pk(1), z_blob(0)]
    1, 'ROT', 'ROT',                                          // [acc_pk=1(2), u_pk(1), z_blob(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                              // alt: [z_rem] | [acc(2), u(1), zb_24B(0)]
      ...pk24To17,                                            // [acc(2), u(1), z_pk(0)]
      'OVER', 'DUP', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',      // alt: [z_rem, u^2]
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD', // [acc(1), term(0)]
      FN.MULE_PK, 'INVOKE',                                   // [acc'(0)]
      'FROMALTSTACK', 'FROMALTSTACK',                         // [acc'(2), u'(1), z_rem(0)]
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP', FN.UNPK_SK, 'INVOKE',                            // [eq0, eq1, eq2]
  );

  // 26. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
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

  // 27. SC_DEG3_STEP (zero COLSK, zero MUL_COL17_PK, zero CANON17 inside loop; canonical < P checked on c0, c2, c3!):
  //     [chunk(72kB), st(32B), claim_pk(<2*P)] -> [chunk', st', claim'_pk(<2*P), r_24B]
  def(FN.SC_DEG3_STEP,
    2, 'ROLL', 72, 'SPLIT',                                   // [st(3), cl(2), g72(1), chunk'(0)]
    'TOALTSTACK',                                             // alt: [chunk']
    'ROT', 'OVER', FN.OBS, 'INVOKE',                          // [cl(2), g72(1), st'(0)]
    FN.SQZ_EF, 'INVOKE',                                      // [cl(5), g72(4), st'(3), r0(2), r1(1), r2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [chunk', r24]
    ...pk17,                                                  // [cl(3), g72(2), st'(1), r_pk(0)]
    'SWAP', 'TOALTSTACK',                                     // alt: [chunk', r24, st'] | [cl(2), g72(1), r_pk(0)]
    'SWAP', 24, 'SPLIT', 24, 'SPLIT',                         // [cl(4), r_pk(3), c0B(2), c2B(1), c3B(0)]
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',                 // c3 -> alt
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',                 // c2 -> alt
    HFN.UNP_PK_CANON, 'INVOKE',                               // c0 on stack
    'FROMALTSTACK', 'FROMALTSTACK',                           // [cl(4), r_pk(3), c0(2), c2(1), c3(0)]
    // c1 = cl + 4*P_PK - 2*c0 - c2 - c3 (lanes in [4, 6*P-2], no CANON17 needed!)
    4, 'ROLL', FN.P_PK, 'INVOKE', 2, 'LSHIFTNUM', 'ADD',
    3, 'PICK', 'DUP', 'ADD', 'SUB',
    2, 'PICK', 'SUB',
    1, 'PICK', 'SUB', 'TOALTSTACK',                           // alt: [..., c1] | [r_pk(3), c0(2), c2(1), c3(0)]
    // Horner via MULE_PK: t1 = c3*r + c2 (<2*P), t2 = t1*r + c1 (<7*P), cl' = t2*r + c0 (<2*P)
    3, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',                   // [r_pk(2), c0(1), t1(0)]
    2, 'PICK', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',   // [r_pk(2), c0(1), t2(0)]
    'ROT', 'DUP', 'TOALTSTACK', FN.MULE_PK, 'INVOKE', 'ADD',  // alt: [chunk', r24, st', r_pk] | [cl'(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [cl'(4), r_pk(3), st'(2), r24(1), chunk'(0)]
    2, 'ROLL', 4, 'ROLL', 3, 'ROLL', 4, 'ROLL',               // [chunk'(4), st'(3), cl'(2), r24(1), r_pk(0)]
  );

  // 28. GKR_LAYER_FULL (fused eq(r_cur, r_tail) inside loop + 2-MULE linear interp!):
  //     Stack in:  [layer_blob(72k+96B), st(32B), claim_pk(17B), mu_pk(17B), r_cur(24kB), want_next_mu(0|1)]
  //     Stack out: [st', out1_pk(claim' or P'), out2_pk(mu' or Q'), r_next(24*(k+1)B)]
  def(FN.GKR_LAYER_FULL,
    // Stack: [layer(5), st(4), cl(3), mu(2), r_cur(1), want_mu(0)]
    'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP',               // alt: [want_mu, mu] | [layer(3), st(2), r_cur(1), cl(0)]
    3, 'ROLL', 'SIZE', 96, 'SUB', 'SPLIT',                    // [st(4), r_cur(3), cl(2), sc(1), bnd96(0)]
    'TOALTSTACK',                                             // alt: [want_mu, mu, bnd96] | [st(3), r_cur(2), cl(1), sc(0)]
    'ROT', 'TOALTSTACK',                                      // alt: [want_mu, mu, bnd96, r_cur] | [st(2), cl(1), sc(0)]
    'ROT', 'ROT',                                             // [sc(2), st(1), cl(0)]
    1, 'TOALTSTACK',                                          // alt: [want_mu, mu, bnd96, r_cur, eq_acc=1]
    new Uint8Array(0), 'TOALTSTACK',                          // alt: [want_mu, mu, bnd96, r_cur, eq_acc=1, r_tail=""]
    'BEGIN',
      FN.SC_DEG3_STEP, 'INVOKE',                              // [sc'(4), st'(3), cl'(2), r24(1), r_pk(0)]
      'SWAP', 'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',    // alt: [..., r_cur, eq_acc, r_tail'] | [sc'(3), st'(2), cl'(1), r_pk(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [..., r_pk(3), r_tail'(2), eq_acc(1), r_cur(0)]
      24, 'SPLIT', 'TOALTSTACK',                              // alt: [..., r_cur'] | [..., r_pk(3), r_tail'(2), eq_acc(1), rc24(0)]
      ...pk24To17,                                            // [..., r_pk(3), r_tail'(2), eq_acc(1), rc_pk(0)]
      3, 'ROLL',                                              // [..., r_tail'(3), eq_acc(2), rc_pk(1), r_pk(0)]
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD', // [..., r_tail'(2), eq_acc(1), term(0)]
      FN.MULE_PK, 'INVOKE',                                   // [..., r_tail'(1), eq_acc'(0)]
      'TOALTSTACK', 'TOALTSTACK',                             // alt: [want_mu, mu, bnd96, r_cur', eq_acc', r_tail']
      2, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'ROT', 'DROP',                                            // [st'(1), cl'(0)]
    // Pop r_tail, eq_acc, empty r_cur, bnd96, mu
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
    // Stack: [st'(5), cl'(4), r_tail(3), eq_v(2), bnd96(1), mu(0)]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [want_mu, r_tail] | [st'(4), cl'(3), eq_v(2), bnd96(1), mu(0)]
    4, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE', 'TOALTSTACK',     // alt: [want_mu, r_tail, st''] | [cl'(3), eq_v(2), bnd96(1), mu(0)]
    'SWAP', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',            // [cl'(6), eq_v(5), mu(4), pLB(3), qLB(2), pRB(1), qRB(0)]
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',                 // qR
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',                 // pR
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',                 // qL
    HFN.UNP_PK_CANON, 'INVOKE',                               // pL
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [cl'(6), eq_v(5), mu(4), pL(3), qL(2), pR(1), qR(0)]
    // Check canon(cl') == eq_v * (pL*qR + pR*qL + mu * qL*qR) (sum < 3*P, no CANON17 needed before MULE_PK!)
    3, 'PICK', 1, 'PICK', FN.MULE_PK, 'INVOKE',               // pL*qR
    2, 'PICK', 4, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',        // + pR*qL
    3, 'PICK', 2, 'PICK', FN.MULE_PK, 'INVOKE',               // qL*qR
    6, 'ROLL', FN.MULE_PK, 'INVOKE', 'ADD',                   // sum (< 3*P!)
    5, 'ROLL', FN.MULE_PK, 'INVOKE',                          // eq_v * sum (canonical!)
    5, 'ROLL', FN.CANON17, 'INVOKE', 'NUMEQUALVERIFY',        // [pL(3), qL(2), pR(1), qR(0)]
    // Squeeze alpha_k from st'', prepend alpha_24B to r_tail -> r_next
    'FROMALTSTACK',                                           // st''
    FN.SQZ_EF, 'INVOKE',                                      // [pL..qR, st3(3), a0(2), a1(1), a2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',      // alpha_24B
    'FROMALTSTACK', 'CAT',                                    // r_next = alpha_24B || r_tail
    4, 'ROLL', 'TOALTSTACK',                                  // alt: [want_mu, st3] | [pL..qR, a0, a1, a2, r_next]
    'TOALTSTACK',                                             // alt: [want_mu, st3, r_next] | [pL(6), qL(5), pR(4), qR(3), a0(2), a1(1), a2(0)]
    ...pk17,                                                  // [pL(4), qL(3), pR(2), qR(1), ak(0)]
    // Q_next = canon(qL + ak*(qR - qL + P_PK)), P_next = canon(pL + ak*(pR - pL + P_PK)) (2 MULE_PKs instead of 4!)
    'SWAP', 3, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 'ADD',       // [pL(4), qL(3), pR(2), ak(1), qR-qL+P(0)]
    'OVER', FN.MULE_PK, 'INVOKE', 3, 'ROLL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK', // alt: [..., Q_next] | [pL(2), pR(1), ak(0)]
    'SWAP', 2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 'ADD',       // [pL(2), ak(1), pR-pL+P(0)]
    FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',        // [P_next]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [P_next(4), Q_next(3), r_next(2), st3(1), want_mu(0)]
    'IF',
      // Squeeze mu_next from st3, compute next_claim = P_next + mu_next * Q_next
      FN.SQZ_EF, 'INVOKE', ...pk17,                           // [P_next(4), Q_next(3), r_next(2), st4(1), mu_next(0)]
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',             // alt: [st4, r_next] | [P_next(2), Q_next(1), mu_next(0)]
      'DUP', 'TOALTSTACK',                                    // alt: [st4, r_next, mu_next]
      FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',      // [next_claim]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [next_claim(3), mu_next(2), r_next(1), st4(0)]
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                        // [st4, next_claim, mu_next, r_next]
    'ELSE',
      // Return [st3, P_next, Q_next, r_next]
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                        // [st3, P_next, Q_next, r_next]
    'ENDIF',
  );

  // 29. SC_DEG6 (17B-slot COLSK + MUL_COL17_PK Horner, canonical < P checked on all 6 EFs/round!):
  //     [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(FN.SC_DEG6,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      4, 'ROLL', 144, 'SPLIT',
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

  // 30. EVAL_EQ (handles ANY k >= 1, packed MULE_PK, zero CANON17 in loop!): [a_24kB, b_24kB] -> [eq_pk17]
  def(FN.EVAL_EQ,
    1, 'ROT', 'ROT',                                          // [acc_pk=1(2), a(1), b(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17, 'SWAP', ...pk24To17,                       // [acc(2), b_pk(1), a_pk(0)]
      '2DUP', FN.MULE_PK, 'INVOKE', 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', '1ADD',
      FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',                                                  // [eq_pk17]
  );

  // 31. EVAL_SHIFT_T_M2: [x_312B, y_312B] -> [t0, t1, t2]
  //     T(x, y) = (sum_{k=0}^7 eq3(x[0..3])[k] * eq3(y[0..3])[(k+1)&7]) * eq(x[3..13], y[3..13])
  def(FN.EVAL_SHIFT_T_M2,
    72, 'SPLIT', 'TOALTSTACK', 'SWAP', 72, 'SPLIT', 'TOALTSTACK', 'SWAP', // [x_lo(1), y_lo(0)] | alt: [y_hi, x_hi]
    'FROMALTSTACK', 'FROMALTSTACK', FN.EVAL_EQ, 'INVOKE', 'TOALTSTACK', // alt: [eq_hi_pk]
    // Unpack x_lo -> ex[7..0] (ex0 on top)
    'SWAP', 24, 'SPLIT', 24, 'SPLIT', ...pk24To17, 'TOALTSTACK', ...pk24To17, 'TOALTSTACK', ...pk24To17,
    'FROMALTSTACK', 'FROMALTSTACK', HFN.EQ3_PK, 'INVOKE',     // [y_lo(8), ex7(7)..ex0(0)]
    8, 'ROLL', 24, 'SPLIT', 24, 'SPLIT', ...pk24To17, 'TOALTSTACK', ...pk24To17, 'TOALTSTACK', ...pk24To17,
    'FROMALTSTACK', 'FROMALTSTACK', HFN.EQ3_PK, 'INVOKE',     // [ex7(15)..ex0(8), ey7(7)..ey0(0)]
    // sum_{k=0}^7 ex[k] * ey[(k+1)&7]:
    // Stack depths: ex[k] is at 8 + k, ey[j] is at j!
    // Accumulate on top (shifts depths by +1 after first term)
    8, 'PICK', 1 + 1, 'PICK', FN.MULE_PK, 'INVOKE',           // k=0: ex0*ey1
    ...[1, 2, 3, 4, 5, 6, 7].flatMap((k) => [
      8 + k + 1, 'PICK', ((k + 1) & 7) + 2, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD',
    ]),
    FN.CANON17, 'INVOKE',
    'FROMALTSTACK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
    ...Array.from({length: 8}, () => '2DROP'),
    'FROMALTSTACK', FN.UNPK_SK, 'INVOKE',
  );

  // 33. EVAL_W0_M2 (M0 = 19, 32 cols, 4 next cols, 79+27 Libra EFs in z[12..19]!):
  //     Stack in:  [z_456B, r_zc_312B, r_sh_312B, gamma_col_24B, beta_sh_24B, eta_24B]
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

    // 1. col_w_gamma = prod_{b=0}^4 (1 - z_{14+b} + gp * z_{14+b})
    ops.push(1, ...pk('gcol', 1), ...pk24To17); // [acc(1), gp(0)]
    for (let b = 0; b < 5; b++) {
      ops.push(
        ...getZ(14 + b, 2),                                   // [acc(2), gp(1), zb(0)]
        'DUP', ...om, 'SWAP', 2, 'PICK', ...mul, ...add,      // [acc(2), gp(1), term(0)]
        'ROT', ...mul, 'SWAP',                                // [acc'(1), gp(0)]
        ...(b < 4 ? ['DUP', ...mul] : ['DROP']),
      );
    }
    frame.push('cwG');

    // 2. col_w_beta = (1-z16)(1-z17)(1-z18) * (1 - z14 + bsh*z14) * (1 - z15 + bsh^2*z15)
    ops.push(
      ...getZ(16, 0), ...om, ...getZ(17, 1), ...om, ...mul, ...getZ(18, 1), ...om, ...mul,
      ...pk('bsh', 1), ...pk24To17,                           // [p16_18(1), b1(0)]
      ...getZ(14, 2), 'DUP', ...om, 'SWAP', 2, 'PICK', ...mul, ...add,
      'ROT', ...mul, 'SWAP',                                  // [acc(1), b1(0)]
      'DUP', ...mul,                                          // [acc(1), b2(0)]
      ...getZ(15, 2), 'DUP', ...om, 'SWAP', 'ROT', ...mul, ...add,
      ...mul,
    );
    frame.push('cwB');

    // 3. wit_part = (1 - z0) * (eq(r_zc, z[1..14]) * cwG + eta * eq(r_sh, z[1..14]) * cwB)
    ops.push(
      ...pk('rzc', 0), ...pk('z', 1), 24, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', ...pk('cwG', 1), ...mul,
      ...pk('rsh', 1), ...pk('z', 2), 24, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
      FN.EVAL_EQ, 'INVOKE', ...pk('cwB', 2), ...mul,
      ...pk('eta', 2), ...pk24To17, ...mul,
      ...add,
      ...getZ(0, 1), ...om, ...mul,
    );
    frame.push('wit');

    // 4. EXPAND_EQ on z[12..19] (7 EFs = 168 B at byte offset 288) -> pushes 128 packed EFs: eq7[0] (bot) .. eq7[127] (top)!
    ops.push(...pk('z', 0), 288, 'SPLIT', 'NIP', FN.EXPAND_EQ, 'INVOKE');
    // Drop eq7[123..127] (5 items) -> top is eq7[122]!
    ops.push('2DROP', '2DROP', 'DROP');
    // Consume eq7[97..122] (26 items = 13 x 2, in reverse i = 12 down to 0) computing sum_sh AND dot_sh!
    // Stack above frame: [eq7[0]..eq7[122]] (123 items!)
    // Push [sum_sh=0, dot_sh=0, rsh_blob(312B)] on top -> rsh depth is dep('rsh', 123 + 2)!
    ops.push(
      0, 0, ...pk('rsh', 123 + 2),
      'BEGIN',
        // Stack: [..., eq_{96+2i+1}(4), eq_{96+2i+2}(3), sum_sh(2), dot_sh(1), rsh_rem(0)]
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',     // alt: [rsh_rem'] | [..., e1(4), e2(3), sum(2), dot(1), ri_24B(0)]
        'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',            // alt: [rsh_rem', sum, dot] | [..., e1(2), e2(1), ri_24B(0)]
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',          // [..., e1(4), e2(3), R0(2), R1(1), R2(0)]
        // sum += e1 + e2
        4, 'PICK', 4, 'PICK', 'ADD', 'FROMALTSTACK', 'FROMALTSTACK', // [..., e1, e2, R0, R1, R2, e1+e2, dot, sum]
        'ROT', 'ADD', 'TOALTSTACK', 'TOALTSTACK',             // alt: [rsh_rem', sum', dot] | [..., e1(4), e2(3), R0(2), R1(1), R2(0)]
        // dot += ri * (e1 + ri * e2)
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', // [..., e1(3), R0(2), R1(1), R2(0), e2*ri(0?)]
        4, 'ROLL', 'ADD',                                     // [R0(3), R1(2), R2(1), e1 + e2*ri(0)]
        FN.MUL_COL17_PK, 'INVOKE',                            // [ri*(e1 + e2*ri)]
        'FROMALTSTACK', 'ADD',                                // [dot']
        'FROMALTSTACK', 'SWAP', 'FROMALTSTACK',               // [sum', dot', rsh_rem']
        'SIZE', 'NOT',
      'UNTIL',
      'DROP',                                                 // [eq7[0]..eq7[96], sum_sh, dot_sh]
      FN.CANON17, 'INVOKE', 'TOALTSTACK',                     // alt: [dot_sh]
      FN.CANON17, 'INVOKE', 'TOALTSTACK',                     // alt: [dot_sh, sum_sh]
      'TOALTSTACK',                                           // alt: [dot_sh, sum_sh, eq96]
    );
    // Drop eq7[79..95] (17 items = 8 x 2DROP + DROP) -> top is eq7[78]! (79 items above frame: eq7[0..78])
    ops.push(...Array.from({length: 8}, () => '2DROP'), 'DROP');
    // Consume eq7[1..78] (78 items = 13 x 6, in reverse i = 12 down to 0) computing sum_zc AND dot_zc!
    ops.push(
      0, 0, ...pk('rzc', 79 + 2),
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',     // alt: [..., rzc_rem']
        'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',            // alt: [..., rzc_rem', sum, dot]
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',          // [..., e1(8)..e6(3), R0(2), R1(1), R2(0)]
        // sum += e1+e2+e3+e4+e5+e6
        3, 'PICK', 5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD', 9, 'PICK', 'ADD',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ADD', 'TOALTSTACK', 'TOALTSTACK',
        // Horner: ri*(e1 + ri*(e2 + ri*(e3 + ri*(e4 + ri*(e5 + ri*e6)))))
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ...[0, 1, 2, 3].flatMap(() => [
          3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ]),
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SWAP', 'FROMALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      FN.CANON17, 'INVOKE', 'SWAP', FN.CANON17, 'INVOKE',     // [eq0(2), dot_zc(1), sum_zc(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [eq0(5), dot_zc(4), sum_zc(3), eq96(2), sum_sh(1), dot_sh(0)]
    );
    frame.push('eq0', 'dotZc', 'sumZc', 'eq96', 'sumSh', 'dotSh');

    // Powers of eta: e2, e3, e4, e5
    ops.push(...pk('eta', 0), ...pk24To17);
    frame.push('e1');
    ops.push(...pk('e1'), 'DUP', ...mul); frame.push('e2');
    ops.push(...pk('e2'), ...pk('e1', 1), ...mul); frame.push('e3');
    ops.push(...pk('e3'), ...pk('e1', 1), ...mul); frame.push('e4');
    ops.push(...pk('e4'), ...pk('e1', 1), ...mul); frame.push('e5');

    // zc_acc + sh_acc = e2*(8192*eq0 + 4096*sumZc) + e3*(eq0 + dotZc) + e4*(8192*eq96 + 4096*sumSh) + e5*(eq96 + dotSh)
    ops.push(
      ...pk('eq0', 0), 13, 'LSHIFTNUM', ...pk('sumZc', 1), 12, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE',
      ...pk('e2', 1), ...mul,
      ...pk('eq0', 1), ...pk('dotZc', 2), ...add, ...pk('e3', 2), ...mul, ...add,
      ...pk('eq96', 1), 13, 'LSHIFTNUM', ...pk('sumSh', 2), 12, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE',
      ...pk('e4', 2), ...mul, ...add,
      ...pk('eq96', 1), ...pk('dotSh', 2), ...add, ...pk('e5', 2), ...mul, ...add,
    );
    // Multiply by z[0] * prod_{b=3..11}(1 - z[b]) * lane_w(z[1], z[2])
    ops.push(...getZ(0, 1), ...mul);
    for (let b = 3; b < 12; b++) ops.push(...getZ(b, 1), ...om, ...mul);
    // lane_w = (1-z1)(1-z2) + U*z1(1-z2) + U^2*(1-z1)z2 (in 17B packed form: U = 1<<136, U^2 = 1<<272!)
    // Actually multiplying by U in packed canonical form = 136 LSHIFTNUM? Careful: U * (a0, a1, a2) = (7*a2, a0, a1)!
    // Just construct packed U = (0, 1, 0) = 1n << 136n, U^2 = (0, 0, 1) = 1n << 272n and call MULE_PK!
    const U_PK = 1n << BigInt(SHL);
    const U2_PK = 1n << BigInt(2 * SHL);
    ops.push(
      ...getZ(1, 1), ...om, ...getZ(2, 2), ...om, ...mul,     // (1-z1)(1-z2)
      ...getZ(1, 2), ...getZ(2, 3), ...om, ...mul, U_PK, ...mul, ...add,
      ...getZ(1, 2), ...om, ...getZ(2, 3), ...mul, U2_PK, ...mul, ...add,
      ...mul,
      ...pk('wit', 1), ...add,
      FN.UNPK_SK, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    );
    const np = Math.floor(frame.length / 2);
    for (let i = 0; i < np; i++) ops.push('2DROP');
    if (frame.length % 2 === 1) ops.push('DROP');
    ops.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0_M2, ...ops);
  }

  // 34. EVAL_FINAL_MLE (128 EFs = 3,072 B, canonical < P checked on all 384 lanes!):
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
 * Standalone body of EVAL_M2_AIR_AND_LEAF (for IN 2 CODE_AIR, loaded ONLY on IN 2!).
 * Stack in:  [r_zc(312B), col(768B), next(96B), nf(32B), alpha_air(24B), gamma_lu(24B), beta_lu(24B), r_group(48B), lambda_lu(24B)]
 * Stack out: [air_v_24B, leaf_v_24B]
 */
export function buildM2AirLeafBody(rootWords) {
  const frame = ['rzc', 'col', 'nxt', 'nf', 'al', 'gam', 'bet', 'rgr', 'lam'];
  const ops = [];
  const dep = (name, extra = 0) => {
    const idx = frame.lastIndexOf(name);
    if (idx < 0) throw new Error('missing frame var: ' + name);
    return (frame.length - 1 - idx) + extra;
  };
  const pushVar = (name, ...expr) => { ops.push(...expr); frame.push(name); };
  const pk = (name, extra = 0) => [dep(name, extra), 'PICK'];
  const getCol = (c, extra = 0) => [dep('col', extra), 'PICK', c * 24, HFN.GET_PK17, 'INVOKE'];
  const getNxt = (j, extra = 0) => [dep('nxt', extra), 'PICK', j * 24, HFN.GET_PK17, 'INVOKE'];
  const getR = (b, extra = 0) => [dep('rzc', extra), 'PICK', b * 24, HFN.GET_PK17, 'INVOKE'];
  const mul = [FN.MULE_PK, 'INVOKE'];
  const add = [HFN.ADD_PK, 'INVOKE'];
  const sub = [HFN.SUB_PK, 'INVOKE'];
  const om = [HFN.ONE_M_PK, 'INVOKE'];
  const sc = (k) => (k === 1 ? [] : (k & (k - 1)) === 0
    ? [Math.log2(k), 'LSHIFTNUM', FN.CANON17, 'INVOKE']
    : [k, 'MUL', FN.CANON17, 'INVOKE']);

  for (let b = 0; b < 13; b++) pushVar(`x${b}`, ...getR(b));
  pushVar('r7', ...pk('x5'), ...pk('x6', 1), ...mul, ...pk('x7', 1), ...mul);
  pushVar('isQg', ...pk('r7'), ...om);
  pushVar('o0', ...pk('x0'), ...om);
  pushVar('o1', ...pk('x1'), ...om);
  pushVar('o3', ...pk('x3'), ...om);
  pushVar('o4', ...pk('x4'), ...om);
  pushVar('o8', ...pk('x8'), ...om);
  pushVar('o9', ...pk('x9'), ...om);
  pushVar('o11', ...pk('x11'), ...om);
  pushVar('o12', ...pk('x12'), ...om);

  pushVar('ac',
    ...pk('o12'),
    ...pk('x12', 1), ...pk('o11', 2), ...mul,
    ...pk('x10', 2), ...pk('x9', 3), ...mul, ...om, ...mul,
    ...add,
  );
  pushVar('o9_12', ...pk('o9'), ...pk('x10', 1), ...om, ...mul, ...pk('o11', 1), ...mul, ...pk('o12', 1), ...mul);
  pushVar('isC0', ...pk('o8'), ...pk('o9_12', 1), ...mul);
  pushVar('isC1', ...pk('x8'), ...pk('o9_12', 1), ...mul);
  pushVar('x10_o11_x12', ...pk('x10'), ...pk('o11', 1), ...mul, ...pk('x12', 1), ...mul);
  pushVar('isC21', ...pk('x8'), ...pk('o9', 1), ...mul, ...pk('x10_o11_x12', 1), ...mul);
  pushVar('isC22', ...pk('o8'), ...pk('x9', 1), ...mul, ...pk('x10_o11_x12', 1), ...mul);
  pushVar('isFinMuxC', ...pk('ac'), ...pk('isC1', 1), ...sub, ...pk('isC21', 1), ...sub);

  pushVar('isS02', ...pk('isQg'), ...pk('o0', 1), ...mul);
  pushVar('isS13', ...pk('isQg'), ...pk('x0', 1), ...mul);
  pushVar('isS0', ...pk('isS02'), ...pk('o1', 1), ...mul);
  pushVar('isS1', ...pk('isS13'), ...pk('o1', 1), ...mul);
  pushVar('isS2', ...pk('isS02'), ...pk('x1', 1), ...mul);
  pushVar('isS3', ...pk('isS13'), ...pk('x1', 1), ...mul);

  pushVar('isFin', ...pk('r7'), ...pk('o3', 1), ...mul, ...pk('o4', 1), ...mul);
  pushVar('isIv', ...pk('r7'), ...pk('x3', 1), ...pk('x4', 2), ...add, ...pk('x3', 2), ...pk('x4', 3), ...mul, ...sc(2), ...sub, ...mul);
  pushVar('is248', ...pk('r7'), ...pk('x3', 1), ...mul, ...pk('x4', 1), ...mul);

  ops.push(...pk('x0'), ...pk('x1', 1), ...pk('x2', 2), HFN.EQ3_PK, 'INVOKE');
  for (let i = 7; i >= 0; i--) frame.push(`eqI${i}`);
  {
    const nfOps = [];
    for (let i = 0; i < 8; i++) {
      nfOps.push(
        ...pk(`eqI${i}`, i > 0 ? 1 : 0),
        dep('nf', i > 0 ? 2 : 1), 'PICK', i * 4, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
        'MUL', ...(i > 0 ? ['ADD'] : []),
      );
    }
    nfOps.push(FN.CANON17, 'INVOKE');
    pushVar('nfMle', ...nfOps);
  }
  {
    const rOps = [];
    for (let i = 0; i < 8; i++) {
      rOps.push(...pk(`eqI${i}`, i > 0 ? 1 : 0), BigInt(rootWords[i]), 'MUL', ...(i > 0 ? ['ADD'] : []));
    }
    rOps.push(FN.CANON17, 'INVOKE');
    pushVar('rootMle', ...rOps);
  }
  {
    const loOps = [];
    for (let i = 0; i < 8; i++) loOps.push(...pk(`eqI${i}`, i > 0 ? 1 : 0), BLAKE3_IV[i], 'MUL', ...(i > 0 ? ['ADD'] : []));
    loOps.push(FN.CANON17, 'INVOKE');
    const hiOps = [];
    for (let i = 0; i < 4; i++) hiOps.push(...pk(`eqI${i}`, i > 0 ? 2 : 1), BLAKE3_IV[i], 'MUL', ...(i > 0 ? ['ADD'] : []));
    hiOps.push(...pk('eqI6', 2), 64, 'MUL', 'ADD', ...pk('eqI7', 2), 0x0B, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    pushVar('initVBase', ...loOps, ...pk('o4', 1), ...mul, ...hiOps, ...pk('x4', 2), ...mul, ...add);
  }
  pushVar('eq4W15', ...pk('x4'), ...pk('eqI7', 1), ...mul);
  pushVar('isFinLt7', ...pk('isFin'), ...pk('eqI7', 1), ...om, ...mul);

  pushVar('xRec', dep('col'), 'PICK', 8 * 24, HFN.RECON_NIB8, 'INVOKE');
  pushVar('yRec', dep('col'), 'PICK', 16 * 24, HFN.RECON_NIB8, 'INVOKE');
  pushVar('zRec', dep('col'), 'PICK', 24 * 24, HFN.RECON_NIB8, 'INVOKE');
  const emitRotRecon = (perm) => {
    const o = [...getCol(24 + perm[7], 0)];
    for (let j = 6; j >= 0; j--) o.push(4, 'LSHIFTNUM', ...getCol(24 + perm[j], 1), 'ADD');
    o.push(FN.CANON17, 'INVOKE');
    return o;
  };
  pushVar('r16', ...emitRotRecon([4, 5, 6, 7, 0, 1, 2, 3]));
  pushVar('r12', ...emitRotRecon([3, 4, 5, 6, 7, 0, 1, 2]));
  pushVar('r8', ...emitRotRecon([2, 3, 4, 5, 6, 7, 0, 1]));
  pushVar('uR7', ...getCol(25, 0), ...getCol(6, 1), ...sc(8), ...sub);
  pushVar('r7Val',
    ...getCol(31, 0),
    ...[30, 29, 28, 27, 26].flatMap((idx) => [4, 'LSHIFTNUM', ...getCol(idx, 1), 'ADD']),
    1, 'LSHIFTNUM', ...getCol(6, 1), 'ADD', FN.CANON17, 'INVOKE',
    ...pk('uR7', 1), 4, 'LSHIFTNUM', ...getCol(24, 2), 'ADD', FN.CANON17, 'INVOKE',
    25, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE',
  );
  for (let c = 0; c < 8; c++) pushVar(`c${c}`, ...getCol(c));

  pushVar('iVal', ...pk('x0'), ...pk('x1', 1), 1, 'LSHIFTNUM', 'ADD', ...pk('x2', 1), 2, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  pushVar('b4Val', ...pk('iVal'), ...pk('x3', 1), 3, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  pushVar('a4Val', ...pk('x4'), ...pk('x5', 1), 1, 'LSHIFTNUM', 'ADD', ...pk('x6', 1), 2, 'LSHIFTNUM', 'ADD', ...pk('x7', 1), 3, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  {
    const xOps = [];
    for (let k = 0; k < 4; k++) {
      const ex = k > 0 ? 1 : 0;
      xOps.push(
        ...pk(`x${4 + k}`, ex), ...pk(`x${k}`, ex + 1), ...add,
        ...pk(`x${4 + k}`, ex + 1), ...pk(`x${k}`, ex + 2), ...mul, ...sc(2), ...sub,
        ...(k > 0 ? [k, 'LSHIFTNUM', 'ADD'] : []),
      );
    }
    xOps.push(FN.CANON17, 'INVOKE');
    pushVar('xor4Val', ...xOps);
  }

  pushVar('acS02', ...pk('ac'), ...pk('isS02', 1), ...mul);
  pushVar('acS13', ...pk('ac'), ...pk('isS13', 1), ...mul);
  pushVar('acS0', ...pk('ac'), ...pk('isS0', 1), ...mul);
  pushVar('acS1', ...pk('ac'), ...pk('isS1', 1), ...mul);
  pushVar('acS2', ...pk('ac'), ...pk('isS2', 1), ...mul);
  pushVar('acS3', ...pk('ac'), ...pk('isS3', 1), ...mul);
  pushVar('acFin', ...pk('ac'), ...pk('isFin', 1), ...mul);

  pushVar('alPk', ...pk('al'), ...pk24To17);
  ops.push(0);
  const horner = (termOps, first = false) => (first ? [...termOps, 'NIP'] : [...pk('alPk', 1), ...mul, ...termOps, 'ADD']);
  const P1 = (name, extra = 0) => pk(name, 1 + extra);
  const N1 = (j, extra = 0) => getNxt(j, 1 + extra);
  const C1 = (c, extra = 0) => getCol(c, 1 + extra);
  const acS02 = P1('acS02'), acS13 = P1('acS13'), acS0 = P1('acS0'), acS1 = P1('acS1'), acS2 = P1('acS2'), acS3 = P1('acS3'), acFin = P1('acFin');

  const airRev = [
    [...P1('isC21'), ...P1('isFin', 1), ...mul, ...P1('c2', 1), ...P1('rootMle', 2), ...sub, ...mul],
    [...P1('isC1'), ...P1('isFin', 1), ...mul, ...P1('c2', 1), ...P1('nfMle', 2), ...sub, ...mul],
    [...P1('isC22'), ...P1('c4', 1), ...P1('xor4Val', 2), ...sub, ...mul],
    [...P1('isC22'), ...P1('c6', 1), ...mul],
    [...P1('isC22'), ...C1(25, 1), ...P1('a4Val', 2), ...sub, ...mul],
    [...P1('isC1'), ...P1('is248', 1), ...mul, ...P1('c6', 1), ...P1('c0', 2), ...sub, ...mul],
    [...P1('isC1'), ...P1('is248', 1), ...mul, ...P1('c4', 1), ...P1('c7', 2), ...sub, ...mul],
    [...P1('isC0'), ...P1('is248', 1), ...mul, ...P1('c4', 1), ...P1('c2', 2), ...sub, ...mul],
    [...P1('isFinMuxC'), ...P1('isFin', 1), ...mul,
      ...P1('c6', 1), ...P1('c3', 2), ...P1('c2', 3), ...mul,
      ...P1('c3', 3), ...om, ...P1('c5', 4), ...mul, ...add, ...sub, ...mul],
    [...P1('isFinMuxC'), ...P1('isFin', 1), ...mul,
      ...P1('c4', 1), ...P1('c3', 2), ...om, ...P1('c2', 3), ...mul,
      ...P1('c3', 3), ...P1('c5', 4), ...mul, ...add, ...sub, ...mul],
    [...P1('isIv'),
      ...P1('ac', 1), ...P1('yRec', 2), ...P1('initVBase', 3), ...sub, ...mul,
      ...P1('eq4W15', 2), ...P1('isC0', 3), ...sc(0x20), ...P1('isC1', 4), ...sc(0x40), ...add, ...mul,
      ...sub, ...mul],
    [...acS3, ...P1('c4', 1), ...P1('uR7', 2), 8, ...add, ...sub, ...mul],
    [...acS3, ...P1('c7', 1), ...P1('r7Val', 2), ...sub, ...mul],
    [...P1('ac'), ...P1('isS0', 1), ...P1('isFin', 2), ...add, ...mul, ...P1('c7', 1), ...P1('c1', 2), ...sub, ...mul],
    [...acS2, ...N1(3, 1), ...P1('r8', 2), ...sub, ...mul],
    [...acS2, ...N1(2, 1), ...P1('c2', 2), ...sub, ...mul],
    [...acS2, ...N1(1, 1), ...P1('c1', 2), ...sub, ...mul],
    [...acS2, ...N1(0, 1), ...P1('yRec', 2), ...sub, ...mul],
    [...acS1, ...N1(3, 1), ...P1('c3', 2), ...sub, ...mul],
    [...acS1, ...N1(2, 1), ...P1('yRec', 2), ...sub, ...mul],
    [...acS1, ...N1(1, 1), ...P1('r12', 2), ...sub, ...mul],
    [...acS1, ...N1(0, 1), ...P1('c0', 2), ...sub, ...mul],
    [...acS0, ...N1(3, 1), ...P1('r16', 2), ...sub, ...mul],
    [...acS0, ...N1(2, 1), ...P1('c2', 2), ...sub, ...mul],
    [...acS0, ...N1(1, 1), ...P1('c1', 2), ...sub, ...mul],
    [...acS0, ...N1(0, 1), ...P1('yRec', 2), ...sub, ...mul],
    [...acFin, ...P1('zRec', 1), ...P1('c2', 2), ...sub, ...mul],
    [...acFin, ...P1('yRec', 1), ...P1('c1', 2), ...sub, ...mul],
    [...acFin, ...P1('xRec', 1), ...P1('c0', 2), ...sub, ...mul],
    [...acS13, ...P1('xRec', 1), ...P1('c1', 2), ...sub, ...mul],
    [...acS02, ...P1('xRec', 1), ...P1('c3', 2), ...sub, ...mul],
    [...acS13, ...P1('yRec', 1), ...P1('c5', 2), 32, 'LSHIFTNUM', FN.CANON17, 'INVOKE', ...add,
      ...P1('c2', 2), ...P1('c3', 3), ...add, ...sub, ...mul],
    [...acS02, ...P1('yRec', 1), ...P1('c5', 2), 32, 'LSHIFTNUM', FN.CANON17, 'INVOKE', ...add,
      ...P1('c0', 2), ...P1('c1', 3), ...add, ...P1('c4', 3), ...add, ...sub, ...mul],
    [...P1('ac'), ...P1('isFinLt7', 1), ...mul, ...N1(3, 1), ...P1('c3', 2), ...sub, ...mul],
    [...acFin, ...P1('c3', 1), 'DUP', 1, ...sub, ...mul, ...mul],
    [...acS3, ...P1('c6', 1), 'DUP', 1, ...sub, ...mul, ...mul],
    [...acS13, ...P1('c5', 1), 'DUP', 1, ...sub, ...mul, ...mul],
    [...acS02, ...P1('c5', 1), 'DUP', 1, ...sub, ...mul, ...P1('c5', 2), 2, ...sub, ...mul, ...mul],
  ];
  for (let idx = 0; idx < airRev.length; idx++) ops.push(...horner(airRev[idx], idx === 0));
  ops.push(FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');

  ops.push(...pk('x2'), ...pk('x3', 1), ...pk('x4', 2), HFN.EQ3_PK, 'INVOKE');
  for (let g = 7; g >= 0; g--) frame.push(`eqG${g}`);
  for (let k = 0; k < 4; k++) {
    const name = ['ia', 'ib', 'ic', 'id'][k];
    const lOps = [];
    let first = true;
    for (let g = 0; g < 8; g++) {
      const w = G_INDICES[g][k];
      if (w === 0) continue;
      lOps.push(...pk(`eqG${g}`, first ? 0 : 1), ...(w === 1 ? [] : [w, 'MUL']), ...(first ? [] : ['ADD']));
      first = false;
    }
    lOps.push(FN.CANON17, 'INVOKE');
    pushVar(name, ...lOps);
  }
  ops.push(...pk('x5'), ...pk('x6', 1), ...pk('x7', 2), HFN.EQ3_PK, 'INVOKE');
  for (let r = 7; r >= 0; r--) frame.push(`eqR${r}`);
  for (let which = 0; which < 2; which++) {
    const name = which === 0 ? 'imx' : 'imy';
    const mOps = [];
    for (let r = 0; r < 7; r++) {
      const sOps = [];
      let first = true;
      for (let g = 0; g < 8; g++) {
        const w = MSG_SCHED[r][g][which];
        if (w === 0) continue;
        const ex = (r > 0 ? 1 : 0) + (first ? 0 : 1);
        sOps.push(...pk(`eqG${g}`, ex), ...(w === 1 ? [] : [w, 'MUL']), ...(first ? [] : ['ADD']));
        first = false;
      }
      sOps.push(FN.CANON17, 'INVOKE');
      mOps.push(...sOps, ...pk(`eqR${r}`, (r > 0 ? 1 : 0) + 1), ...mul, ...(r > 0 ? ['ADD'] : []));
    }
    mOps.push(FN.CANON17, 'INVOKE');
    pushVar(name, ...mOps);
  }

  pushVar('gPk', ...pk('gam'), ...pk24To17);
  pushVar('b1', ...pk('bet'), ...pk24To17);
  pushVar('b2', ...pk('b1'), 'DUP', ...mul);
  pushVar('b3', ...pk('b2'), ...pk('b1', 1), ...mul);
  pushVar('b4', ...pk('b3'), ...pk('b1', 1), ...mul);

  pushVar('cVal', ...pk('x8'), ...pk('x9', 1), 1, 'LSHIFTNUM', 'ADD', ...pk('x10', 1), 2, 'LSHIFTNUM', 'ADD', ...pk('x11', 1), 3, 'LSHIFTNUM', 'ADD', ...pk('x12', 1), 4, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  pushVar('epBaseR', ...pk('x5'), 1, 'LSHIFTNUM', ...pk('x6', 1), 2, 'LSHIFTNUM', 'ADD', ...pk('x7', 1), 3, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  pushVar('epochIn', ...pk('x4'), ...pk('epBaseR', 1), ...add);
  pushVar('isXorRow', ...pk('ac'), ...pk('isQg', 1), ...pk('isFin', 2), ...add, ...mul);

  const emitEnc4 = (ex, t0Ops, t1Ops, t2Ops, t3Ops) => [
    ...pk('gPk', ex), ...t0Ops, 'ADD',
    ...t1Ops, ...pk('b1', ex + 2), ...mul, 'ADD',
    ...t2Ops, ...pk('b2', ex + 2), ...mul, 'ADD',
    ...t3Ops, ...pk('b3', ex + 2), ...mul, 'ADD',
    FN.CANON17, 'INVOKE',
  ];
  const emitEnc5 = (ex, t0Const, t1Ops, t2Ops, t3Ops, t4Ops) => [
    ...pk('gPk', ex), t0Const, 'ADD',
    ...t1Ops, ...pk('b1', ex + 2), ...mul, 'ADD',
    ...t2Ops, ...pk('b2', ex + 2), ...mul, 'ADD',
    ...t3Ops, ...pk('b3', ex + 2), ...mul, 'ADD',
    ...t4Ops, ...pk('b4', ex + 2), ...mul, 'ADD',
    FN.CANON17, 'INVOKE',
  ];

  pushVar('crossHi', ...pk('x10'), ...pk('x9', 1), ...mul, ...pk('x8', 1), ...mul, ...pk('is248', 1), ...mul);
  pushVar('tag0', 1, ...pk('x11', 1), ...pk('x12', 2), ...pk('o12', 3), ...pk('crossHi', 4), ...mul, ...add, ...mul, 3, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
  pushVar('gkrBlind',
    1, ...pk('x0', 1), ...sc(2), ...sub,
    ...pk('x12', 1), ...mul, ...pk('x11', 1), ...mul, ...pk('x10', 1), ...om, ...mul,
    1, ...pk('x12', 2), ...sc(2), ...sub,
    ...pk('x11', 2), ...mul, ...pk('crossHi', 2), ...mul,
    ...add, ...pk('c7', 1), ...mul,
  );

  ops.push(
    ...pk('isXorRow', 0), ...pk('gkrBlind', 1), ...add,
    ...pk('isXorRow', 1), ...pk('isXorRow', 2), ...pk('isXorRow', 3),
    ...emitEnc4(4, [...pk('tag0', 5)], [...getCol(8, 5)], [...getCol(16, 5)], [...getCol(24, 5)]),
    ...emitEnc4(5, [1], [...getCol(9, 6)], [...getCol(17, 6)], [...getCol(25, 6)]),
    ...emitEnc4(6, [1], [...getCol(10, 7)], [...getCol(18, 7)], [...getCol(26, 7)]),
    ...emitEnc4(7, [1], [...getCol(11, 8)], [...getCol(19, 8)], [...getCol(27, 8)]),
    HFN.COMBINE4_PK, 'INVOKE',
  );
  frame.push('P0', 'Q0');

  ops.push(
    ...pk('isXorRow', 0), ...pk('isXorRow', 1), ...pk('isXorRow', 2), ...pk('isXorRow', 3),
    ...emitEnc4(4, [1], [...getCol(12, 5)], [...getCol(20, 5)], [...getCol(28, 5)]),
    ...emitEnc4(5, [1], [...getCol(13, 6)], [...getCol(21, 6)], [...getCol(29, 6)]),
    ...emitEnc4(6, [1], [...getCol(14, 7)], [...getCol(22, 7)], [...getCol(30, 7)]),
    ...emitEnc4(7, [1], [...getCol(15, 8)], [...getCol(23, 8)], [...getCol(31, 8)]),
    HFN.COMBINE4_PK, 'INVOKE',
  );
  frame.push('P1', 'Q1');

  pushVar('r7x4', ...pk('r7'), ...pk('x4', 1), ...mul);
  pushVar('ep8', ...pk('epBaseR'), ...pk('isQg', 1), ...pk('x0', 2), ...pk('x4', 3), ...add, ...mul, ...add, ...pk('r7x4', 1), ...add);
  pushVar('acS0mS3', ...pk('acS0'), ...pk('acS3', 1), ...sub);
  pushVar('n8', ...pk('acS0mS3'), ...pk('acFin', 1), ...add, ...pk('isC1', 1), ...pk('is248', 2), ...mul, ...add);
  pushVar('icSlot', ...pk('isQg'), ...pk('ic', 1), ...mul, ...pk('r7', 1), ...pk('iVal', 2), ...pk('x4', 3), ...sc(8), ...add, ...mul, ...add);
  ops.push(
    ...pk('n8', 0), ...pk('n8', 1),
    ...pk('acS0mS3', 2),
    ...pk('acS0', 3), ...pk('isC0', 4), ...pk('isFin', 5), ...pk('is248', 6), ...add, ...mul, ...sub,
    ...emitEnc5(4, 2,
      [...pk('cVal', 5), ...pk('isC1', 6), ...pk('r7x4', 7), ...mul, ...sub],
      [...pk('ep8', 5)],
      [...pk('isQg', 5), ...pk('ia', 6), ...mul, ...pk('r7', 6), ...pk('iVal', 7), ...mul, ...add],
      [...pk('c0', 5)],
    ),
    ...emitEnc5(5, 2,
      [...pk('cVal', 6)],
      [...pk('ep8', 6)],
      [...pk('isQg', 6), ...pk('ib', 7), ...mul, ...pk('r7', 7), ...pk('iVal', 8), 8, ...add, ...mul, ...add],
      [...pk('c7', 6)],
    ),
    ...emitEnc5(6, 2, [...pk('cVal', 7)], [...pk('epochIn', 7), ...pk('x0', 8), ...add], [...pk('id', 7)], [...pk('c3', 7)]),
    ...emitEnc5(7, 2,
      [...pk('cVal', 8), ...pk('isC0', 9), ...pk('r7x4', 10), ...mul, ...add],
      [...pk('epBaseR', 8), ...pk('isQg', 9), ...pk('x4', 10), ...mul, ...add, ...pk('r7', 9), ...add],
      [...pk('icSlot', 8)],
      [...pk('c2', 8)],
    ),
    HFN.COMBINE4_PK, 'INVOKE',
  );
  frame.push('P2', 'Q2');

  pushVar('c14', ...pk('cVal'), ...pk('r7', 1), ...pk('o4', 2), ...mul, 1, ...pk('isC0', 3), ...add, ...mul, ...add);
  pushVar('msgWr7', ...pk('isFinMuxC'), ...pk('isFin', 1), ...mul, ...pk('isC0', 1), ...pk('isC1', 2), ...add, ...pk('is248', 2), ...mul, ...add, 7, 'MUL', FN.CANON17, 'INVOKE');
  ops.push(
    0, ...pk('acS3', 1), ...pk('ac', 2), ...pk('isIv', 3), ...mul, ...add, ...sub,
    ...pk('acS3', 1), ...pk('isC22', 2), ...pk('c7', 3), ...mul, ...sub,
    ...pk('acS02', 2), ...pk('msgWr7', 3), ...sub,
    0, ...pk('msgWr7', 4), ...sub,
    ...emitEnc5(4, 2,
      [...pk('cVal', 5)],
      [...pk('isQg', 5), ...pk('epochIn', 6), 1, ...add, ...mul],
      [...pk('icSlot', 5)],
      [...pk('yRec', 5)],
    ),
    ...emitEnc4(5, [1], [...pk('uR7', 6)], [8, ...pk('isC22', 7), ...pk('b4Val', 8), 8, ...sub, ...mul, ...add], [...pk('c4', 6)]),
    ...emitEnc4(6, [3], [...pk('c14', 7)], [...pk('o1', 7), ...pk('imx', 8), ...mul, ...pk('x1', 8), ...pk('imy', 9), ...mul, ...add, ...pk('r7', 8), ...pk('iVal', 9), ...mul, ...add], [...pk('c4', 7)]),
    ...emitEnc4(7, [3], [...pk('c14', 8)], [...pk('iVal', 8), 8, ...add], [...pk('c6', 8)]),
    HFN.COMBINE4_PK, 'INVOKE',
  );
  frame.push('P3', 'Q3');

  pushVar('lamPk', ...pk('lam'), ...pk24To17);
  pushVar('rg0', ...pk('rgr'), 0, HFN.GET_PK17, 'INVOKE');
  pushVar('rg1', ...pk('rgr'), 24, HFN.GET_PK17, 'INVOKE');
  pushVar('org0', ...pk('rg0'), ...om);
  pushVar('org1', ...pk('rg1'), ...om);

  const groupTerm = (g, ex, wA, wB) => [
    ...pk(wA, ex), ...pk(wB, ex + 1), ...mul,
    ...pk(`P${g}`, ex + 1), ...pk(`Q${g}`, ex + 2), ...pk('lamPk', ex + 3), ...mul, 'ADD',
    ...mul,
  ];
  ops.push(
    ...groupTerm(0, 0, 'org0', 'org1'),
    ...groupTerm(1, 1, 'rg0', 'org1'), 'ADD',
    ...groupTerm(2, 1, 'org0', 'rg1'), 'ADD',
    ...groupTerm(3, 1, 'rg0', 'rg1'), 'ADD',
    FN.CANON17, 'INVOKE',
    HFN.PK17_TO_24, 'INVOKE',
    'TOALTSTACK',
  );
  const pairs = Math.floor(frame.length / 2);
  for (let i = 0; i < pairs; i++) ops.push('2DROP');
  if (frame.length % 2 === 1) ops.push('DROP');
  ops.push('FROMALTSTACK', 'FROMALTSTACK', 'SWAP');
  return asm(...ops);
}

export function buildM2OpsDefs(rootWords) {
  return Uint8Array.from([
    ...buildM2CoreOpsDefs(),
    ...asm(buildM2AirLeafBody(rootWords), FN.EVAL_M2_AIR_AND_LEAF, 'DEFINE'),
  ]);
}
