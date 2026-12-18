// Compact, High-Speed CashVM (BCH-2026) builders for Inner-Public EF Scalars (`AUX_INPUB`, 168 B):
//   AUX_INPUB layout (168 B = 7 x 24 B):
//     [0..24]   airEvalPub    (from EVAL_AIR_IN)
//     [24..48]  tShiftPub     (from EVAL_INPUB_A)
//     [48..72]  sigColPub     (from EVAL_INPUB_A)
//     [72..96]  sigNextPub    (from EVAL_INPUB_A)
//     [96..120] sumW0Pub      (from EVAL_INPUB_B)
//     [120..144] clExpectedPub (from EVAL_INPUB_B)
//     [144..168] w0Pub        (from EVAL_INPUB_A, consumed by EVAL_INPUB_B!)
//
//   1. `buildEvalAirInBody()`:
//        Stack in:  [prog320(320B), stateIn(32B), stateOut(32B), innerChal(2808B)]
//        Stack out: [airEvalPub_24B]
//        Optimized: single UNP_FWD_PK(col32) + EXPAND_EQ4_PK + deferred CANON17 (~1.7 KB, ~2.0M ops)!
//   2. `buildEvalInPubABody()`:
//        Stack in:  [innerChal(2808B)]
//        Stack out: [tShift24 || sigCol24 || sigNext24 || w0_24] (96 B)
//        Optimized: 3-bit factored w0Pub (2x EXPAND_EQ3_PK instead of EXPAND_EQ_PK(6) -> saves ~1.5M ops!)
//   3. `buildEvalInPubBBody()`:
//        Stack in:  [innerChal(2808B), w0_24(24B)]
//        Stack out: [sumW0_24 || clExp_24] (48 B)
//        Uses pinned FN.MK_POW + FN.POW6 + FN.EVAL_EQ_POW_BASE (~0.45 KB, ~2.0M ops)!
//
// 100% bit-exact with `prover/src/minivm.rs::eval_minivm_air` and `onchain/lib/rec_air_ref.mjs::computeInPub7JS`!
import {asm} from './asm.mjs';
import {twoAdicGen} from './js_ref.mjs';
import {FN, SHL} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder, X_PK, X2_PK} from './rec_air_kernels.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

// Exact byte offsets inside INNER_CHAL (2,808 B)
const OFF_AFINAL    = 80;    // 384 B (16 EF)
const OFF_ZFULL     = 464;   // 312 B (13 EF: alphas_0[5] || alphas_1[4] || alphas_fin[4])
const OFF_Z1        = 584;   // 192 B ( 8 EF: alphas_1[4] || alphas_fin[4])
const OFF_AFIN_PT   = 680;   //  96 B ( 4 EF: alphas_fin[4])
const OFF_OOD_Z1    = 776;   //  24 B
const OFF_GAMMA_0   = 824;   //  24 B
const OFF_SUM_W0    = 872;   //  24 B
const OFF_R_ZC      = 944;   // 168 B ( 7 EF)
const OFF_R_SH      = 1112;  // 168 B ( 7 EF)
const OFF_ALPHA_AIR = 1280;  //  24 B
const OFF_GAMMA_COL = 1304;  //  24 B
const OFF_BETA_SH   = 1328;  //  24 B
const OFF_ETA       = 1352;  //  24 B
const OFF_Q0_IDX    = 1456;  // 184 B (23 u64le)
const OFF_COL_EVAL  = 1776;  // 768 B (32 EF)
const OFF_NEXT_EVAL = 2544;  // 264 B (11 EF)

const W18_IN = twoAdicGen(18);

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

const sliceBlob = (off, len) => {
  const ops = [];
  if (off > 0) ops.push(off, 'SPLIT', 'NIP');
  ops.push(len, 'SPLIT', 'DROP');
  return ops;
};

// ========================================================================= 1. EVAL_AIR_IN (62-constraint MiniVM AIR)
// Stack in:  [prog320(320B), stateIn(32B), stateOut(32B), innerChal(2808B)]
// Stack out: [airEvalPub_24B]
export function buildEvalAirInBody({compact = true, reservedIds = new Set()} = {}) {
  const sb = new StackBuilder(['prog', 'stIn', 'stOut', 'ic']);

  const mul = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, FN.MULE_PK, 'INVOKE'); };
  const add = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.ADD_PK, 'INVOKE'); };
  const sub = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.SUB_PK, 'INVOKE'); };
  const subR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); };
  const om  = (a, out = null) => { sb.pick(a); sb.op(1, out, HFN.ONE_M_PK, 'INVOKE'); };

  // 1. Slice r_zc(168B), alpha_air -> COLSK, col(768B), nxt(264B), drop ic!
  sb.pick('ic'); sb.op(1, 'rzc', ...sliceBlob(OFF_R_ZC, 168));
  sb.pick('ic'); sb.op(1, ['A0', 'A1', 'A2'], OFF_ALPHA_AIR, HFN.GET_PK17, 'INVOKE', FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'colB', ...sliceBlob(OFF_COL_EVAL, 768));
  sb.roll('ic'); sb.op(1, 'nxtB', ...sliceBlob(OFF_NEXT_EVAL, 264));

  // 2. isWit, isFirst, isLast, notLast
  sb.roll('rzc'); sb.op(1, ['r05', 'r6'], 144, 'SPLIT');
  sb.roll('r6'); sb.op(1, 'isWit', ...pk24To17, HFN.ONE_M_PK, 'INVOKE');
  sb.roll('r05');
  sb.op(1, ['isFirst', 'isLast'],
    1, 1, 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17,
      'DUP', HFN.ONE_M_PK, 'INVOKE',
      3, 'ROLL', FN.MULE_PK, 'INVOKE',
      'ROT', 'ROT', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );
  om('isLast', 'notLast');

  // 3. Compute progCtlV & progImmV directly from EXPAND_EQ4_PK(col[11..14]) + b4 = col[15]!
  //    Factors om4 & b4 OUTSIDE the 16-term sums: deletes 32 MULE_PKs -> -205k ops & -150 B!
  sb.pick('colB'); sb.op(1, Array.from({length: 16}, (_, k) => `pc4_${k}`), ...sliceBlob(11 * 24, 4 * 24), AFN.EXPAND_EQ4_PK, 'INVOKE');
  sb.roll('prog'); sb.op(1, ['pCtlLo', 'pCtlHi', 'pImmLo', 'pImmHi'], 32, 'SPLIT', 32, 'SPLIT', 128, 'SPLIT');
  const dotStep = (wBytes) => [
    'ROT', 'SIZE', wBytes, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM', 2, 'PICK', 'MUL', 3, 'ROLL', 'ADD',
  ];
  sb.op(20, ['ctlLo', 'ctlHi', 'immLo', 'immHi'],
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',                 // alt (top->bot): [pCtlHi, pImmLo, pImmHi] | [..., pCtlLo]
    0, 'FROMALTSTACK', 0, 'FROMALTSTACK', 0, 'FROMALTSTACK', 0, // [..., pCtlLo, 0, pCtlHi, 0, pImmLo, 0, pImmHi, 0]
    'BEGIN',
      8, 'ROLL',                                              // pull pc4_k to top!
      ...dotStep(8), 'TOALTSTACK', 'TOALTSTACK',              // immHi', pImmHi' -> alt
      ...dotStep(8), 'TOALTSTACK', 'TOALTSTACK',              // immLo', pImmLo' -> alt
      ...dotStep(2), 'TOALTSTACK', 'TOALTSTACK',              // ctlHi', pCtlHi' -> alt
      ...dotStep(2), 'ROT', 'DROP',                           // [..., pCtlLo', ctlLo'] (pc consumed!)
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    FN.CANON17, 'INVOKE', 'TOALTSTACK', 'DROP',               // immHi -> alt
    FN.CANON17, 'INVOKE', 'TOALTSTACK', 'DROP',               // immLo -> alt
    FN.CANON17, 'INVOKE', 'TOALTSTACK', 'DROP',               // ctlHi -> alt
    FN.CANON17, 'INVOKE', 'NIP',                              // ctlLo on stack!
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [ctlLo, ctlHi, immLo, immHi]
  );
  sb.pick('colB'); sb.op(1, 'b4', 15 * 24, HFN.GET_PK17, 'INVOKE');
  sb.pick('b4'); sb.op(1, 'om4', HFN.ONE_M_PK, 'INVOKE');
  sb.roll('ctlLo'); sb.pick('om4'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('ctlHi'); sb.pick('b4'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'progCtlV', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('immLo'); sb.roll('om4'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('immHi'); sb.roll('b4'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'progImmV', 'ADD', FN.CANON17, 'INVOKE');

  // 4. Expand isOp[16] using fast EXPAND_EQ4_PK(col[16..19]), THEN unpack ALL 32 cols ONCE via UNP_FWD_PK + nxt[0..10]!
  sb.pick('colB'); sb.op(1, Array.from({length: 16}, (_, k) => `op${k}`), ...sliceBlob(16 * 24, 4 * 24), AFN.EXPAND_EQ4_PK, 'INVOKE');
  sb.roll('colB'); sb.op(1, Array.from({length: 32}, (_, k) => `c${k}`), HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('nxtB'); sb.op(1, Array.from({length: 11}, (_, k) => `n${k}`), HFN.UNP_FWD_PK, 'INVOKE');

  // Expand isDst[8] & isSrc[8] directly from unpacked c20..25!
  sb.pick('c20'); sb.pick('c21'); sb.pick('c22');
  sb.op(3, Array.from({length: 8}, (_, k) => `dst${k}`), AFN.EXPAND_EQ3_PK, 'INVOKE');
  sb.pick('c23'); sb.pick('c24'); sb.pick('c25');
  sb.op(3, Array.from({length: 8}, (_, k) => `src${k}`), AFN.EXPAND_EQ3_PK, 'INVOKE');

  sb.push('muxSrc', 0);
  for (let k = 7; k >= 0; k--) {
    sb.roll(`src${k}`); sb.pick(`c${k}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.op(2, 'muxSrc', 'ADD');
  }
  sb.op(1, 'muxSrc', FN.CANON17, 'INVOKE');

  sb.push('muxDst', 0);
  for (let k = 0; k < 8; k++) {
    sb.pick(`dst${k}`); sb.pick(`c${k}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.op(2, 'muxDst', 'ADD');
  }
  sb.op(1, 'muxDst', FN.CANON17, 'INVOKE');

  // 5. Horner accumulator (accepts raw < 15*P^2 directly -> ZERO redundant CANON17 before hPush!)
  sb.push('acc', 0);
  const hPush = () => {
    sb.op(1, [], 'TOALTSTACK');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.roll('acc');
    sb.op(4, 'acc', FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD');
  };

  // --- Group A: 17 boolean checks (c10, c11..25, c31) via 17-iter loop! ---
  sb.pick('c31');
  for (let k = 25; k >= 10; k--) sb.pick(`c${k}`);
  sb.roll('acc'); sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 17);
  sb.op(17 + 5, 'acc',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      // [v=4, acc=3, A0=2, A1=1, A2=0]
      4, 'ROLL', 'DUP', 'DUP', AFN.MULE_RAW, 'INVOKE', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      3, 'ROLL', 3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', 'DROP',
  );

  // --- Group B: 7 decode, ROM fetch & Register read checks ---
  mul('c19', 'c18', 'op32');
  sb.pick('op32'); sb.pick('c16'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  sb.roll('op32'); sb.pick('c17'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  // pc - (c11 + 2*c12 + ... + 16*c15)
  sb.pick('c8');
  sb.pick('c11');
  for (let b = 1; b < 5; b++) { sb.pick(`c${11 + b}`); sb.op(2, null, b, 'LSHIFTNUM', 'ADD'); }
  sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.op(2, null, HFN.SUB_PK, 'INVOKE'); hPush();

  // ctlWord - progCtlV
  sb.pick('c16');
  for (let b = 1; b < 10; b++) { sb.pick(`c${16 + b}`); sb.op(2, null, b, 'LSHIFTNUM', 'ADD'); }
  sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.roll('progCtlV'); sb.op(2, null, HFN.SUB_PK, 'INVOKE'); hPush();

  sb.pick('c26'); sb.roll('progImmV'); sb.op(2, null, HFN.SUB_PK, 'INVOKE'); hPush();
  sb.pick('c27'); sb.roll('muxDst'); sb.op(2, null, HFN.SUB_PK, 'INVOKE'); hPush();
  sb.pick('c28'); sb.roll('muxSrc'); sb.op(2, null, HFN.SUB_PK, 'INVOKE'); hPush();

  // --- Group C: 11 opcode checks (c8=pc, c9=clk, c10=halted, c26=imm, c27=valDst, c28=valSrc, c29=res, c30=aux, c31=isZero) ---
  sb.pick('c10'); om('op0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  sb.pick('c27'); sb.pick('c28'); sb.pick('c26'); sb.op(3, 'tMix', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('op0'); sb.pick('op8'); sb.pick('op10'); sb.op(3, null, 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  subR('c29', 'c27'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.pick('op1'); subR('c29', 'c27'); sb.pick('c28'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('op2'); subR('c29', 'c27'); sb.pick('c28'); sb.op(2, null, 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('op3'); sb.pick('c29'); mul('c27', 'c28'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.pick('op4'); subR('c29', 'c27'); sb.pick('c26'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('op5'); subR('c29', 'c28'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('op6'); subR('c29', 'c26'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('op7'); subR('c29', 'c31'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.pick('op12');
  subR('c29', 'c27');
  sb.pick('c30'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE'); sb.pick('tMix'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
  sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD');
  hPush();

  add('op7', 'op8', 'isZop');
  mul('isZop', 'c28'); sb.pick('c31'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  sb.pick('isZop'); mul('c28', 'c30'); om('c31'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  sb.pick('op10'); sb.pick('c28'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  sb.pick('c28'); sb.pick('c29'); sb.op(2, 'dShr', 2, 'LSHIFTNUM', FN.CANON17, 'INVOKE', HFN.SUB_PK, 'INVOKE');
  sb.pick('op11'); sb.pick('c30'); sb.pick('dShr'); sb.pick('dShr'); sb.op(2, null, '1SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', FN.MULE_PK, 'INVOKE');
  sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  mul('op11', 'c30');
  sb.pick('dShr'); sb.op(1, null, 2, 'SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('dShr'); sb.op(1, null, 3, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  sb.pick('op12'); sb.pick('c30'); sb.roll('tMix'); sb.op(1, null, 'DUP', 'DUP', FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE');
  sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  sb.pick('isZop'); sb.pick('op11'); sb.pick('op12'); sb.op(3, null, 'ADD', 'ADD', FN.CANON17, 'INVOKE', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('c30'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  om('isZop'); sb.pick('c31'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();
  sb.pick('c31'); sb.pick('c30'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); hPush();

  // --- Group D: 11 state transitions — factor `notLast` OUTSIDE 11-term Horner (-50k ops!) ---
  // Compute alpha^5 & alpha^11 directly from A0 (=== alpha_pk!)
  sb.pick('A0'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a4'); sb.pick('A0'); sb.op(2, 'a5', FN.MULE_PK, 'INVOKE');
  sb.roll('a4'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
  sb.roll('a2'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('A0'); sb.op(2, 'a11', FN.MULE_PK, 'INVOKE');

  sb.roll('acc'); sb.op(1, 'accSaved', FN.CANON17, 'INVOKE');
  sb.push('acc', 0);
  for (let k = 7; k >= 0; k--) { sb.roll(`n${k}`); sb.pick(`c${k}`); sb.roll(`dst${k}`); }
  sb.pick('c29'); sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 0); sb.push(null, 8);
  // Stack: [..., n_k(7), c_k(6), dst_k(5), res(4), A0(3), A1(2), A2(1), accD(0)] (after 1SUB TOALTSTACK)
  sb.op(24 + 6, 'acc',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      4, 'PICK', 7, 'PICK', HFN.SUB_PK, 'INVOKE',             // res - c (canon)
      6, 'ROLL', FN.MULE_PK, 'INVOKE',                        // dst * (res - c) (< P)
      6, 'ROLL', 'ADD',                                       // c + dst*(res - c) (< 2*P)
      6, 'ROLL', 'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', 'ADD', // accD*al + (n - (...) + 2*P)
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', 'TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK',
  );
  sb.pick('c8'); sb.op(1, 'pc1', '1ADD', FN.CANON17, 'INVOKE');
  sb.roll('n8');
  subR('pc1', 'op0');
  sb.pick('op8'); om('c31'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sub('c26', 'pc1'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.op(2, null, 'ADD');
  sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD');
  hPush();
  sb.drop('pc1');
  sb.roll('n9'); sb.pick('c9'); sb.op(2, null, '1ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); hPush();
  sb.roll('n10'); sb.pick('op0'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); hPush();
  sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('notLast'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('accSaved'); sb.pick('a11'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'accSaved', 'ADD', FN.CANON17, 'INVOKE');

  // --- Group E: 11 `isFirst` + 5 `isLast` boundary constraints — factor `isFirst` & `isLast` OUTSIDE Horner (-55k ops!) ---
  sb.push('acc', 0);
  sb.roll('stIn');
  sb.op(1, ['si0', 'si1', 'si2', 'si3'], 'BEGIN', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP');
  for (let k = 0; k < 4; k++) {
    sb.pick(`c${k}`); sb.roll(`si${k}`); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); hPush();
  }
  for (const nm of ['c4', 'c5', 'c6', 'c7', 'c8', 'c9', 'c10']) {
    sb.pick(nm); hPush();
  }
  sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('isFirst'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('accSaved'); sb.roll('a11'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'accSaved', 'ADD', FN.CANON17, 'INVOKE');

  sb.push('acc', 0);
  sb.roll('stOut');
  sb.op(1, ['so0', 'so1', 'so2', 'so3'], 'BEGIN', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP');
  for (let k = 0; k < 4; k++) {
    sb.pick(`c${k}`); sb.roll(`so${k}`); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'ADD'); hPush();
  }
  om('op0'); hPush();
  sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('isLast'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('accSaved'); sb.roll('a5'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'acc', 'ADD');

  // Final result: isWit * canon(acc) -> 24 B!
  sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.roll('isWit'); sb.op(2, 'res24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  const nRem = sb.frame.length - 1;
  sb.op(nRem + 1, ['res24'],
    'TOALTSTACK',
    nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
  );

  const raw = asm(...sb.finish());
  const wrapped = asm(raw, 98, 'DEFINE');
  if (!compact) return wrapped;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds, 98, 99]);
  return compactProgram(wrapped, {minSave: 2, maxOutlines: 180, pinnedIds: pinned}).bytecode;
}

// ========================================================================= 2. EVAL_INPUB_A
// Stack in:  [innerChal(2808B)]
// Stack out: [tShift24 || sigCol24 || sigNext24 || w0_24] (96 B)
export function buildEvalInPubABody({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const sb = new StackBuilder(['ic']);

  // (a) tShiftPub = evalShiftTInner(r_zc[7], r_sh[7]) -> 24B (reuses FN.EVAL_SHIFT_T_13 on 6 bits = -180k ops & -70 B!)
  sb.pick('ic'); sb.op(1, 'rzc6', ...sliceBlob(OFF_R_ZC, 144));
  sb.pick('ic'); sb.op(1, 'rsh6', ...sliceBlob(OFF_R_SH, 144));
  sb.roll('rzc6'); sb.roll('rsh6');
  sb.op(2, 'inc6', FN.EVAL_SHIFT_T_13, 'INVOKE', ...pk24To17);
  sb.pick('ic'); sb.op(1, null, OFF_R_ZC + 144, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, null, OFF_R_SH + 144, HFN.GET_PK17, 'INVOKE');
  sb.op(2, null, AFN.EQ1_PK, 'INVOKE');
  sb.roll('inc6'); sb.op(2, 'tShift24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  // (b) w0Pub = evalW0Minivm(zFull[13], r_zc[7], r_sh[7], gamma_col, beta_sh, eta) using 3-bit factored eq3_lo/eq3_hi!
  sb.pick('ic'); sb.op(1, 'zFull', ...sliceBlob(OFF_ZFULL, 312));
  sb.pick('ic'); sb.op(1, 'gCol', OFF_GAMMA_COL, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'bSh', OFF_BETA_SH, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'eta', OFF_ETA, HFN.GET_PK17, 'INVOKE');

  sb.pick('zFull'); sb.op(1, null, ...sliceBlob(8 * 24, 5 * 24));
  sb.pick('gCol');
  sb.op(2, 'colWG',
    1, 'ROT', 'ROT',
    'BEGIN',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      ...pk24To17, 'DUP', HFN.ONE_M_PK, 'INVOKE',
      'SWAP', 2, 'PICK', FN.MULE_PK, 'INVOKE', HFN.ADD_PK, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE', 'SWAP',
      'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'SWAP',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  const getZ = (i, name = null) => { sb.pick('zFull'); sb.op(1, name, i * 24, HFN.GET_PK17, 'INVOKE'); };
  getZ(8, 'z8'); getZ(9, 'z9'); getZ(10, 'z10'); getZ(11, 'z11'); getZ(12, 'z12');
  sb.pick('bSh'); sb.op(1, 'b2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('bSh'); sb.pick('b2'); sb.op(2, 'b3', FN.MULE_PK, 'INVOKE');
  sb.pick('b2'); sb.op(1, 'b4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('b4'); sb.op(1, 'b8', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('z8'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.pick('bSh'); sb.pick('z8'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('z9'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.roll('b2'); sb.pick('z9'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.op(2, 'p01', FN.MULE_PK, 'INVOKE');
  sb.pick('z10'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.roll('b4'); sb.pick('z10'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE'); sb.op(2, 'p2', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('z12'); sb.op(1, 'om12', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z11'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.pick('om12'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('p01'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('p2'); sb.op(2, 'lo8', FN.MULE_PK, 'INVOKE');
  sb.roll('b8'); sb.roll('z10'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('z11'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('om12'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('p01'); sb.roll('b3'); sb.roll('z8'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.roll('z9'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('lo8'); sb.op(2, 'colWB', 'ADD', FN.CANON17, 'INVOKE');

  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_R_ZC, 168));
  sb.pick('zFull'); sb.op(1, null, ...sliceBlob(24, 168));
  sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
  sb.roll('colWG'); sb.op(2, 'w1', AFN.MULE_RAW, 'INVOKE');

  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_R_SH, 168));
  sb.pick('zFull'); sb.op(1, null, ...sliceBlob(24, 168));
  sb.op(2, null, FN.EVAL_EQ, 'INVOKE');
  sb.roll('colWB'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('eta'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('w1'); sb.op(2, 'wSum', 'ADD', FN.CANON17, 'INVOKE');
  getZ(0, 'z0'); sb.roll('wSum'); sb.pick('z0'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  sb.op(2, 'witPart', FN.MULE_PK, 'INVOKE');

  getZ(3); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
  getZ(4); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  getZ(5); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, 'midZero', FN.MULE_PK, 'INVOKE');

  getZ(1, 'z1'); getZ(2, 'z2');
  sb.pick('z1'); sb.op(1, 'om1', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z2'); sb.op(1, 'om2', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('om1'); sb.pick('om2'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('z1'); sb.roll('om2'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(1, null, X_PK, AFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.roll('om1'); sb.roll('z2'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(1, null, X2_PK, AFN.MULE_RAW, 'INVOKE'); sb.op(2, 'laneW', 'ADD', FN.CANON17, 'INVOKE');

  sb.pick('eta'); sb.op(1, 'eta2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('eta2'); sb.pick('eta'); sb.op(2, 'eta3', FN.MULE_PK, 'INVOKE');
  sb.pick('eta3'); sb.pick('eta'); sb.op(2, 'eta4', FN.MULE_PK, 'INVOKE');
  sb.pick('eta4'); sb.roll('eta'); sb.op(2, 'eta5', FN.MULE_PK, 'INVOKE');

  // 3-bit factored eq6 = eq3_hi(z[9..11]) * eq3_lo(z[6..8])! (Keep z6,z7,z8 for tensor-product zcR!)
  getZ(6, 'z6'); getZ(7, 'z7'); getZ(8, 'z8');
  sb.pick('z6'); sb.pick('z7'); sb.pick('z8');
  sb.op(3, Array.from({length: 8}, (_, k) => `el${k}`), AFN.EXPAND_EQ3_PK, 'INVOKE');
  getZ(9); getZ(10); getZ(11);
  sb.op(3, Array.from({length: 8}, (_, k) => `eh${k}`), AFN.EXPAND_EQ3_PK, 'INVOKE');
  sb.drop('zFull');

  sb.pick('eh0'); sb.pick('el0'); sb.op(2, 'e0', FN.MULE_PK, 'INVOKE');
  sb.pick('el0'); sb.op(1, 'omEl0', HFN.ONE_M_PK, 'INVOKE');

  // sumSh14 = eh0*(1 - el0) + eh1*(1 - el7)
  sb.pick('eh0'); sb.pick('omEl0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.pick('eh1'); sb.pick('el7'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'sumSh14', 'ADD', FN.CANON17, 'INVOKE');

  // shR = e0 + eh0*(el1*r0 + el2*r0^2 + el3*r1 + el4*r1^2 + el5*r2 + el6*r2^2 + el7*r3)
  //          + eh1*(el0*r3^2 + el1*r4 + el2*r4^2 + el3*r5 + el4*r5^2 + el5*r6 + el6*r6^2)
  sb.pick('ic'); sb.op(1, Array.from({length: 7}, (_, i) => `rs${i}`), ...sliceBlob(OFF_R_SH, 168), HFN.UNP_FWD_PK, 'INVOKE');
  for (let i = 0; i < 7; i++) { sb.pick(`rs${i}`); sb.op(1, `rsq${i}`, 'DUP', FN.MULE_PK, 'INVOKE'); }
  // hi=0 bucket (7 MULE_RAW < 105*P^2 -> 1 CANON17!)
  const shTerms0 = [['el1', 'rs0'], ['el2', 'rsq0'], ['el3', 'rs1'], ['el4', 'rsq1'], ['el5', 'rs2'], ['el6', 'rsq2'], ['el7', 'rs3']];
  for (let j = 0; j < 7; j++) {
    sb.pick(shTerms0[j][0]); sb.roll(shTerms0[j][1]); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    if (j > 0) sb.op(2, null, 'ADD');
  }
  sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('eh0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  // hi=1 bucket (7 MULE_RAW < 105*P^2 -> 1 CANON17!)
  const shTerms1 = [['el0', 'rsq3'], ['el1', 'rs4'], ['el2', 'rsq4'], ['el3', 'rs5'], ['el4', 'rsq5'], ['el5', 'rs6'], ['el6', 'rsq6']];
  for (let j = 0; j < 7; j++) {
    sb.pick(shTerms1[j][0]); sb.roll(shTerms1[j][1]); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    if (j > 0) sb.op(2, null, 'ADD');
  }
  sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('eh1'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD'); sb.pick('e0'); sb.op(2, 'shR', 'ADD', FN.CANON17, 'INVOKE');

  // shAcc = eta4*(128*e0 + 64*sumSh14) + eta5*shR
  sb.pick('e0'); sb.op(1, null, 7, 'LSHIFTNUM');
  sb.roll('sumSh14'); sb.op(2, null, 6, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('eta4'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('shR'); sb.roll('eta5'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'shAcc', 'ADD', FN.CANON17, 'INVOKE');

  // sumZc56 = 1 - e0 - eh7*(1 - el0)
  sb.pick('e0'); sb.pick('eh7'); sb.roll('omEl0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE', HFN.ONE_M_PK, 'INVOKE');
  sb.renameTop(1, ['sumZc56']);

  // zcR via exact tensor product (el0 + sum_{d=1..7} el_d*r^d = (omZ6+z6*r)*(omZ7+z7*r^2)*(omZ8+z8*r^4))!
  //   zcR = sum_{i=0..6} eh_i*prod_i + el0*(eh_0 + eh_7 - 1 + sum_{i=0..6} eh_{i+1}*r_i^8)
  //   7-iter loop cuts ~150k ops AND ~300 B on blob_inpubA!
  for (let l = 7; l >= 1; l--) sb.drop(`el${l}`);
  sb.pick('eh0'); sb.pick('eh7'); sb.op(2, null, 'ADD', FN.P_PK, 'INVOKE', 'ADD', '1SUB', FN.CANON17, 'INVOKE');
  sb.renameTop(1, ['r8Acc']);                                 // init r8Acc = eh0 + eh7 - 1
  sb.push('zcR', 0);
  sb.pick('z6'); sb.op(1, 'omZ6', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z7'); sb.op(1, 'omZ7', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('z8'); sb.op(1, 'omZ8', HFN.ONE_M_PK, 'INVOKE');
  sb.roll('z6'); sb.op(1, ['Z6_0', 'Z6_1', 'Z6_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('z7'); sb.op(1, ['Z7_0', 'Z7_1', 'Z7_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('z8'); sb.op(1, ['Z8_0', 'Z8_1', 'Z8_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.roll('r8Acc'); sb.roll('zcR');
  sb.pick('ic'); sb.op(1, 'rzBlob', ...sliceBlob(OFF_R_ZC, 168));
  for (let i = 0; i < 8; i++) sb.roll(`eh${i}`);              // eh7 on top -> 8x TOALTSTACK puts eh0 on top of alt!
  sb.op(23, ['r8Acc', 'zcR'],
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'SWAP', ...pk24To17,
      'DUP', 13, 'PICK', 13, 'PICK', 13, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 16, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'DUP', 11, 'PICK', 11, 'PICK', 11, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 16, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'DUP', 8, 'PICK', 8, 'PICK', 8, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 15, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      'ROT', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', AFN.MULE_RAW, 'INVOKE', 3, 'ROLL', 'ADD',
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', AFN.MULE_RAW, 'INVOKE', 3, 'ROLL', 'ADD',
      'SWAP', 'ROT', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.roll('r8Acc'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.roll('el0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('zcR'); sb.op(2, 'zcR', 'ADD', FN.CANON17, 'INVOKE');

  // zcAcc = eta2*(128*e0 + 64*sumZc56) + eta3*zcR
  sb.roll('e0'); sb.op(1, null, 7, 'LSHIFTNUM');
  sb.roll('sumZc56'); sb.op(2, null, 6, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('eta2'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('zcR'); sb.roll('eta3'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'zcAcc', 'ADD', FN.CANON17, 'INVOKE');

  // w0_24 = witPart + z0 * midZero * laneW * (om12*zcAcc + z12*shAcc)
  sb.roll('om12'); sb.roll('zcAcc'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('z12'); sb.roll('shAcc'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('laneW'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('midZero'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('z0'); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
  sb.roll('witPart'); sb.op(2, 'w0_24', 'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  // (c) sigColPub (768 B = 4 x 192 B chunked!) & sigNextPub (264 B) — chunking 768 B saves ~200k ops!
  const revHornerChunked = (chunkBytes) => [
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', chunkBytes, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK',
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT',
        'SWAP', 'TOALTSTACK', ...pk24To17, 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  ];
  const revHornerLoop = [
    3, 'ROLL', 'TOALTSTACK', 0,
    'BEGIN',
      'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', ...pk24To17, 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
  ];
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_COL_EVAL, 768));
  sb.roll('gCol'); sb.op(1, ['G0', 'G1', 'G2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.op(4, 'sigCol24', ...revHornerChunked(192));

  sb.roll('ic'); sb.op(1, null, ...sliceBlob(OFF_NEXT_EVAL, 264));
  sb.roll('bSh'); sb.op(1, ['B0', 'B1', 'B2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.op(4, 'sigNext24', ...revHornerLoop);

  // Output 96 B: tShift24 || sigCol24 || sigNext24 || w0_24
  sb.roll('tShift24'); sb.roll('sigCol24'); sb.op(2, null, 'CAT');
  sb.roll('sigNext24'); sb.op(2, null, 'CAT');
  sb.roll('w0_24'); sb.op(2, 'out96', 'CAT');
  if (sb.frame.length !== 1) throw new Error(`buildEvalInPubABody leftover: [${sb.frame.join(', ')}]`);

  const raw = asm(...sb.finish());
  const wrapped = asm(raw, entryId, 'DEFINE');
  if (!compact) return wrapped;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds, entryId, 98, 99]);
  return compactProgram(wrapped, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, skipLoops: false}).bytecode;
}

// ========================================================================= 3. EVAL_INPUB_B
// Stack in:  [innerChal(2808B), w0_24(24B)]
// Stack out: [clExp_24] (24 B! `sum_w0` is verified directly inside Outer AIR Part A1a!)
export function buildEvalInPubBBody({compact = true, reservedIds = new Set()} = {}) {
  const sb = new StackBuilder(['ic', 'w0_24']);

  // (a) wOodPub = gamma_0 * evalEqPowEF(ood_z1(24B), z1(192B)) -> pk17
  sb.pick('ic'); sb.op(1, 'g0', OFF_GAMMA_0, HFN.GET_PK17, 'INVOKE');
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_OOD_Z1, 24));
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_Z1, 192));
  sb.op(2, null, HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17);
  sb.roll('g0'); sb.op(2, 'wOod', FN.MULE_PK, 'INVOKE');

  // (b) fFinPub = evalFinalMle(a_final_in(384B), alphas_fin(96B)) -> pk17
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_AFINAL, 384));
  sb.pick('ic'); sb.op(1, null, ...sliceBlob(OFF_AFIN_PT, 96));
  sb.op(2, 'fFin', FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17);

  // (c) clExp = fFin * (w0 + wOod + ch.sum_w0)
  sb.roll('ic'); sb.op(1, 'sumW0', OFF_SUM_W0, HFN.GET_PK17, 'INVOKE');
  sb.roll('w0_24'); sb.op(1, null, ...pk24To17);
  sb.roll('wOod'); sb.op(2, null, 'ADD');
  sb.roll('sumW0'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('fFin'); sb.op(2, 'clExp24', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  if (sb.frame.length !== 1) throw new Error(`buildEvalInPubBBody leftover: [${sb.frame.join(', ')}]`);

  const raw = asm(...sb.finish());
  const wrapped = asm(raw, 98, 'DEFINE');
  if (!compact) return wrapped;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds, 98, 99]);
  return compactProgram(wrapped, {minSave: 2, maxOutlines: 180, pinnedIds: pinned}).bytecode;
}
