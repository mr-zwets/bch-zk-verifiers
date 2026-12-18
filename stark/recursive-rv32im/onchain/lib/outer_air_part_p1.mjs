// Compact CashVM (BCH-2026) Parts P1a & P1b of REC3-RV32IM-v1 Outer Recursive AIR (Trees Region, 129 constraints):
//   - P1a (58 constraints): Tree 0 (T0_INIT, cap/y keep, stack-direct CRT fold_k6_linear, 3-ary Merkle l=0..12, Root Row)
//   - P1b (71 constraints): Tree 1 (T1_AFIN + a_final(u), T1_INIT, cap/y keep, stack-direct CRT fold_k5_linear,
//       fold_acc==0, 3-ary Merkle l=0..12, Root Row)
//   - (Global acc_s0 12 constraints live at the start of Part P2 -> balances op-costs cleanly across inputs!)
//   - Both call shared helpers in blob_airK (AFN 70..97) -> ZERO duplication across P1a & P1b!
//   - Stack in:  [outEvals(2304B), rZc(312B), innerChal(5069B), alpha_24B]
//   - Stack out: [p1a_24B] / [p1b_24B]
import {asm} from './asm.mjs';
import {
  fInv, fMul, fPow, twoAdicGen, bitrev, u64le,
} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN, StackBuilder} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS} from './outer_air_kernels.mjs';
import {
  DOMAIN_LEAF, LOG_N0_IN, LOG_N1_IN, MERKLE3_DEPTH,
  LEAF0_IN_ELEMS, LEAF1_IN_ELEMS, SALT_IN_ELEMS,
} from './outer_air_ref.mjs';
import {IC_OFF, RV32_Q0, RV32_Q1} from './rv32im_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const INV_64 = fInv(64n);
const INV_32 = fInv(32n);

const makeRotBlobRev = (logK) => {
  const pairs = 1 << (logK - 1);
  const wInv = fInv(twoAdicGen(logK));
  return Uint8Array.from(Buffer.concat(
    Array.from({length: pairs}, (_, m) => u64le(fPow(wInv, bitrev(pairs - 1 - m, logK - 1)))),
  ));
};
const ROT_K6_L0_REV = makeRotBlobRev(6); // 32 * 8 = 256 B (m = 31..0 for stack-direct pop!)

const buildMerkleTables = (logN) => {
  const wInv = fInv(twoAdicGen(logN));
  const g = [], g2 = [], p3 = [];
  let c = wInv, pw = 1n;
  for (let l = 0; l < MERKLE3_DEPTH; l++) {
    g.push(c); g2.push(fMul(c, c)); p3.push(pw);
    c = fMul(fMul(c, c), c);
    pw = fMul(pw, 3n);
  }
  return {
    g0: g[0], g20: g2[0],
    tbl288: Uint8Array.from(Buffer.concat(
      Array.from({length: 12}, (_, i) => Buffer.concat([u64le(g[i + 1]), u64le(g2[i + 1]), u64le(p3[i + 1])])),
    )),
  };
};
const MT0 = buildMerkleTables(LOG_N0_IN);
const MT1 = buildMerkleTables(LOG_N1_IN);

const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};

// Shared helper: root 5-limb check (om5[k] + cur[16+k] - rt_in[k]) * selRt -> factored batch of 5!
function emitRoot5BatchClean(sb, rtOff, selName) {
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.pick('om5');
  sb.pick('oe'); sb.op(1, null, 16 * 24, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP');
  sb.pick('ic'); sb.op(1, null, rtOff, 'SPLIT', 'NIP', 40, 'SPLIT', 'DROP');
  sb.roll('a1');
  sb.op(4, ['a1', 'b5'],
    0,
    'BEGIN',
      4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'ADD',
      3, 'ROLL', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'SUB', FN.P_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',
      AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'ROT', 'SWAP',
      4, 'ROLL', 4, 'ROLL',
      2, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'TOALTSTACK', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.push('acc', 'FROMALTSTACK');
  sb.pick(selName); sb.roll('b5'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');
}

// ========================================================================= Part P1a: Tree 0 (58 constraints)
export function buildOuterAirPartP1a({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  const sb = new StackBuilder(['oe', 'preOutMe', 'rzc', 'ic', 'a24']);
  sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
  sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
  sb.push('acc', 0);

  sb.pick('rzc'); sb.op(1, ['eq4', 'eq3'], 168, 'SPLIT', 'DROP', AFN.EXPAND_EQ43_BLOBS, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'om7', 168, HFN.GET_PK17, 'INVOKE', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'r12', 288, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(1, 'b015', HFN.ONE_M_PK, 'INVOKE');
  // Only need eq4Hi[0..3] (NO 16-item PK17_TO_24 loop!)
  sb.roll('rzc'); sb.op(1, ['e0h', 'e1h', 'e2h', 'e3h'],
    192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',
  );
  sb.roll('e0h'); sb.roll('e1h'); sb.op(2, null, 'ADD');
  sb.roll('e2h'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('r12'); sb.op(2, 'b1618', FN.MULE_PK, 'INVOKE');
  sb.roll('e3h'); sb.roll('r12'); sb.op(2, 'e19', FN.MULE_PK, 'INVOKE');
  sb.roll('b015'); sb.roll('e19'); sb.op(2, null, HFN.ADD_PK, 'INVOKE');
  sb.roll('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('b1618'); sb.op(2, 't0Half', 'ADD', FN.CANON17, 'INVOKE');

  sb.pick('outMeB'); sb.op(1, 'om5', 120, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'nxt11B', 64 * 24, 'SPLIT', 'NIP', 11 * 24, 'SPLIT', 'DROP');

  const pushC = (cName) => { sb.roll('a1'); sb.roll('acc'); sb.roll(cName); sb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
  const pushB = (cName) => { sb.roll('a1'); sb.roll('bAcc'); sb.roll(cName); sb.op(3, ['a1', 'bAcc'], AFN.H_STEP, 'INVOKE'); };
  const getOE = (idx, name = null) => { sb.pick('oe'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };

  for (let c = 0; c < 6; c++) {
    sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 5 * c);
    sb.op(3, ['eq4', 'eq3', null], AFN.GET_EQ7, 'INVOKE');
    sb.pick('t0Half'); sb.op(2, `sc0_${c}`, FN.MULE_PK, 'INVOKE');
  }
  sb.pick('sc0_1');
  for (let c = 2; c < 6; c++) { sb.pick(`sc0_${c}`); sb.op(2, null, 'ADD'); }
  sb.op(1, 'sc0Rest', FN.CANON17, 'INVOKE');
  sb.pick('sc0_0'); sb.pick('sc0Rest'); sb.op(2, 'sc0All', HFN.ADD_PK, 'INVOKE');

  // T0_INIT (10 constraints, factored by sc0_0)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK'); sb.push('bAcc', 0);
  for (let k = 0; k < 5; k++) {
    getOE(25 + k); getOE(24 + k); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
    sb.op(2, 'ck', HFN.SUB_PK, 'INVOKE'); pushB('ck');
  }
  getOE(64 + 11); sb.op(1, 'ck', DOMAIN_LEAF, HFN.SUB_PK, 'INVOKE'); pushB('ck');
  getOE(64 + 12); sb.op(1, 'ck', LEAF0_IN_ELEMS + SALT_IN_ELEMS, HFN.SUB_PK, 'INVOKE'); pushB('ck');
  for (let i = 13; i <= 15; i++) { getOE(64 + i, 'ck'); pushB('ck'); }
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('sc0_0'); sb.roll('bAcc'); sb.pick('a1'); sb.op(1, null, 10, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // Cap preservation (5) via AFN.DIFF_BLOB_BATCH
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1');
  sb.pick('oe'); sb.op(1, null, (64 + 11) * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.roll('outMeB'); sb.op(1, null, 11 * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.op(3, ['a1', 'bCap'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('sc0Rest'); sb.roll('bCap'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // y0..y5 keep (6) via AFN.DIFF_BLOB_BATCH
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1');
  sb.pick('oe'); sb.op(1, null, (64 + 24) * 24, 'SPLIT', 'NIP', 6 * 24, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, null, 24 * 24, 'SPLIT', 'NIP', 6 * 24, 'SPLIT', 'DROP');
  sb.op(3, ['a1', 'bY'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('sc0All'); sb.roll('bY'); sb.pick('a1'); sb.op(1, null, 6, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // fold_k6_linear (100% STACK-DIRECT: ZERO PK17_TO_24/PK24_17/CAT/SPLIT across all 6 levels & 3 CRT lanes!)
  sb.pick('ic'); sb.op(1, null, IC_OFF.ALPHAS0, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, null, 24 * 24, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP');
  sb.op(2, ['k6c0', 'k6c1', 'k6c2'], AFN.MAKE_CRT_COEFFS, 'INVOKE');
  sb.roll('k6c0'); sb.roll('k6c1'); sb.op(2, null, 'CAT'); sb.roll('k6c2'); sb.op(2, 'k6cAll', 'CAT');

  sb.roll('nxt11B'); sb.roll('sc0_0'); sb.op(2, Array.from({length: 11}, (_, i) => `v${i}`), AFN.SCALE_STK, 'INVOKE');
  for (let c = 1; c <= 4; c++) {
    sb.pick('deltaMeB'); sb.roll(`sc0_${c}`);
    sb.op(2, Array.from({length: 11}, (_, i) => `v${11 * c + i}`), AFN.SCALE_STK, 'INVOKE');
  }
  sb.roll('deltaMeB'); sb.op(1, null, 9 * 24, 'SPLIT', 'DROP');
  sb.roll('sc0_5'); sb.op(2, Array.from({length: 9}, (_, i) => `v${55 + i}`), AFN.SCALE_STK, 'INVOKE');

  // Shared Level 0: pop 32 pairs (m=31..0) -> push [sum_0, drot_0, ..., sum_31, drot_31] onto stack (NO 24B pack!)
  sb.push(null, ROT_K6_L0_REV);
  sb.op(65, Array.from({length: 64}, (_, i) => `sd${i}`),
    'BEGIN',
      8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'ROT', 'ROT',
      '2DUP', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',      // alt: [sum_m, rRem, ...]
      'SWAP', FN.P_PK, 'INVOKE', 'ADD', 'SWAP', 'SUB',
      'SWAP', 'MUL', FN.CANON17, 'INVOKE',                    // [drot_m]
      'FROMALTSTACK', 'FROMALTSTACK',                         // [drot_m(2), sum_m(1), rRem(0)]
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',              // alt: [sum_m, drot_m, ...] | [rRem(0)]
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
    64, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 3 CRT lanes directly from [sum_0, drot_0, ..., sum_31, drot_31] on stack -> AFN.BF_K5!
  sb.roll('k6cAll');
  sb.op(65, ['f6e0', 'f6e1', 'f6e2'],
    'BEGIN',
      144, 'SPLIT', 'TOALTSTACK',                             // alt: [k6Rem, f6e...]
      24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',       // alt: [c15, k6Rem, ...] | [sum_0..drot_31, c0]
      64,                                                     // [sum_0(65), drot_0(64), ..., drot_31(2), c0(1), idx=64(0)]
      'BEGIN',
        'DUP', 'PICK', 2, 'PICK', HFN.MULE_RAW, 'INVOKE',     // c0 * drot_m
        'OVER', 2, 'ADD', 'PICK', 'ADD', FN.CANON17, 'INVOKE', // sum_m + c0*drot_m = a_m
        'ROT', 'ROT', '1SUB',                                 // [..., a_m, c0, idx-1]
        'DUP', 32, 'NUMEQUAL',
      'UNTIL',
      '2DROP',                                                // [sum_0..drot_31, a_0..a_31]
      'FROMALTSTACK', INV_64, AFN.BF_K5, 'INVOKE',            // [sum_0..drot_31, f6ej]
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                   // alt: [f6ej, ...] | [sum_0..drot_31, k6Rem]
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
    32, 'BEGIN', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
  );
  sb.roll('f6e0'); sb.roll('f6e1'); sb.roll('f6e2');
  sb.op(3, ['fc0', 'fc1', 'fc2'], AFN.CRT_INV, 'INVOKE');

  // lhsFold - foldContrib (3 constraints)
  for (let j = 0; j < 3; j++) {
    getOE(64 + 16 + j); sb.pick('sc0All'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    getOE(16 + j); sb.pick('sc0Rest'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.op(2, null, 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll(`fc${j}`); sb.op(2, 'cf', HFN.SUB_PK, 'INVOKE'); pushC('cf');
  }
  sb.drop('sc0All'); sb.drop('sc0Rest');

  // Tree 0 3-ary Merkle levels l=0..12 (27 constraints via AFN.MERKLE3_PART!)
  sb.roll('a1'); sb.roll('acc'); sb.roll('oe'); sb.roll('om5'); sb.roll('t0Half');
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 30);
  sb.push(null, MT0.g0); sb.push(null, MT0.g20); sb.push(null, MT0.tbl288);
  sb.op(11, ['a1', 'acc'], AFN.MERKLE3_PART, 'INVOKE');
  sb.drop('ic');

  sb.drop('a1');
  sb.roll('acc'); sb.op(1, 'p1a_24', HFN.PK17_TO_24, 'INVOKE');
  if (sb.frame.length !== 1) throw new Error(`buildOuterAirPartP1a leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...reservedIds, entryId, 98, 99,
  ]);
  return compactProgram(raw, {pinnedIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}

// ========================================================================= Part P1b: Tree 0 Root (7) + Tree 1 Leaf/Afin/Fold (34) = 41 constraints
export function buildOuterAirPartP1b({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  const sb = new StackBuilder(['oe', 'preOutMe', 'rzc', 'ic', 'a24']);
  sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
  sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
  sb.push('acc', 0);

  sb.pick('rzc'); sb.op(1, ['eq4', 'eq3'], 168, 'SPLIT', 'DROP', AFN.EXPAND_EQ43_BLOBS, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'r7', 168, HFN.GET_PK17, 'INVOKE');
  sb.pick('r7'); sb.op(1, 'om7', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'r12', 288, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(1, 'b015', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('b015'); sb.pick('r7'); sb.op(2, 't1Half', FN.MULE_PK, 'INVOKE');
  sb.pick('ic'); sb.op(1, 'q0B', IC_OFF.Q0_IDX, 'SPLIT', 'NIP', RV32_Q0 * 3, 'SPLIT', 'DROP');
  // Expand eq4Hi[0..15] directly on stack, compute q0Lo = sum_{i=0..15} eq4Hi[i] * q0[22-i] WITHOUT packing 16x24B,
  // and keep eq4Hi[0..3] for e16..e19! (Saves 16 PK17_TO_24 + 20 PK24_17 = ~500k ops!)
  sb.pick('q0B'); sb.roll('rzc');
  sb.op(2, ['q0Lo', 'eq0h', 'eq1h', 'eq2h', 'eq3h'],
    'SWAP', 21, 'SPLIT', 'NIP', 'SWAP',                       // [q0Tail(48B), rzc]
    192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
    // Stack: [q0Tail(16), e0(15), e1(14), ..., e15(0)]
    12, 'PICK', 'TOALTSTACK',                                 // alt: [e3]
    13, 'PICK', 'TOALTSTACK',                                 // alt: [e2, e3]
    14, 'PICK', 'TOALTSTACK',                                 // alt: [e1, e2, e3]
    15, 'PICK', 'TOALTSTACK',                                 // alt: [e0, e1, e2, e3]
    16, 'ROLL', 0,                                            // [e0..e15, q0Tail, acc=0]
    'BEGIN',
      // Stack: [..., e_k(2), qRem(1), acc(0)]
      'SWAP', 3, 'SPLIT', 'TOALTSTACK',                       // alt: [qRest, ...] | [..., e_k(2), acc(1), q3(0)]
      B0, 'CAT', 'BIN2NUM',
      'ROT', 'MUL', 'ADD',                                    // [..., acc']
      'FROMALTSTACK', 'SWAP',                                 // [..., qRest, acc']
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'NIP', FN.CANON17, 'INVOKE',                              // [q0Lo]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [q0Lo, eq0h, eq1h, eq2h, eq3h]
  );
  for (let j = 0; j < 4; j++) {
    sb.roll(`eq${j}h`); sb.pick('r12'); sb.op(2, `e${16 + j}`, FN.MULE_PK, 'INVOKE');
  }
  sb.drop('r12');
  sb.pick('e16'); sb.pick('e17'); sb.op(2, null, 'ADD');
  sb.pick('e18'); sb.op(2, 'b1618', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('b015'); sb.pick('e19'); sb.op(2, null, HFN.ADD_PK, 'INVOKE');
  sb.pick('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('b1618'); sb.op(2, 't0Half', 'ADD', FN.CANON17, 'INVOKE');

  sb.pick('outMeB'); sb.op(1, 'om5', 120, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'nxt11B', 64 * 24, 'SPLIT', 'NIP', 11 * 24, 'SPLIT', 'DROP');

  const pushC = (cName) => { sb.roll('a1'); sb.roll('acc'); sb.roll(cName); sb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
  const pushB = (cName) => { sb.roll('a1'); sb.roll('bAcc'); sb.roll(cName); sb.op(3, ['a1', 'bAcc'], AFN.H_STEP, 'INVOKE'); };
  const getOE = (idx, name = null) => { sb.pick('oe'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };

  // Tree 0 Root Row (off7 = 95, 7 constraints)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 95);
  sb.op(3, ['eq4', 'eq3', 'e95'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('t0Half'); sb.pick('e95'); sb.op(2, 'selRt0', FN.MULE_PK, 'INVOKE');
  emitRoot5BatchClean(sb, IC_OFF.RT0_IN, 'selRt0');
  sb.drop('om5');
  sb.roll('q0Lo'); sb.roll('b015'); sb.op(2, 'sOm', FN.MULE_PK, 'INVOKE');
  for (const [eNm, j] of [['e16', 6], ['e17', 4], ['e18', 2], ['e19', 0]]) {
    sb.pick(eNm);
    sb.pick('q0B'); sb.op(1, null, ...(j > 0 ? [3 * j, 'SPLIT', 'NIP'] : []), 3, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM');
    sb.op(2, null, 'MUL'); sb.roll('sOm'); sb.op(2, 'sOm', 'ADD');
  }
  sb.roll('sOm'); sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.roll('om7'); sb.op(2, 'q0PubW', HFN.MULE_RAW, 'INVOKE');
  sb.push('sR7', 0);
  for (const [eNm, j] of [['e16', 5], ['e17', 3], ['e18', 1]]) {
    sb.roll(eNm);
    sb.pick('q0B'); sb.op(1, null, 3 * j, 'SPLIT', 'NIP', 3, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM');
    sb.op(2, null, 'MUL'); sb.roll('sR7'); sb.op(2, 'sR7', 'ADD');
  }
  sb.drop('q0B'); sb.drop('e19');
  sb.roll('sR7'); sb.op(1, null, FN.CANON17, 'INVOKE');
  sb.roll('r7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('q0PubW'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('e95'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  getOE(26); sb.pick('selRt0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'cq0', 'SWAP', 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD'); pushC('cq0');
  getOE(25); getOE(24); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.roll('selRt0'); sb.op(2, 'cy0eq', HFN.MULE_RAW, 'INVOKE'); pushC('cy0eq');

  // selAfin = t1Half * eq7[0], selCh1[c] = t1Half * eq7[1+5c] (c=0..8)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 0);
  sb.op(3, ['eq4', 'eq3', null], AFN.GET_EQ7, 'INVOKE');
  sb.pick('t1Half'); sb.op(2, 'selAfin', FN.MULE_PK, 'INVOKE');
  for (let c = 0; c < 9; c++) {
    sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 1 + 5 * c);
    sb.op(3, ['eq4', 'eq3', null], AFN.GET_EQ7, 'INVOKE');
    sb.pick('t1Half'); sb.op(2, `sc1_${c}`, FN.MULE_PK, 'INVOKE');
  }
  sb.pick('sc1_1');
  for (let c = 2; c < 9; c++) { sb.pick(`sc1_${c}`); sb.op(2, null, 'ADD'); }
  sb.op(1, 'sc1Rest', FN.CANON17, 'INVOKE');
  sb.pick('sc1_0'); sb.pick('sc1Rest'); sb.op(2, 'sc1All', HFN.ADD_PK, 'INVOKE');

  // T1_AFIN (15 constraints, factored by selAfin!)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK'); sb.push('bAcc', 0);
  for (let k = 0; k < 4; k++) {
    getOE(25 + k); getOE(24 + k); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
    sb.op(2, 'ck', HFN.SUB_PK, 'INVOKE'); pushB('ck');
  }
  for (let k = 0; k < 8; k++) getOE(32 + k, `af${k}`);
  sb.pick('af7'); getOE(28); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE'); sb.op(2, 'ck', HFN.SUB_PK, 'INVOKE'); pushB('ck');
  sb.pick('af0'); sb.roll('af7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.op(1, 'ck', FN.P_PK, 'INVOKE', 'ADD', '1SUB', FN.CANON17, 'INVOKE'); pushB('ck');
  for (const [lhs, m1, m2] of [
    ['af1', 'af0', 'af0'], ['af2', 'af1', 'af0'], ['af3', 'af1', 'af1'],
    ['af4', 'af3', 'af3'], ['af5', 'af4', 'af3'], ['af6', 'af4', 'af4'],
  ]) {
    sb.pick(lhs); sb.pick(m1); sb.pick(m2); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(2, 'ck', HFN.SUB_PK, 'INVOKE'); pushB('ck');
  }
  sb.pick('ic'); sb.op(1, 'afinB', IC_OFF.A_FINAL, 'SPLIT', 'NIP', 768, 'SPLIT', 'DROP');
  for (let k = 0; k < 7; k++) sb.roll(`af${k}`);
  sb.roll('afinB');
  sb.op(8, ['afOut0', 'afOut1', 'afOut2'],
    'TOALTSTACK', 0,
    'BEGIN',
      0, 0, 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 0,
      'BEGIN',
        'SWAP', 96, 'SPLIT', 'TOALTSTACK',
        4, 'PICK', 3, 'LSHIFTNUM', 'SPLIT', 'NIP',
        8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',
        16, 'SPLIT', 'NIP', 8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',
        16, 'SPLIT', 'NIP', 8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',
        16, 'SPLIT', 'NIP', 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
        12, 'PICK', 'MUL',
        'SWAP', 13, 'PICK', 'MUL', 'ADD',
        'SWAP', 13, 'PICK', 'MUL', 'ADD',
        'ADD', FN.CANON17, 'INVOKE',
        'OVER', 4, 'MOD',
        'DUP', 'IF', 9, 'SWAP', 'SUB', 'PICK', HFN.MULE_RAW, 'INVOKE', 'ELSE', 'DROP', 'ENDIF',
        'OVER', 4, 'LESSTHAN', 'IF', 3, 'ROLL', 'ADD', 'ROT', 'ROT', 'ELSE', 'ROT', 'ADD', 'SWAP', 'ENDIF',
        '1ADD', 'FROMALTSTACK', 'SWAP',
        'DUP', 8, 'NUMEQUAL',
      'UNTIL',
      '2DROP',
      FN.CANON17, 'INVOKE', 3, 'PICK', HFN.MULE_RAW, 'INVOKE',
      'ADD', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      '1ADD', 'DUP', 3, 'NUMEQUAL',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
  );
  for (let j = 0; j < 3; j++) {
    getOE(64 + 16 + j); sb.roll(`afOut${j}`); sb.op(2, 'ck', HFN.ADD_PK, 'INVOKE'); pushB('ck');
  }
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('selAfin'); sb.roll('bAcc'); sb.pick('a1'); sb.op(1, null, 15, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // T1_INIT (5)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK'); sb.push('bAcc', 0);
  getOE(64 + 11); sb.op(1, 'ck', DOMAIN_LEAF, HFN.SUB_PK, 'INVOKE'); pushB('ck');
  getOE(64 + 12); sb.op(1, 'ck', LEAF1_IN_ELEMS * 3 + SALT_IN_ELEMS, HFN.SUB_PK, 'INVOKE'); pushB('ck');
  for (let i = 13; i <= 15; i++) { getOE(64 + i, 'ck'); pushB('ck'); }
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('sc1_0'); sb.roll('bAcc'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // Cap (5) via DIFF_BLOB_BATCH
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1');
  sb.pick('oe'); sb.op(1, null, (64 + 11) * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.roll('outMeB'); sb.op(1, null, 11 * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.op(3, ['a1', 'bCap'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sc1Rest'); sb.roll('bCap'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // chunk 8 lane 10 (1)
  sb.pick('deltaMeB'); sb.op(1, null, 10 * 24, HFN.GET_PK17, 'INVOKE');
  sb.pick('sc1_8'); sb.op(2, 'c810', HFN.MULE_RAW, 'INVOKE'); pushC('c810');

  // y0..y4 keep (5) via DIFF_BLOB_BATCH
  sb.roll('selAfin'); sb.pick('sc1All'); sb.op(2, 'selYKeep', HFN.ADD_PK, 'INVOKE');
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1');
  sb.pick('oe'); sb.op(1, null, (64 + 24) * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, null, 24 * 24, 'SPLIT', 'NIP', 5 * 24, 'SPLIT', 'DROP');
  sb.op(3, ['a1', 'bY'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('selYKeep'); sb.roll('bY'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // fold_k5_linear (100% STACK-DIRECT: ZERO PK17_TO_24 / UNP_FWD_PK / CAT across ALL 3 CRT lanes!)
  sb.pick('ic'); sb.op(1, null, IC_OFF.ALPHAS1, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, null, 24 * 24, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP');
  sb.op(2, ['k5c0', 'k5c1', 'k5c2'], AFN.MAKE_CRT_COEFFS, 'INVOKE');
  sb.roll('k5c0'); sb.roll('k5c1'); sb.op(2, null, 'CAT'); sb.roll('k5c2'); sb.op(2, 'k5cAll', 'CAT');

  sb.roll('nxt11B'); sb.roll('sc1_0'); sb.op(2, Array.from({length: 11}, (_, i) => `w${i}`), AFN.SCALE_STK, 'INVOKE');
  for (let c = 1; c <= 7; c++) {
    sb.pick('deltaMeB'); sb.roll(`sc1_${c}`);
    sb.op(2, Array.from({length: 11}, (_, i) => `w${11 * c + i}`), AFN.SCALE_STK, 'INVOKE');
  }
  sb.roll('deltaMeB'); sb.op(1, null, 8 * 24, 'SPLIT', 'DROP');
  sb.roll('sc1_8'); sb.op(2, Array.from({length: 8}, (_, i) => `w${88 + i}`), AFN.SCALE_STK, 'INVOKE');

  // Pop 32 E3s (m=31..0) -> CRT_FWD -> altstack [e0_0, e1_0, e2_0, ..., e0_31, e1_31, e2_31] -> pop 96 to stack -> 3x BF_K5!
  sb.roll('k5cAll');
  sb.op(97, ['f5e0', 'f5e1', 'f5e2'],
    'TOALTSTACK',                                             // alt: [k5cAll]
    32,
    'BEGIN',
      'TOALTSTACK', AFN.CRT_FWD, 'INVOKE',
      'FROMALTSTACK',                                         // [e0(3), e1(2), e2(1), cnt(0)]
      'SWAP', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',                                   // alt: [e0_m, e1_m, e2_m, ..., k5cAll] | [cnt]
      '1SUB', 'DUP', 'NOT',
    'UNTIL',
    'DROP',
    // Pop 96 items -> main stack: [e0_0, e1_0, e2_0, ..., e0_31, e1_31, e2_31], alt: [k5cAll]
    96, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',                                           // [e0_0..e2_31, k5cAll]
    96,                                                       // startIdx = 96 (j=0: 96, j=1: 95, j=2: 94)
    'BEGIN',
      'SWAP', 120, 'SPLIT', 'TOALTSTACK', 'TOALTSTACK',       // alt:[c120, k5Rem, f5e...] | [e0_0..e2_31, startIdx]
      'DUP', 64, 'SUB', 'TOALTSTACK',                         // alt:[endIdx, c120, k5Rem, ...]
      'DUP',                                                  // [..., startIdx, idx]
      'BEGIN',
        // stack: [e0_0..e2_31, startIdx, e_0..e_{m-1}, idx] -> Wait: startIdx sits BELOW e_0!
        // So e_{j,0} is at depth (95 - j) + 2 = 97 - j = startIdx + 1!
        // After pushing e_{j,0} below idx, e_{j,1} is at depth (92 - j) + 3 = 95 - j = idx - 2!
        'DUP', '1ADD', 'PICK', 'SWAP', 2, 'SUB',              // [..., e_{j,m}, idx-2]
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'OVER', 'NUMEQUAL',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',                         // drop idx, endIdx | [e0_0..e2_31, startIdx, e_{j,0}..e_{j,31}]
      'FROMALTSTACK', INV_32, AFN.BF_K5, 'INVOKE',            // [e0_0..e2_31, startIdx, f5ej]
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                   // alt:[f5ej, ...] | [e0_0..e2_31, startIdx, k5Rem]
      'SWAP', '1SUB',                                         // [e0_0..e2_31, k5Rem, startIdx-1]
      'DUP', 93, 'NUMEQUAL',
    'UNTIL',
    '2DROP',
    48, 'BEGIN', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
  );
  sb.roll('f5e0'); sb.roll('f5e1'); sb.roll('f5e2');
  sb.op(3, ['fc5_0', 'fc5_1', 'fc5_2'], AFN.CRT_INV, 'INVOKE');

  for (let j = 0; j < 3; j++) {
    getOE(64 + 16 + j); getOE(16 + j); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('sc1All'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.roll(`fc5_${j}`); sb.op(2, 'cf5', HFN.SUB_PK, 'INVOKE'); pushC('cf5');
  }
  sb.drop('sc1All'); sb.drop('t1Half'); sb.drop('eq4'); sb.drop('eq3'); sb.drop('ic'); sb.drop('oe');

  sb.drop('a1');
  sb.roll('acc'); sb.op(1, 'p1b_24', HFN.PK17_TO_24, 'INVOKE');
  if (sb.frame.length !== 1) throw new Error(`buildOuterAirPartP1b leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...reservedIds, entryId, 98, 99,
  ]);
  return compactProgram(raw, {pinnedIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}
