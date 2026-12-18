// Compact CashVM (BCH-2026) Parts P2a and P2bc of REC3-RV32IM-v1 Outer Recursive AIR (184 constraints total):
//   - P2a (160 constraints): Tree 1 Merkle+Root (37) + Global acc_s0 (12) + ELF Fixed (111)
//       Stack in:  [outEvals(2304B), rZc(312B), innerChal(5069B), pubStmt(180B), alpha_24B]
//       Stack out: [p2a_24B]
//   - P2bc (shared single code blob for ELF ROM + ELF INIT, each split across 2 inputs via hiFlag=0/1):
//       entryRom  (98): [outEvals(2304B), rZc(312B), innerChal(5069B), a24_or_empty, romLo144_or_empty, hiFlag]
//         hiFlag=0 (l0=0..6):  outputs [romLo_144B]
//         hiFlag=1 (l0=7..10): outputs [p2b_24B]  (12 constraints)
//       entryInit (99): [outEvals(2304B), rZc(312B), innerChal(5069B), a24_or_empty, initLo288_or_empty, hiFlag]
//         hiFlag=0 (l0=0..5):  outputs [initLo_288B]
//         hiFlag=1 (l0=6..10): outputs [p2c_24B]  (12 constraints)
import {asm} from './asm.mjs';
import {fInv, fMul, twoAdicGen, u64le} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN, StackBuilder} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS} from './outer_air_kernels.mjs';
import {
  DOMAIN_ELF_PROG, LOG_N1_IN, MERKLE3_DEPTH,
} from './outer_air_ref.mjs';
import {IC_OFF, RV32_Q1, TAG_ROM} from './rv32im_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};

// Build Tree 1 Merkle table (same as P1)
const MT1 = (() => {
  const wInv = fInv(twoAdicGen(LOG_N1_IN));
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
})();

// Encode a set of off7 indices (0..127) as SUM_EQ7_GROUPS descriptor
function encodeEq7Groups(offs) {
  const byHi = new Map();
  for (const off of offs) {
    const hi = off >> 4, lo = off & 15;
    if (!byHi.has(hi)) byHi.set(hi, []);
    byHi.get(hi).push(lo);
  }
  const out = [];
  for (const [hi, los] of [...byHi.entries()].sort((a, b) => a[0] - b[0])) {
    out.push(hi, los.length, ...los);
  }
  return Uint8Array.from(out);
}

// Precompute SUM_EQ7_GROUPS descriptors for P2a:
//   loAbsMe47 = sum_{k=1..47} eq8At(5*k): k=1..25 -> om7*eq7[5*k], k=26..47 -> r7*eq7[5*k-128]
const GRP_ABS47_LO = encodeEq7Groups(Array.from({length: 25}, (_, i) => 5 * (i + 1)));
const GRP_ABS47_HI = encodeEq7Groups(Array.from({length: 22}, (_, i) => 5 * (26 + i) - 128));
const GRP_ABS3_LO = encodeEq7Groups([5, 10, 15]);
const GRP_IDLE_HI = encodeEq7Groups(Array.from({length: 15}, (_, i) => 241 + i - 128)); // 113..127

// Stack-direct inner eq43 helper: pushes eh0..10 (11 pk17s) + el0..31 (32 SEQUENTIAL pk17s: lo_0..15, hi_0..15)!
function emitInnerEqStack(sb) {
  sb.pick('ic'); sb.op(1, Array.from({length: 11}, (_, i) => `eh${i}`),
    IC_OFF.R_ZC + 120, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
    AFN.EXPAND_EQ4_PK, 'INVOKE', '2DROP', '2DROP', 'DROP',
  );
  sb.pick('ic'); sb.op(1, Array.from({length: 32}, (_, i) => `el${i}`),
    IC_OFF.R_ZC, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    96, 'SPLIT', 'TOALTSTACK', AFN.EXPAND_EQ4_PK, 'INVOKE',
    'FROMALTSTACK', AFN.PK24_17, 'INVOKE', 16,
    // Stack: [e0(17)..e15(2), r4(1), cnt=16(0)]. Roll e0..e15 in forward order: push hi_0..15 to alt, keep lo_0..15 on stack!
    'BEGIN',
      17, 'ROLL', 'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 'DUP', 'TOALTSTACK',
      HFN.SUB_PK, 'INVOKE', 'ROT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL',
    '2DROP',
    // Pop hi_15..hi_0 from altstack and reverse into hi_0..hi_15!
    16, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    1, 'BEGIN', 'DUP', '1ADD', 'ROLL', 'SWAP', '1ADD', 'DUP', 16, 'NUMEQUAL', 'UNTIL', 'DROP',
  );
}

// Inline ops: [eh0..10, el0..31 (sequential!), <D items>, idx(0)] -> [..., w0(2), w1(1), w2(0)]
const getWStkOps = (D) => [
  'DUP', 5, 'RSHIFTNUM', D + 43, 'SWAP', 'SUB', 'PICK',
  'SWAP', 32, 'MOD', D + 32, 'SWAP', 'SUB', 'PICK',
  HFN.MULE_RAW, 'INVOKE', FN.UNPK_SK, 'INVOKE',
];

// Stack-direct helper: [rzc, pStart, pCount] -> [sumSp_pk17, sp[pStart+pCount-1]..sp[pStart] (pStart topmost!)]
// Zero PK17_TO_24, zero GET_PK17! Lookup sp[p] at depth D + (p - pStart)!
const buildSpRangeOps = [
  'TOALTSTACK', 'TOALTSTACK', // alt:[pStart, pCount] | [rzc]
  // 1. eq5Elf[0..6] (blocks 20..26, 7 pk17s) -> alt:[eq5_6..0, pStart, pCount]
  'DUP', 288, HFN.GET_PK17, 'INVOKE', 'TOALTSTACK',
  'DUP', 192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
  '2DROP', '2DROP', 'DROP',
  'FROMALTSTACK', 7,
  'BEGIN',
    'DUP', '1ADD', 'ROLL', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
    '1SUB', 'DUP', 'NOT',
  'UNTIL',
  '2DROP', '2DROP', '2DROP',
  // 2. Expand e4[0..15], e3Lo[0..7], e3Hi[0..7] directly on stack (32 items)
  'DUP', 168, HFN.GET_PK17, 'INVOKE', 'TOALTSTACK',
  96, 'SPLIT', 72, 'SPLIT', 'DROP', 'TOALTSTACK',
  AFN.EXPAND_EQ4_PK, 'INVOKE',
  'FROMALTSTACK', HFN.UNP_FWD_PK, 'INVOKE', AFN.EXPAND_EQ3_PK, 'INVOKE',
  'FROMALTSTACK', 8,
  'BEGIN',
    9, 'ROLL', 'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 'DUP', 'TOALTSTACK',
    HFN.SUB_PK, 'INVOKE', 'ROT', 'ROT', '1SUB', 'DUP', 'NOT',
  'UNTIL',
  '2DROP',
  ...Array(8).fill('FROMALTSTACK'),
  'SWAP', 2, 'ROLL', 3, 'ROLL', 4, 'ROLL', 5, 'ROLL', 6, 'ROLL', 7, 'ROLL',
  // 3. Build eq8[0..47] (off = 0, 5, ..., 235) onto altstack, then pop 55 items -> eq5[b] at b, eq8[m] at 7+m
  0,
  'BEGIN',
    'DUP', 16, 'MOD', 32, 'SWAP', 'SUB', 'PICK',
    'OVER', 4, 'RSHIFTNUM', 17, 'SWAP', 'SUB', 'PICK',
    FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
    5, 'ADD', 'DUP', 240, 'NUMEQUAL',
  'UNTIL',
  'DROP',
  ...Array(16).fill('2DROP'),
  55, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  // 4. Compute sp[pStart..pEnd] & sumSp: [eq8_47..0, eq5_6..0, pCount_saved(3), sumSp=0(2), p=pStart(1), rem=pCount(0)]
  'FROMALTSTACK', 'FROMALTSTACK',
  0, 'ROT', 2, 'PICK',
  'BEGIN',
    'OVER', 48, 'DIV', 4, 'ADD', 'PICK',
    2, 'PICK', 48, 'MOD', 12, 'ADD', 'PICK',
    FN.MULE_PK, 'INVOKE',
    'DUP', 'TOALTSTACK',
    3, 'ROLL', 'ADD',
    'ROT', '1ADD', 'ROT', '1SUB',
    'DUP', 'NOT',
  'UNTIL',
  '2DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK',
  ...Array(27).fill('2DROP'), 'DROP',
  'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
  'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
];

// Helper: scale a 24n-byte blob by s_pk and return packed 24n-byte blob (for spB chunks)
const scaleToBlobOps = [
  new Uint8Array(0), 'TOALTSTACK', 'SWAP',
  'BEGIN',
    24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
    'OVER', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', 'NOT',
  'UNTIL',
  '2DROP', 'FROMALTSTACK',
];

// Helper: [outMeB, oe] -> [dDiffB (11 x 24 = 264B)]
const buildDDiffOps = [
  264, 'SPLIT', 'DROP', 'SWAP', 264, 'SPLIT', 'DROP', 'SWAP',
  new Uint8Array(0), 'TOALTSTACK',
  'BEGIN',
    24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
    'SWAP', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
    'SWAP', HFN.SUB_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 3, 'ROLL', 'CAT', 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', 'NOT',
  'UNTIL',
  '2DROP', 'FROMALTSTACK',
];

// Helper: [blob] -> sum of 24B pk17 elements in blob (canonical)
const sumBlobPkOps = [
  0, 'SWAP',
  'BEGIN', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', 'ADD', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL',
  'DROP', FN.CANON17, 'INVOKE',
];

// Helper: [p_0..p_{n-1}, n] -> [blob_24n] (packs n pk17s in order p_0..p_{n-1})
const packNPkOps = [
  new Uint8Array(0), 'SWAP',
  'BEGIN', 'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL',
  'DROP',
];

// Helper: [blob_24n] -> [p_0..p_{n-1}] (unpacks 24n-byte blob to n pk17s, p_0 deepest, p_{n-1} top)
const unpackBlobPkOps = [
  'BEGIN', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL',
  'DROP',
];

// ========================================================================= Part P2a (160 constraints)
export function buildOuterAirPartP2a({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  const sb = new StackBuilder(['oe', 'preOutMe', 'rzc', 'ic', 'pub', 'a24']);
  sb.roll('preOutMe'); sb.op(1, 'outMeB', 384, 'SPLIT', 'DROP');
  sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
  sb.push('acc', 0);

  // Prologue: eq4, eq3, r7, om7, r12, b015, eq4HiB (16x24B), t0Half, t1Half, b019, e19, eq5[20..26], outMeB, om5
  sb.pick('rzc'); sb.op(1, ['eq4', 'eq3'], 168, 'SPLIT', 'DROP', AFN.EXPAND_EQ43_BLOBS, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'r7', 168, HFN.GET_PK17, 'INVOKE');
  sb.pick('r7'); sb.op(1, 'om7', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('rzc'); sb.op(1, 'r12', 288, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(1, 'b015', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('b015'); sb.pick('r7'); sb.op(2, 't1Half', FN.MULE_PK, 'INVOKE');
  sb.roll('rzc'); sb.op(1, 'eq4HiB',
    192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
    new Uint8Array(0), 16,
    'BEGIN', 'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );
  // e16..e19, b1618, b019, t0Half
  sb.pick('eq4HiB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE');
  sb.pick('eq4HiB'); sb.op(1, null, 24, HFN.GET_PK17, 'INVOKE'); sb.op(2, null, 'ADD');
  sb.pick('eq4HiB'); sb.op(1, null, 48, HFN.GET_PK17, 'INVOKE'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('r12'); sb.op(2, 'b1618', FN.MULE_PK, 'INVOKE');
  sb.pick('eq4HiB'); sb.op(1, null, 72, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(2, 'e19', FN.MULE_PK, 'INVOKE');
  sb.pick('b015'); sb.pick('b1618'); sb.op(2, null, 'ADD');
  sb.pick('e19'); sb.op(2, 'b019', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('b015'); sb.pick('e19'); sb.op(2, null, HFN.ADD_PK, 'INVOKE');
  sb.pick('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('b1618'); sb.op(2, 't0Half', 'ADD', FN.CANON17, 'INVOKE');

  // ELF block weights: eq5[20], eq5[26], b2025 = r12 * sum_{j=4..9} eq4Hi[j], bElf = b2025 + eq5[26]
  sb.pick('eq4HiB'); sb.op(1, null, 4 * 24, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(2, 'e20', FN.MULE_PK, 'INVOKE');
  sb.pick('eq4HiB'); sb.op(1, null, 10 * 24, HFN.GET_PK17, 'INVOKE');
  sb.pick('r12'); sb.op(2, 'e26', FN.MULE_PK, 'INVOKE');
  sb.pick('eq4HiB'); sb.op(1, null, 4 * 24, 'SPLIT', 'NIP', 6 * 24, 'SPLIT', 'DROP',
    0, 'SWAP',
    'BEGIN', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', 'ADD', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL',
    'DROP', FN.CANON17, 'INVOKE',
  );
  sb.roll('r12'); sb.op(2, 'b2025', FN.MULE_PK, 'INVOKE');
  sb.pick('b2025'); sb.pick('e26'); sb.op(2, 'bElf', HFN.ADD_PK, 'INVOKE');

  // om5 (120B) from preOutMe!
  sb.pick('outMeB'); sb.op(1, 'om5', 120, 'SPLIT', 'DROP');

  const pushC = (cName) => { sb.roll('a1'); sb.roll('acc'); sb.roll(cName); sb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
  const getOE = (idx, name = null) => { sb.pick('oe'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };
  const mergeDiffBlob = (blobAOp, blobBOp, selName, n) => {
    sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
    sb.roll('a1');
    blobAOp(); blobBOp();
    sb.op(3, ['a1', 'bD'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
    sb.push('acc', 'FROMALTSTACK');
    sb.pick(selName); sb.roll('bD'); sb.pick('a1'); sb.op(1, null, n, AFN.POW_PK, 'INVOKE');
    sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');
  };

  // ---- 1. Tree 1 Leaf Perm 8 exit (off7 = 46): fold_acc == 0 (3 constraints)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 46);
  sb.op(3, ['eq4', 'eq3', null], AFN.GET_EQ7, 'INVOKE');
  sb.pick('t1Half'); sb.op(2, 'selM0_1', FN.MULE_PK, 'INVOKE');
  for (let j = 0; j < 3; j++) {
    getOE(16 + j); sb.pick('selM0_1'); sb.op(2, 'cfz', HFN.MULE_RAW, 'INVOKE'); pushC('cfz');
  }
  sb.drop('selM0_1');

  // ---- 2. Tree 1 3-ary Merkle levels l=0..12 (27 constraints via AFN.MERKLE3_PART!)
  sb.roll('a1'); sb.roll('acc'); sb.pick('oe'); sb.pick('om5'); sb.pick('t1Half');
  sb.pick('eq4'); sb.pick('eq3'); sb.push(null, 46);
  sb.push(null, MT1.g0); sb.push(null, MT1.g20); sb.push(null, MT1.tbl288);
  sb.op(11, ['a1', 'acc'], AFN.MERKLE3_PART, 'INVOKE');

  // ---- 3. Tree 1 Root Row (off7 = 111, 7 constraints)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 111);
  sb.op(3, ['eq4', 'eq3', 'e111'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('t1Half'); sb.pick('e111'); sb.op(2, 'selRt1', FN.MULE_PK, 'INVOKE');
  // Root 5 limbs batched
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('om5');
  sb.pick('oe'); sb.op(1, null, 16 * 24, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP');
  sb.pick('ic'); sb.op(1, null, IC_OFF.RT1_IN, 'SPLIT', 'NIP', 40, 'SPLIT', 'DROP');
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
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
      4, 'ROLL', 4, 'ROLL', 2, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'TOALTSTACK', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.push('acc', 'FROMALTSTACK');
  sb.pick('selRt1'); sb.roll('b5'); sb.pick('a1'); sb.op(1, null, 5, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  sb.pick('eq4HiB'); sb.pick('ic'); sb.op(1, null, IC_OFF.Q1_IDX, 'SPLIT', 'NIP', RV32_Q1 * 3, 'SPLIT', 'DROP');
  sb.op(2, 'q1Sum',
    0, 'ROT', 'ROT',
    'BEGIN',
      3, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'MUL', 'ADD', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', FN.CANON17, 'INVOKE',
  );
  sb.roll('q1Sum'); sb.pick('b015'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('r7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('e111'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  getOE(26); sb.pick('selRt1'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'cq1', 'SWAP', 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD'); pushC('cq1');
  getOE(25); getOE(24); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.roll('selRt1'); sb.op(2, 'cy1eq', HFN.MULE_RAW, 'INVOKE'); pushC('cy1eq');

  // ---- 4. Global acc_s0 chain (12 constraints)
  sb.roll('eq4HiB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE');
  sb.roll('b015'); sb.op(2, 'e0_5', FN.MULE_PK, 'INVOKE');
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 0); sb.op(3, ['eq4', 'eq3', 'e7_0'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('e0_5'); sb.pick('om7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('e7_0'); sb.op(2, 'selStart', FN.MULE_PK, 'INVOKE');
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 30); sb.op(3, ['eq4', 'eq3', 'e7_30'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 95); sb.op(3, ['eq4', 'eq3', 'e7_95'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 127); sb.op(3, ['eq4', 'eq3', 'e7_127'], AFN.GET_EQ7, 'INVOKE');
  sb.roll('t0Half'); sb.roll('e7_30'); sb.op(2, 'selT0Upd', FN.MULE_PK, 'INVOKE');
  sb.pick('e19'); sb.pick('om7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('e7_95'); sb.op(2, 'selT0End', FN.MULE_PK, 'INVOKE');
  sb.roll('e19'); sb.pick('r7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('e7_127'); sb.op(2, 'selB19L', FN.MULE_PK, 'INVOKE');
  sb.roll('b019'); sb.pick('selT0Upd'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.roll('selB19L'); sb.op(2, 'selKeep', HFN.SUB_PK, 'INVOKE');

  for (let j = 0; j < 3; j++) { getOE(21 + j); sb.pick('selStart'); sb.op(2, 'cs', HFN.MULE_RAW, 'INVOKE'); pushC('cs'); }
  sb.drop('selStart');
  for (let j = 0; j < 3; j++) { getOE(64 + 21 + j); getOE(21 + j); sb.op(2, null, HFN.SUB_PK, 'INVOKE'); sb.pick('selKeep'); sb.op(2, 'ck', HFN.MULE_RAW, 'INVOKE'); pushC('ck'); }
  sb.drop('selKeep');
  for (let j = 0; j < 3; j++) getOE(21 + j, `cs0_${j}`);
  sb.pick('ic'); sb.op(1, ['g0_0', 'g0_1', 'g0_2'], IC_OFF.GAMMA_0, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
  sb.pick('cs0_0'); sb.pick('cs0_1'); sb.pick('cs0_2');
  sb.pick('g0_0'); sb.pick('g0_1'); sb.pick('g0_2');
  sb.op(6, ['cg0', 'cg1', 'cg2'], AFN.E3_IN_MUL, 'INVOKE');
  for (let j = 0; j < 3; j++) {
    getOE(64 + 21 + j); sb.roll(`cg${j}`); getOE(16 + j); sb.op(2, null, HFN.ADD_PK, 'INVOKE');
    sb.op(2, null, HFN.SUB_PK, 'INVOKE'); sb.pick('selT0Upd'); sb.op(2, 'cu', HFN.MULE_RAW, 'INVOKE'); pushC('cu');
  }
  sb.drop('selT0Upd');
  sb.roll('g0_0'); sb.roll('g0_1'); sb.roll('g0_2');
  sb.op(3, ['g2_0', 'g2_1', 'g2_2'], FN.SQE, 'INVOKE');
  sb.roll('cs0_0'); sb.roll('cs0_1'); sb.roll('cs0_2');
  sb.roll('g2_0'); sb.roll('g2_1'); sb.roll('g2_2');
  sb.op(6, ['c2g0', 'c2g1', 'c2g2'], AFN.E3_IN_MUL, 'INVOKE');
  sb.pick('ic'); sb.op(1, ['ss0', 'ss1', 'ss2'], IC_OFF.SUM_S0, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
  for (let j = 0; j < 3; j++) {
    sb.roll(`c2g${j}`); sb.roll(`ss${j}`); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selT0End'); sb.op(2, 'ce', HFN.MULE_RAW, 'INVOKE'); pushC('ce');
  }
  sb.drop('selT0End');

  // ---- 5. ELF Fixed Constraints (111 constraints!)
  // 5a. selP0 = e20 * om7 * e7_0 (30 constraints: cur[0..27], nxt[0]-DOMAIN_ELF_PROG, nxt[1]-pcInit)
  sb.roll('e20'); sb.pick('om7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('e7_0'); sb.op(2, 'selP0', FN.MULE_PK, 'INVOKE');
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1'); sb.pick('oe'); sb.op(1, null, 28 * 24, 'SPLIT', 'DROP');
  // Horner batch of cur[0..27] (28 items)
  sb.op(2, ['a1', 'bAcc'],
    'TOALTSTACK', 0,                                          // alt:[cur28B] | [a1, bAcc=0]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
  );
  getOE(64); sb.op(1, 'c0', DOMAIN_ELF_PROG, HFN.SUB_PK, 'INVOKE');
  sb.roll('a1'); sb.roll('bAcc'); sb.roll('c0'); sb.op(3, ['a1', 'bAcc'], AFN.H_STEP, 'INVOKE');
  getOE(65);
  sb.pick('pub'); sb.op(1, null, 40, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM');
  sb.op(2, 'c1', HFN.SUB_PK, 'INVOKE');
  sb.roll('a1'); sb.roll('bAcc'); sb.roll('c1'); sb.op(3, ['a1', 'bAcc'], AFN.H_STEP, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('selP0'); sb.roll('bAcc'); sb.pick('a1'); sb.op(1, null, 30, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // 5b. selAbsCur = bElf * om7 * e7_0, selAbsMe = b2025*loAbsMe47 + e26*loAbsMe3
  //     Interleaved order in ref: for i=11..15: (selAbsCur*(nxt[i]-cur[i])), (selAbsMe*(nxt[i]-outMe[i])) (10 constraints!)
  sb.roll('bElf'); sb.pick('om7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('e7_0'); sb.op(2, 'selAbsCur', FN.MULE_PK, 'INVOKE');
  sb.pick('eq4'); sb.pick('eq3'); sb.push(null, GRP_ABS47_LO); sb.op(3, null, AFN.SUM_EQ7_GROUPS, 'INVOKE');
  sb.pick('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.pick('eq4'); sb.pick('eq3'); sb.push(null, GRP_ABS47_HI); sb.op(3, null, AFN.SUM_EQ7_GROUPS, 'INVOKE');
  sb.pick('r7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('b2025'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.pick('eq4'); sb.pick('eq3'); sb.push(null, GRP_ABS3_LO); sb.op(3, null, AFN.SUM_EQ7_GROUPS, 'INVOKE');
  sb.pick('om7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('e26'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, 'selAbsMe', 'ADD', FN.CANON17, 'INVOKE');

  for (let i = 11; i < 16; i++) {
    getOE(64 + i, 'ni');
    sb.pick('ni'); getOE(i); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selAbsCur'); sb.op(2, 'cc', HFN.MULE_RAW, 'INVOKE'); pushC('cc');
    sb.roll('ni'); sb.pick('outMeB'); sb.op(1, null, i * 24, HFN.GET_PK17, 'INVOKE');
    sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selAbsMe'); sb.op(2, 'cm', HFN.MULE_RAW, 'INVOKE'); pushC('cm');
  }
  sb.drop('selAbsCur'); sb.drop('selAbsMe');

  // 5c. selBlkExit = b2025 * r7 * eq7[112], selBlkIdle = b2025 * r7 * sum_{113..127} eq7
  //     Interleaved: for i=0..15: selBlkExit*(nxt[i]-outMe[i]), selBlkIdle*(nxt[i]-cur[i]) (32 constraints!)
  //     Wait: compute as a single 16-iter CashVM loop (saves ~300 B!)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 112); sb.op(3, ['eq4', 'eq3', null], AFN.GET_EQ7, 'INVOKE');
  sb.pick('r7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('b2025'); sb.op(2, 'selBlkExit', FN.MULE_PK, 'INVOKE');
  sb.pick('eq4'); sb.pick('eq3'); sb.push(null, GRP_IDLE_HI); sb.op(3, null, AFN.SUM_EQ7_GROUPS, 'INVOKE');
  sb.roll('r7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('b2025'); sb.op(2, 'selBlkIdle', FN.MULE_PK, 'INVOKE');

  sb.pick('oe'); sb.op(1, 'cur0B', 384, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'nxt0B', 64 * 24, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.pick('outMeB'); sb.roll('cur0B'); sb.roll('nxt0B');
  sb.pick('selBlkExit'); sb.pick('selBlkIdle'); sb.roll('a1'); sb.roll('acc');
  sb.op(7, ['a1', 'acc'],
    'BEGIN',
      4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      'DUP', 'TOALTSTACK',
      6, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      HFN.SUB_PK, 'INVOKE', 4, 'PICK', HFN.MULE_RAW, 'INVOKE',
      AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      5, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      HFN.SUB_PK, 'INVOKE', 3, 'PICK', HFN.MULE_RAW, 'INVOKE',
      AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'SWAP', 'ROT', 'ROT',
      6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
      4, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'TOALTSTACK', 'TOALTSTACK', '2DROP', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 5d. selCopyCarries = selBlkExit + selBlkIdle: nxt[16..27] - cur[16..27] (12 constraints via DIFF_BLOB_BATCH!)
  sb.roll('selBlkExit'); sb.roll('selBlkIdle'); sb.op(2, 'selCC', HFN.ADD_PK, 'INVOKE');
  mergeDiffBlob(
    () => { sb.pick('oe'); sb.op(1, null, (64 + 16) * 24, 'SPLIT', 'NIP', 12 * 24, 'SPLIT', 'DROP'); },
    () => { sb.pick('oe'); sb.op(1, null, 16 * 24, 'SPLIT', 'NIP', 12 * 24, 'SPLIT', 'DROP'); },
    'selCC', 12,
  );
  sb.drop('selCC');

  // 5e. selP291Abs = e26 * om7 * eq7[15]: nxt[1..10] - outMe[1..10] (10 constraints via DIFF_BLOB_BATCH!)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 15); sb.op(3, ['eq4', 'eq3', 'e7_15'], AFN.GET_EQ7, 'INVOKE');
  sb.pick('e26'); sb.pick('om7'); sb.op(2, 'e26Om7', FN.MULE_PK, 'INVOKE');
  sb.pick('e26Om7'); sb.roll('e7_15'); sb.op(2, 'selP291Abs', FN.MULE_PK, 'INVOKE');
  mergeDiffBlob(
    () => { sb.pick('oe'); sb.op(1, null, (64 + 1) * 24, 'SPLIT', 'NIP', 10 * 24, 'SPLIT', 'DROP'); },
    () => { sb.pick('outMeB'); sb.op(1, null, 24, 'SPLIT', 'NIP', 10 * 24, 'SPLIT', 'DROP'); },
    'selP291Abs', 10,
  );
  sb.drop('selP291Abs');

  // 5f. selP291Exit = e26 * om7 * eq7[20] (5 + 12 = 17 constraints, factored by selP291Exit!)
  sb.roll('eq4'); sb.roll('eq3'); sb.push(null, 20); sb.op(3, ['eq4', 'eq3', 'e7_20'], AFN.GET_EQ7, 'INVOKE');
  sb.drop('eq4'); sb.drop('eq3'); sb.drop('e26'); sb.drop('om7');
  sb.roll('e26Om7'); sb.roll('e7_20'); sb.op(2, 'selP291Exit', FN.MULE_PK, 'INVOKE');

  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  // 5 limbs: outMe[0..4] - pubStmt.progHashGl16[0..4]
  sb.roll('outMeB'); sb.op(1, null, 120, 'SPLIT', 'DROP');
  sb.roll('pub'); sb.op(1, null, 40, 'SPLIT', 'DROP');
  sb.roll('a1');
  sb.op(3, ['a1', 'bAcc'],
    0,                                                        // [om5(3), ph40(2), a1(1), bAcc=0(0)]
    'BEGIN',
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      3, 'ROLL', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      HFN.SUB_PK, 'INVOKE', AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
      3, 'ROLL', 3, 'ROLL', 2, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'TOALTSTACK', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  // 12 limbs: cur[16..27] - ic.pubElf[2..5] (4 inner EFs = 12 u64s = 96 B at IC_OFF.PUB_ELF + 48!)
  sb.roll('oe'); sb.op(1, null, 16 * 24, 'SPLIT', 'NIP', 12 * 24, 'SPLIT', 'DROP');
  sb.roll('ic'); sb.op(1, null, IC_OFF.PUB_ELF + 48, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP');
  sb.roll('a1'); sb.roll('bAcc');
  sb.op(4, ['a1', 'bAcc'],
    'BEGIN',
      3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
      3, 'ROLL', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      HFN.SUB_PK, 'INVOKE', AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
      3, 'ROLL', 3, 'ROLL', 2, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'TOALTSTACK', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('selP291Exit'); sb.roll('bAcc'); sb.pick('a1'); sb.op(1, null, 17, AFN.POW_PK, 'INVOKE');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  sb.drop('a1');
  sb.roll('acc'); sb.op(1, 'p2a_24', HFN.PK17_TO_24, 'INVOKE');
  if (sb.frame.length !== 1) throw new Error(`buildOuterAirPartP2a leftover: [${sb.frame.join(', ')}]`);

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

// Clean loop builder with StackBuilder frame checking!
function makeLoop(initNames, bodyFn) {
  const lb = new StackBuilder(initNames);
  bodyFn(lb);
  const expected = [...initNames, 'cond'];
  if (lb.frame.length !== expected.length || lb.frame.some((n, i) => n !== expected[i])) {
    throw new Error(`makeLoop frame mismatch:\n  got: [${lb.frame.join(', ')}]\n  exp: [${expected.join(', ')}]`);
  }
  return ['BEGIN', ...lb.finish(), 'UNTIL'];
}

// Reorder StackBuilder frame to target order (only rolling top items as needed)
function reorderFrame(sb, names) {
  for (const n of names) sb.roll(n);
}

// ========================================================================= Shared Part P2bc:
//   - Entry 100 (PRE_W):  [ic(5069B), wBlob(8448B)] -> [1]   (verifies w[0..351] = eq(r_zc_in)[0..351], ~4.1M ops!)
//   - Entry 101 (PRE_SP): [rzc(312B), spBlob(7008B)] -> [1]  (verifies sp[0..291] = eq5[20+p/48]*eq8[5*(p%48)], ~3.8M ops!)
//   - Entry 98  (ROM):    [oe, preOutMe(912B), ic, wBlob(8448B), spBlob(7008B), a24, prevB(0|144B), mode(0|1)] -> [144B|24B]
//       mode=0: l0=0..6 (~4.9M) -> 144B [ra0..2, rf0..2]
//       mode=1: l0=7..10 + hiTail (~5.5M) -> 24B [p2b]
//   - Entry 99  (INIT):   [oe, preOutMe(912B), wBlob(8448B), spBlob(7008B), a24] -> [24B p2c] (~6.8M, 1 SINGLE INPUT!)
export function buildOuterAirPartP2bc({
  compact = true,
  reservedIds = new Set(),
  entryRom = 98,
  entryInit = 99,
  entryPreW = 100,
  entryPreSp = 101,
  entryPreEq8 = 102,
} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  const P2BCFN = {
    E3_ADD_IN: 103,      // [a0..2, w0..2, s] -> [a0+w0*s, a1+w1*s, a2+w2*s] (raw)
    E3_ADD_SC: 104,      // [a0..2, b0..2, s] -> [canon(a+b*s)]
    E3_ADD_SC_RAW: 105,  // [a0..2, b0..2, s] -> [a+MULE_RAW(b,s)] (raw!)
    E3_ADD: 106,         // [a0..2, b0..2] -> [canon(a+b)]
    BUILD_DDIFF: 107,    // [outMeB, oe] -> [dDiffB(264B)]
    UNPK_SP_SUM: 108,    // [spSlice(24*N B)] -> [sumSp, sp_{N-1}..sp_0 (sp_0 topmost!)]
    SPLIT_W20: 109,      // [w7680B] -> [wC_19..wC_0 (wC_0 topmost, each 384B = 16 EFs!)]
    ELF_L0_SUM_A: 114,   // [sp_{N-1}..sp_0 | wC_19..wC_0 | pRel0, idx0, endIdx, pStep] -> [sa0..2] (canon)
    ELF_L0_SUM_AB: 115,  // [sp_{N-1}..sp_0 | wC_19..wC_0 | pRel0, idx0, endIdx, pStep] -> [sa0..2, sb0..2] (canon)
    SELECT_E3: 116,      // [a0..2, b0..2, cond] -> [cond ? a0..2 : b0..2]
    BUILD_DHDT: 118,     // [dmB, fpWB, l0] -> [dh0..2, dt0..2] (canon)
  };
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'w0', 'w1', 'w2', 's']);
    fb.roll('a0'); fb.roll('w0'); fb.pick('s'); fb.op(3, 'o0', 'MUL', 'ADD');
    fb.roll('a1'); fb.roll('w1'); fb.pick('s'); fb.op(3, 'o1', 'MUL', 'ADD');
    fb.roll('a2'); fb.roll('w2'); fb.roll('s'); fb.op(3, 'o2', 'MUL', 'ADD');
    def(P2BCFN.E3_ADD_IN, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2', 's']);
    fb.roll('a0'); fb.roll('b0'); fb.pick('s'); fb.op(3, 'o0', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    fb.roll('a1'); fb.roll('b1'); fb.pick('s'); fb.op(3, 'o1', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    fb.roll('a2'); fb.roll('b2'); fb.roll('s'); fb.op(3, 'o2', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
    def(P2BCFN.E3_ADD_SC, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2', 's']);
    fb.roll('a0'); fb.roll('b0'); fb.pick('s'); fb.op(3, 'o0', HFN.MULE_RAW, 'INVOKE', 'ADD');
    fb.roll('a1'); fb.roll('b1'); fb.pick('s'); fb.op(3, 'o1', HFN.MULE_RAW, 'INVOKE', 'ADD');
    fb.roll('a2'); fb.roll('b2'); fb.roll('s'); fb.op(3, 'o2', HFN.MULE_RAW, 'INVOKE', 'ADD');
    def(P2BCFN.E3_ADD_SC_RAW, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2']);
    fb.roll('a0'); fb.roll('b0'); fb.op(2, 'o0', HFN.ADD_PK, 'INVOKE');
    fb.roll('a1'); fb.roll('b1'); fb.op(2, 'o1', HFN.ADD_PK, 'INVOKE');
    fb.roll('a2'); fb.roll('b2'); fb.op(2, 'o2', HFN.ADD_PK, 'INVOKE');
    def(P2BCFN.E3_ADD, ...fb.finish());
  }
  def(P2BCFN.BUILD_DDIFF, ...buildDDiffOps);
  def(P2BCFN.SELECT_E3,
    'IF', '2DROP', 'DROP',
    'ELSE', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'ENDIF',
  );

  // 108. UNPK_SP_SUM: [spSlice(24*N B)] -> [sumSp, sp_{N-1}..sp_0 (sp_0 topmost!)]
  // Uses 768B chunked outer split so push cost is tiny!
  def(P2BCFN.UNPK_SP_SUM,
    'SIZE', 24, 'DIV', 'SWAP', // [N(1), blob(0)]
    0, 'SWAP',                 // [N(2), sumSp=0(1), blob(0)]
    'BEGIN',
      'DUP', 'SIZE', 'NIP', 768, 'GREATERTHAN', 'IF', 768, 'SPLIT', 'ELSE', new Uint8Array(0), 'ENDIF',
      'TOALTSTACK', // alt:[rest, ...] | [N(2), sumSp(1), chunk(0)]
      'BEGIN',
        24, 'SPLIT', 'SWAP', AFN.PK24_17, 'INVOKE', // [N(3), sumSp(2), chunk'(1), sp_k(0)]
        'DUP', 'TOALTSTACK',                        // push sp_k to alt? Wait: rest is on alt!
        // Put rest on main stack instead! Keep ONLY sp_k on altstack!
        'DROP',
      'UNTIL',
    'UNTIL',
  );
  // Replace 108 with super clean altstack-only-sp version:
  defs.pop();
  def(P2BCFN.UNPK_SP_SUM,
    'SIZE', 24, 'DIV', 0, 'ROT', // [N(2), sumSp=0(1), blob(0)]
    'BEGIN',
      'DUP', 'SIZE', 'NIP', 768, 'GREATERTHAN', 'IF', 768, 'SPLIT', 'SWAP', 'ELSE', new Uint8Array(0), 'SWAP', 'ENDIF',
      // [N(3), sumSp(2), rest(1), chunk(0)]
      'BEGIN',
        24, 'SPLIT', 'SWAP', AFN.PK24_17, 'INVOKE', // [N(4), sumSp(3), rest(2), chunk'(1), sp_k(0)]
        'DUP', 'TOALTSTACK',
        3, 'ROLL', 'ADD', 'ROT', 'ROT',             // [N(3), sumSp'(2), rest(1), chunk'(0)]
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'SWAP', // [sumSp(1), N(0)] | alt:[sp_{N-1}..sp_0]
    'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 109. SPLIT_W20: [w7680B] -> [wC_19..wC_0 (wC_0 topmost, each 384B = 16 EFs!)]
  // Binary-halves 7680 -> 3840 -> 1920 first so total push cost is tiny (~0.05M)!
  def(P2BCFN.SPLIT_W20,
    3840, 'SPLIT',
    'SWAP', 1920, 'SPLIT', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
    1920, 'SPLIT', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
    // alt top-to-bottom: [q0(0..1920), q1, q2, q3] — wait: pushed q0 first -> q0 deepest?
    // Trace: [lo3840(1), hi3840(0)] -> SWAP -> [hi3840(1), lo3840(0)] -> 1920 SPLIT -> [q0(2), q1(1)]
    // Let's push 20 chunks onto altstack in forward order (wC_0 deepest .. wC_19 topmost), then pop 20 -> wC_19 deepest, wC_0 topmost!
    'DROP',
  );
  defs.pop();
  def(P2BCFN.SPLIT_W20,
    // [w7680B] -> 4 quarters [q3(deepest), q2, q1, q0(top)] on main stack, then split each quarter (5x384B) onto altstack!
    3840, 'SPLIT', 1920, 'SPLIT', 'ROT', 1920, 'SPLIT', // [q2(3), q3(2), q0(1), q1(0)]
    'SWAP', 3, 'ROLL', 3, 'ROLL', 'SWAP',               // wait: simpler! [lo, hi]:
    '2DROP', '2DROP',
  );
  defs.pop();
  def(P2BCFN.SPLIT_W20,
    // Simple 2-level split: split 7680 into [hi3840(1), lo3840(0)], split lo3840 (10x384B -> alt), then hi3840 (10x384B -> alt)!
    3840, 'SPLIT', 'SWAP',
    'BEGIN', 384, 'SPLIT', 'SWAP', 'TOALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    'BEGIN', 384, 'SPLIT', 'SWAP', 'TOALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    20, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // Fast w[idx] lookup from wC_19..wC_0 (20 items, wC_0 topmost at depth D):
  // [wC_19..wC_0 | <D items> | idx(0)] -> [..., w0(2), w1(1), w2(0)]
  const getW20Ops = (D) => [
    'DUP', 4, 'RSHIFTNUM', D + 1, 'ADD', 'PICK',
    'SWAP', 16, 'MOD', 24, 'MUL', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    HFN.UNPF_FAST, 'INVOKE',
  ];

  // 118. BUILD_DHDT: [dmB, fpWB, l0] -> [dh0..2, dt0..2] (canon)
  def(P2BCFN.BUILD_DHDT,
    0, 0, 0, 0, 0, 0, 0,
    'BEGIN',
      8, 'PICK', 'OVER', 24, 'MUL', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
      10, 'PICK', 4, 'PICK', 'ADD',
      13, 'PICK', 'OVER', 11, 'MOD', 24, 'MUL', HFN.GET_PK17, 'INVOKE',
      'SWAP', 11, 'LESSTHAN', 'IF',
        'DUP', 4, 'ROLL', 'MUL', 10, 'ROLL', 'ADD', 'TOALTSTACK',
        'DUP', 3, 'ROLL', 'MUL', 8, 'ROLL', 'ADD', 'TOALTSTACK',
        'MUL', 5, 'ROLL', 'ADD',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
        6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
      'ELSE',
        'DUP', 4, 'ROLL', 'MUL', 7, 'ROLL', 'ADD', 'TOALTSTACK',
        'DUP', 3, 'ROLL', 'MUL', 5, 'ROLL', 'ADD', 'TOALTSTACK',
        'MUL', 2, 'ROLL', 'ADD',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
        3, 'ROLL',
      'ENDIF',
      '1ADD', 'DUP', 7, 'NUMEQUAL',
    'UNTIL',
    'DROP',
    FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    '2DROP', 'DROP',
    ...Array(6).fill('FROMALTSTACK'),
  );

  // 114. ELF_L0_SUM_A: [sp_{N-1}..sp_0 | wC_19..wC_0 | pRel0, idx0, endIdx, pStep] -> [sa0, sa1, sa2] (canon)
  // Zero IF branches, zero 7 ROLLs! Only ~65 instrs/iter!
  {
    const sb = new StackBuilder(['pRel0', 'idx0', 'endIdx', 'pStep']);
    sb.roll('endIdx'); sb.roll('pStep');
    sb.push('sa0', 0); sb.push('sa1', 0); sb.push('sa2', 0);
    sb.roll('pRel0'); sb.roll('idx0');
    // 7 items above wC_0: [endIdx(6), pStep(5), sa0(4), sa1(3), sa2(2), pRel(1), idx(0)] -> sp_0 is at 7+20 = 27!
    sb.op(7, ['sa0', 'sa1', 'sa2'],
      'BEGIN',
        'OVER', 27, 'ADD', 'PICK',  // [endIdx(7), pStep(6), sa0(5), sa1(4), sa2(3), pRel(2), idx(1), spA(0)]
        'ROT', 'TOALTSTACK',        // alt:[pRel]
        'OVER', 'TOALTSTACK',       // alt:[pRel, idx]
        'TOALTSTACK',               // alt:[pRel, idx, spA] | [endIdx(5), pStep(4), sa0(3), sa1(2), sa2(1), idx(0)]
        ...getW20Ops(5),            // [endIdx(7), pStep(6), sa0(5), sa1(4), sa2(3), w0(2), w1(1), w2(0)]
        'FROMALTSTACK',             // [..., sa0(6), sa1(5), sa2(4), w0(3), w1(2), w2(1), spA(0)]
        'DUP', 2, 'ROLL', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK', // sa2' -> alt
        'DUP', 2, 'ROLL', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK', // sa1' -> alt
        'MUL', 'ADD',                                             // sa0'
        'FROMALTSTACK', 'FROMALTSTACK',                           // [endIdx(4), pStep(3), sa0'(2), sa1'(1), sa2'(0)]
        'FROMALTSTACK', 11, 'ADD',                                // idx'
        'FROMALTSTACK', 5, 'PICK', 'ADD', 'SWAP',                 // [endIdx(6), pStep(5), sa0'(4), sa1'(3), sa2'(2), pRel'(1), idx'(0)]
        'DUP', 7, 'PICK', 'GREATERTHANOREQUAL',
      'UNTIL',
      '2DROP',
      FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
      '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    def(P2BCFN.ELF_L0_SUM_A, ...sb.finish());
  }

  // 115. ELF_L0_SUM_AB: [sp_{N-1}..sp_0 | wC_19..wC_0 | pRel0, idx0, endIdx, pStep] -> [sa0..2, sb0..2] (canon)
  // Unconditional spA + spB (zero IF branches, zero 7 ROLLs!).
  {
    const sb3 = new StackBuilder(['pRel0', 'idx0', 'endIdx', 'pStep']);
    sb3.roll('endIdx'); sb3.roll('pStep');
    for (const nm of ['sa0', 'sa1', 'sa2', 'sb0', 'sb1', 'sb2']) sb3.push(nm, 0);
    sb3.roll('pRel0'); sb3.roll('idx0');
    // 10 items above wC_0: [endIdx(9), pStep(8), sa0(7)..sa2(5), sb0(4)..sb2(2), pRel(1), idx(0)] -> sp_0 at 30!
    sb3.op(10, ['sa0', 'sa1', 'sa2', 'sb0', 'sb1', 'sb2'],
      'BEGIN',
        'OVER', 31, 'ADD', 'PICK',    // spB = sp[pRel+1] (30+1=31)
        2, 'PICK', 31, 'ADD', 'PICK', // spA = sp[pRel] (11 above wC_0 -> 31)
        3, 'ROLL', 'TOALTSTACK',      // pRel -> alt
        2, 'PICK', 'TOALTSTACK',      // idx -> alt
        'SWAP', 'TOALTSTACK',         // spB -> alt | alt:[pRel, idx, spB]
        'SWAP',                       // [endIdx(9), pStep(8), sa0(7)..sa2(5), sb0(4)..sb2(2), spA(1), idx(0)]
        ...getW20Ops(9),              // [endIdx(11), pStep(10), sa0(9)..sa2(7), sb0(6)..sb2(4), spA(3), w0(2), w1(1), w2(0)]
        // 1. Update sb0..2 (directly below spA, w0..2) with spB from alt:
        'FROMALTSTACK',               // [..., sa0(10)..sa2(8), sb0(7)..sb2(5), spA(4), w0(3), w1(2), w2(1), spB(0)]
        'DUP', 2, 'PICK', 'MUL', 6, 'ROLL', 'ADD', 'TOALTSTACK', // sb2' -> alt
        'DUP', 3, 'PICK', 'MUL', 6, 'ROLL', 'ADD', 'TOALTSTACK', // sb1' -> alt
        3, 'PICK', 'MUL', 5, 'ROLL', 'ADD', 'TOALTSTACK',        // sb0' -> alt
        // Stack: [endIdx(8), pStep(7), sa0(6)..sa2(4), spA(3), w0(2), w1(1), w2(0)] | alt:[pRel, idx, sb2', sb1', sb0']
        // 2. Update sa0..2 consuming spA, w0..2:
        3, 'ROLL',                    // [..., sa0(6), sa1(5), sa2(4), w0(3), w1(2), w2(1), spA(0)]
        'DUP', 2, 'ROLL', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK', // sa2' -> alt
        'DUP', 2, 'ROLL', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK', // sa1' -> alt
        'MUL', 'ADD',                                             // sa0' on stack!
        // Pop sa1', sa2', sb0', sb1', sb2' in EXACT order!!
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        // Stack: [endIdx(7), pStep(6), sa0'(5)..sa2'(3), sb0'(2)..sb2'(0)] | alt:[pRel, idx]
        'FROMALTSTACK', 11, 'ADD',
        'FROMALTSTACK', 8, 'PICK', 'ADD', 'SWAP',
        'DUP', 10, 'PICK', 'GREATERTHANOREQUAL',
      'UNTIL',
      '2DROP',
      ...Array(6).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      '2DROP',
      ...Array(6).fill('FROMALTSTACK'),
    );
    def(P2BCFN.ELF_L0_SUM_AB, ...sb3.finish());
  }

  const w20Names = Array.from({length: 20}, (_, i) => `wC_${19 - i}`);
  const dropN = (n) => {
    const ops = [];
    if (n >= 4) ops.push(n >> 1, 'BEGIN', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP');
    else for (let k = 0; k < (n >> 1); k++) ops.push('2DROP');
    if (n & 1) ops.push('DROP');
    return ops;
  };

  // -------------------- Entry 100: PRE_W (unrolled 4-EF inner loop!)
  // Stack in: [ic(5069B), wBlob(8448B)] -> [1]
  {
    const sb = new StackBuilder(['ic', 'wBlob']);
    sb.roll('wBlob'); sb.op(1, 'wBlob', 'SIZE', 352 * 24, 'NUMEQUALVERIFY');
    emitInnerEqStack(sb); // pushes eh0..10 (11) + el0..31 (32)
    sb.drop('ic');
    sb.roll('wBlob');
    sb.push('h', 0);
    const chkW1 = [
      'DUP', 35, 'SWAP', 'SUB', 'PICK',
      2, 'PICK', FN.MULE_PK, 'INVOKE',
      3, 'ROLL', 24, 'SPLIT', 'ROT', 'ROT', AFN.PK24_17, 'INVOKE', 'NUMEQUALVERIFY',
      'ROT', 'ROT', '1ADD',
    ];
    sb.op(45, 'ok',
      'BEGIN',
        'SWAP', 768, 'SPLIT', 'TOALTSTACK',
        'OVER', 44, 'SWAP', 'SUB', 'PICK',
        0,
        'BEGIN',
          2, 'ROLL', 96, 'SPLIT', 'TOALTSTACK',
          'ROT', 'ROT',
          ...chkW1, ...chkW1, ...chkW1, ...chkW1,
          'ROT', 'DROP', 'FROMALTSTACK', 'ROT', 'ROT',
          'DUP', 32, 'NUMEQUAL',
        'UNTIL',
        '2DROP', 'DROP', 'FROMALTSTACK', 'SWAP',
        '1ADD', 'DUP', 11, 'NUMEQUAL',
      'UNTIL',
      '2DROP',
      ...dropN(43),
      1,
    );
    def(entryPreW, ...sb.finish());
  }

  // -------------------- Entry 102: PRE_EQ8 (verifies eq8Blob(6144B) == eq(rzc[0..7])[0..255], unrolled 4-EF!)
  // Stack in: [rzc(312B), eq8Blob(6144B)] -> [1]
  {
    const sb = new StackBuilder(['rzc', 'eq8Blob']);
    sb.roll('eq8Blob'); sb.op(1, 'eq8Blob', 'SIZE', 256 * 24, 'NUMEQUALVERIFY');
    sb.roll('rzc');
    const chkE1 = [
      'DUP', 35, 'SWAP', 'SUB', 'PICK',
      2, 'PICK', FN.MULE_PK, 'INVOKE',
      3, 'ROLL', 24, 'SPLIT', 'ROT', 'ROT', AFN.PK24_17, 'INVOKE', 'NUMEQUALVERIFY',
      'ROT', 'ROT', '1ADD',
    ];
    sb.op(2, 'ok',
      'DUP', 168, HFN.GET_PK17, 'INVOKE', 'TOALTSTACK',
      96, 'SPLIT', 72, 'SPLIT', 'DROP', 'TOALTSTACK',
      AFN.EXPAND_EQ4_PK, 'INVOKE',
      'FROMALTSTACK', HFN.UNP_FWD_PK, 'INVOKE', AFN.EXPAND_EQ3_PK, 'INVOKE',
      'FROMALTSTACK', 8,
      'BEGIN', 9, 'ROLL', 'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 'DUP', 'TOALTSTACK', HFN.SUB_PK, 'INVOKE', 'ROT', 'ROT', '1SUB', 'DUP', 'NOT', 'UNTIL',
      '2DROP',
      ...Array(8).fill('FROMALTSTACK'),
      'SWAP', 2, 'ROLL', 3, 'ROLL', 4, 'ROLL', 5, 'ROLL', 6, 'ROLL', 7, 'ROLL',
      32, 'ROLL', 0,
      'BEGIN',
        'SWAP', 384, 'SPLIT', 'TOALTSTACK',
        'OVER', 17, 'SWAP', 'SUB', 'PICK',
        0,
        'BEGIN',
          2, 'ROLL', 96, 'SPLIT', 'TOALTSTACK',
          'ROT', 'ROT',
          ...chkE1, ...chkE1, ...chkE1, ...chkE1,
          'ROT', 'DROP', 'FROMALTSTACK', 'ROT', 'ROT',
          'DUP', 16, 'NUMEQUAL',
        'UNTIL',
        '2DROP', 'DROP', 'FROMALTSTACK', 'SWAP',
        '1ADD', 'DUP', 16, 'NUMEQUAL',
      'UNTIL',
      '2DROP',
      ...dropN(32),
      1,
    );
    def(entryPreEq8, ...sb.finish());
  }

  // -------------------- Entry 101: PRE_SP (reads eq8[5*k] directly from eq8Blob + unrolled 4-EF!)
  // Stack in: [rzc(312B), eq8Blob(6144B), spBlob(7008B)] -> [1]
  {
    const sb = new StackBuilder(['rzc', 'eq8Blob', 'spBlob']);
    sb.roll('spBlob'); sb.op(1, 'spBlob', 'SIZE', 292 * 24, 'NUMEQUALVERIFY');
    sb.roll('eq8Blob'); sb.roll('rzc');
    const chkS1 = [
      'DUP', 11, 'ADD', 'PICK',
      2, 'PICK', FN.MULE_PK, 'INVOKE',
      3, 'ROLL', 24, 'SPLIT', 'ROT', 'ROT', AFN.PK24_17, 'INVOKE', 'NUMEQUALVERIFY',
      'ROT', 'ROT', '1ADD',
    ];
    sb.op(3, 'ok',
      'DUP', 288, HFN.GET_PK17, 'INVOKE', 'TOALTSTACK',
      192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
      '2DROP', '2DROP', 'DROP',
      'FROMALTSTACK', 7,
      'BEGIN', 'DUP', '1ADD', 'ROLL', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
      '2DROP', '2DROP', '2DROP',
      5760, 'SPLIT', 'DROP',
      'BEGIN',
        480, 'SPLIT', 'SWAP',
        120, 'SPLIT', 'SWAP', 24, 'SPLIT', 'DROP', AFN.PK24_17, 'INVOKE', 'TOALTSTACK',
        120, 'SPLIT', 'SWAP', 24, 'SPLIT', 'DROP', AFN.PK24_17, 'INVOKE', 'TOALTSTACK',
        120, 'SPLIT', 'SWAP', 24, 'SPLIT', 'DROP', AFN.PK24_17, 'INVOKE', 'TOALTSTACK',
        24, 'SPLIT', 'DROP', AFN.PK24_17, 'INVOKE', 'TOALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
      55, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      55, 'ROLL', 0,
      'BEGIN',
        'SWAP', 'DUP', 'SIZE', 'NIP', 1152, 'GREATERTHAN', 'IF', 1152, 'SPLIT', 'ELSE', new Uint8Array(0), 'ENDIF',
        'TOALTSTACK',
        'OVER', 2, 'ADD', 'PICK',
        0,
        'BEGIN',
          2, 'ROLL', 'DUP', 'SIZE', 'NIP', 96, 'GREATERTHAN', 'IF', 96, 'SPLIT', 'ELSE', new Uint8Array(0), 'ENDIF',
          'TOALTSTACK',
          'ROT', 'ROT',
          ...chkS1, ...chkS1, ...chkS1, ...chkS1,
          'ROT', 'DROP', 'FROMALTSTACK', 'ROT', 'ROT',
          2, 'PICK', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        '2DROP', 'DROP', 'FROMALTSTACK', 'SWAP',
        '1ADD', 'DUP', 7, 'NUMEQUAL',
      'UNTIL',
      '2DROP',
      ...dropN(55),
      1,
    );
    def(entryPreSp, ...sb.finish());
  }

  // -------------------- Entry 98: ELF ROM (2 modes: 0=l0[0..6]->144B, 1=l0[7..10]+hiTail->24B)
  // Stack in: [oe, preOutMe(912B), ic, wBlob(8448B), spBlob(7008B), a24, prevB(0|144B), mode(0|1)]
  {
    const sb = new StackBuilder(['oe', 'preOutMe', 'ic', 'wBlob', 'spBlob', 'a24', 'prevB', 'mode']);
    sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
    sb.pick('ic'); sb.op(1, 'fpWB',
      IC_OFF.GAMMA_LU, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', AFN.PK24_17, 'INVOKE',
      TAG_ROM, HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      'DUP', 6,
      'BEGIN',
        'OVER', HFN.PK17_TO_24, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
        '1SUB', 'DUP', 'IF', 'SWAP', 2, 'PICK', FN.MULE_PK, 'INVOKE', 'SWAP', 0, 'ELSE', 1, 'ENDIF',
      'UNTIL',
      '2DROP', 'DROP', 'FROMALTSTACK',
    );
    // Unpack sp[0..203] (4896B) + sumSp, and split w[0..319] (7680B) into wC_19..wC_0!
    const romSpNames = ['sumSp', ...Array.from({length: 204}, (_, i) => `sp_${203 - i}`)];
    sb.roll('spBlob'); sb.op(1, romSpNames, 204 * 24, 'SPLIT', 'DROP', P2BCFN.UNPK_SP_SUM, 'INVOKE');
    sb.roll('wBlob'); sb.op(1, w20Names, 320 * 24, 'SPLIT', 'DROP', P2BCFN.SPLIT_W20, 'INVOKE');

    // Balanced split: Mode 0 = l0 0..4 (A) + l0 5..7 (AB + i=318) (~6.8M); Mode 1 = l0 8..10 (AB) + hiTail (~7.0M)!
    const romMetaA = Uint8Array.from([6, 3, 0, 8, 5].flatMap((i0) => [i0, Math.floor((2 + 7 * i0) / 11)]));
    const romMeta57 = Uint8Array.from([2, 10, 7].flatMap((i0) => [i0, Math.floor((2 + 7 * i0) / 11)]));
    const romMeta810 = Uint8Array.from([4, 1, 9].flatMap((i0) => [i0, Math.floor((2 + 7 * i0) / 11)]));
    sb.pick('deltaMeB'); sb.pick('fpWB');
    sb.push(null, romMeta810); sb.push(null, romMetaA); sb.pick('mode');
    sb.op(3, 'meta', 'IF', 'DROP', 'ELSE', 'NIP', 'ENDIF');
    sb.roll('prevB');
    sb.op(1, ['ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2'],
      'SIZE', 'IF',
        'BEGIN', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
      'ELSE', 'DROP', 0, 0, 0, 0, 0, 0, 'ENDIF',
    );
    sb.pick('mode'); sb.op(1, 'l0', 'IF', 8, 'ELSE', 0, 'ENDIF');
    const romVars = ['dmB', 'fpWB', 'meta', 'ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2', 'l0'];
    const romLoopA = makeLoop(romVars, (rb) => {
      rb.roll('meta'); rb.op(1, ['ip2', 'meta'], 2, 'SPLIT');
      rb.roll('ip2'); rb.op(1, ['i0', 'p0'], 1, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP');
      rb.roll('p0'); rb.roll('i0'); rb.push('endIdx', 319); rb.push('pStep', 7);
      for (const nm of romVars) rb.roll(nm);
      rb.op(romVars.length, [], ...Array(romVars.length).fill('TOALTSTACK'));
      rb.op(4, ['sa0', 'sa1', 'sa2'], P2BCFN.ELF_L0_SUM_A, 'INVOKE');
      rb.op(0, [...romVars], ...Array(romVars.length).fill('FROMALTSTACK'));
      rb.pick('dmB'); rb.pick('fpWB'); rb.pick('l0');
      rb.op(3, ['dh0', 'dh1', 'dh2', 'dt0', 'dt1', 'dt2'], P2BCFN.BUILD_DHDT, 'INVOKE');
      rb.drop('dt2'); rb.drop('dt1'); rb.drop('dt0');
      rb.pick('dmB'); rb.pick('l0'); rb.op(2, 'dmL0', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
      rb.roll('ra0'); rb.roll('ra1'); rb.roll('ra2');
      rb.pick('sa0'); rb.pick('sa1'); rb.pick('sa2'); rb.roll('dmL0');
      rb.op(7, ['ra0', 'ra1', 'ra2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
      rb.roll('sa0'); rb.roll('sa1'); rb.roll('sa2');
      rb.roll('dh0'); rb.roll('dh1'); rb.roll('dh2');
      rb.op(6, ['fa0', 'fa1', 'fa2'], AFN.E3_MUL, 'INVOKE');
      rb.roll('rf0'); rb.roll('rf1'); rb.roll('rf2');
      rb.roll('fa0'); rb.roll('fa1'); rb.roll('fa2');
      rb.op(6, ['rf0', 'rf1', 'rf2'], P2BCFN.E3_ADD, 'INVOKE');
      rb.roll('l0'); rb.op(1, 'l0', '1ADD');
      rb.pick('meta'); rb.op(1, 'cond', 'SIZE', 'NIP', 'NOT');
      reorderFrame(rb, [...romVars, 'cond']);
    });
    const romLoopAB = makeLoop(romVars, (rb) => {
      rb.roll('meta'); rb.op(1, ['ip2', 'meta'], 2, 'SPLIT');
      rb.roll('ip2'); rb.op(1, ['i0', 'p0'], 1, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP');
      rb.roll('p0'); rb.roll('i0'); rb.push('endIdx', 318); rb.push('pStep', 7);
      for (const nm of romVars) rb.roll(nm);
      rb.op(romVars.length, [], ...Array(romVars.length).fill('TOALTSTACK'));
      rb.op(4, ['sa0', 'sa1', 'sa2', 'sb0', 'sb1', 'sb2'], P2BCFN.ELF_L0_SUM_AB, 'INVOKE');
      rb.op(0, [...romVars], ...Array(romVars.length).fill('FROMALTSTACK'));
      // When l0==6, add w[318]*sp_202 into sa0..2!
      rb.pick('l0'); rb.op(1, null, 6, 'NUMEQUAL');
      const d318 = rb.frame.length - 1;
      rb.op(1, ['f0', 'f1', 'f2'],
        'IF',
          d318 + 20 + 202, 'PICK', 'TOALTSTACK',
          318, ...getW20Ops(d318),
          'FROMALTSTACK',
          'DUP', 4, 'ROLL', 'MUL', FN.CANON17, 'INVOKE', 'TOALTSTACK',
          'DUP', 3, 'ROLL', 'MUL', FN.CANON17, 'INVOKE', 'TOALTSTACK',
          'MUL', FN.CANON17, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
        'ELSE', 0, 0, 0, 'ENDIF',
      );
      rb.roll('sa0'); rb.roll('sa1'); rb.roll('sa2');
      rb.roll('f0'); rb.roll('f1'); rb.roll('f2');
      rb.op(6, ['sa0', 'sa1', 'sa2'], P2BCFN.E3_ADD, 'INVOKE');
      rb.pick('dmB'); rb.pick('fpWB'); rb.pick('l0');
      rb.op(3, ['dh0', 'dh1', 'dh2', 'dt0', 'dt1', 'dt2'], P2BCFN.BUILD_DHDT, 'INVOKE');
      rb.pick('dmB'); rb.pick('l0'); rb.op(2, 'dmL0', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
      rb.roll('ra0'); rb.roll('ra1'); rb.roll('ra2');
      rb.pick('sa0'); rb.pick('sa1'); rb.pick('sa2'); rb.roll('dmL0');
      rb.op(7, ['ra0', 'ra1', 'ra2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
      rb.roll('sa0'); rb.roll('sa1'); rb.roll('sa2');
      rb.roll('dh0'); rb.roll('dh1'); rb.roll('dh2');
      rb.op(6, ['fa0', 'fa1', 'fa2'], AFN.E3_MUL, 'INVOKE');
      rb.roll('rf0'); rb.roll('rf1'); rb.roll('rf2');
      rb.roll('fa0'); rb.roll('fa1'); rb.roll('fa2');
      rb.op(6, ['rf0', 'rf1', 'rf2'], P2BCFN.E3_ADD, 'INVOKE');
      rb.roll('sb0'); rb.roll('sb1'); rb.roll('sb2');
      rb.roll('dt0'); rb.roll('dt1'); rb.roll('dt2');
      rb.op(6, ['fb0', 'fb1', 'fb2'], AFN.E3_MUL, 'INVOKE');
      rb.roll('rf0'); rb.roll('rf1'); rb.roll('rf2');
      rb.roll('fb0'); rb.roll('fb1'); rb.roll('fb2');
      rb.op(6, ['rf0', 'rf1', 'rf2'], P2BCFN.E3_ADD, 'INVOKE');
      rb.roll('l0'); rb.op(1, 'l0', '1ADD');
      rb.pick('meta'); rb.op(1, 'cond', 'SIZE', 'NIP', 'NOT');
      reorderFrame(rb, [...romVars, 'cond']);
    });
    sb.pick('mode');
    sb.op(romVars.length + 1, ['ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2'],
      'IF',
        ...romLoopAB,
      'ELSE',
        ...romLoopA,
        // Replace empty meta (depth 7) with romMeta57 and run l0=5,6,7 via romLoopAB!
        7, 'ROLL', 'DROP', romMeta57,
        7, 'ROLL', 7, 'ROLL', 7, 'ROLL', 7, 'ROLL', 7, 'ROLL', 7, 'ROLL', 7, 'ROLL',
        ...romLoopAB,
      'ENDIF',
      'DROP',
      ...Array(3).fill('TOALTSTACK'), // rf2, rf1, rf0 -> alt
      FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
      '2DROP', 'DROP',
      ...Array(6).fill('FROMALTSTACK'),
    );

    sb.roll('mode');
    const tailInNames = [...sb.frame.slice(0, -1)];
    const hiTail = (() => {
      const tb = new StackBuilder(tailInNames);
      tb.roll('a24'); tb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
      tb.push('acc', 0);
      tb.roll('outMeB'); tb.pick('oe'); tb.op(2, 'dDiffB', P2BCFN.BUILD_DDIFF, 'INVOKE');

      tb.pick('sp_203'); tb.renameTop(1, ['selP203']);
      tb.pick('sumSp'); tb.pick('selP203'); tb.op(2, 'selRomUpd', HFN.SUB_PK, 'INVOKE');

      // 5 deltaCur blocks at p in [0, 48, 96, 144, 192] using sp[p] & wC_19..0 directly on stack!
      tb.roll('dDiffB'); tb.pick('fpWB'); tb.push('p', 0);
      for (const nm of ['ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2']) tb.roll(nm);
      const dW0Dc = tb.depth('wC_0'); // top 9 items: [dDiffB(8), fpWB(7), p(6), ra0..2(5..3), rf0..2(2..0)]
      const sp0AtDcTop = dW0Dc + 20;  // sp_0 is 20 items below wC_0!
      tb.op(9, ['ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2'],
        'BEGIN',
          6, 'PICK', sp0AtDcTop, 'ADD', 'PICK', 'TOALTSTACK',
          0, 0, 0, 0, 0, 0, 0,
          'BEGIN',
            13, 'PICK', 11, 'MUL', 'OVER', 'ADD',
            'DUP', 2, 'GREATERTHANOREQUAL', 'IF',
              2, 'SUB', 'DUP', 7, 'DIV', 'SWAP', 7, 'MOD',
              'TOALTSTACK',
              ...getW20Ops(dW0Dc + 7),
              18, 'PICK', 4, 'PICK', 24, 'MUL', HFN.GET_PK17, 'INVOKE',
              'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'NOT', 'IF',
                'DUP', 4, 'PICK', 'MUL', 11, 'ROLL', 'ADD', 'TOALTSTACK',
                'DUP', 3, 'PICK', 'MUL', 10, 'ROLL', 'ADD', 'TOALTSTACK',
                'DUP', 2, 'PICK', 'MUL', 9, 'ROLL', 'ADD',
                'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
                10, 'ROLL', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL', 10, 'ROLL',
              'ENDIF',
              'TOALTSTACK',
              136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD',
              15, 'PICK', 'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
              24, 'MUL', HFN.GET_PK17, 'INVOKE', HFN.MULE_RAW, 'INVOKE', FN.UNPK_SK, 'INVOKE',
              'FROMALTSTACK',
              'DUP', 4, 'ROLL', 'MUL', 7, 'ROLL', 'ADD', 'TOALTSTACK',
              'DUP', 3, 'ROLL', 'MUL', 5, 'ROLL', 'ADD', 'TOALTSTACK',
              'MUL', 2, 'ROLL', 'ADD',
              'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
              3, 'ROLL',
            'ELSE', 'DROP', 'ENDIF',
            '1ADD', 'DUP', 11, 'NUMEQUAL',
          'UNTIL',
          'DROP',
          ...(() => {
            const fb = new StackBuilder(['dDiffB', 'fpWB', 'p', 'ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2', 'ba0', 'ba1', 'ba2', 'bf0', 'bf1', 'bf2']);
            fb.push('spp', 'FROMALTSTACK');
            for (const nm of ['ba0', 'ba1', 'ba2', 'bf0', 'bf1', 'bf2']) { fb.roll(nm); fb.op(1, nm, FN.CANON17, 'INVOKE'); }
            fb.roll('ra0'); fb.roll('ra1'); fb.roll('ra2');
            fb.roll('ba0'); fb.roll('ba1'); fb.roll('ba2'); fb.pick('spp');
            fb.op(7, ['ra0', 'ra1', 'ra2'], P2BCFN.E3_ADD_SC, 'INVOKE');
            fb.roll('rf0'); fb.roll('rf1'); fb.roll('rf2');
            fb.roll('bf0'); fb.roll('bf1'); fb.roll('bf2'); fb.roll('spp');
            fb.op(7, ['rf0', 'rf1', 'rf2'], P2BCFN.E3_ADD_SC, 'INVOKE');
            fb.roll('p'); fb.op(1, 'p', 48, 'ADD');
            fb.pick('p'); fb.op(1, 'cond', 240, 'NUMEQUAL');
            reorderFrame(fb, ['dDiffB', 'fpWB', 'p', 'ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2', 'cond']);
            return fb.finish();
          })(),
        'UNTIL',
        ...Array(6).fill('TOALTSTACK'),
        '2DROP', 'DROP',
        ...Array(6).fill('FROMALTSTACK'),
      );

      const pushC = (cName) => { tb.roll('a1'); tb.roll('acc'); tb.roll(cName); tb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
      const getOE = (idx, name = null) => { tb.pick('oe'); tb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };
      for (let j = 0; j < 3; j++) {
        getOE(64 + 16 + j); getOE(16 + j); tb.op(2, null, HFN.SUB_PK, 'INVOKE');
        tb.pick('selRomUpd'); tb.op(2, null, FN.MULE_PK, 'INVOKE');
        tb.roll(`ra${j}`); tb.op(2, 'cr', HFN.SUB_PK, 'INVOKE'); pushC('cr');
      }
      for (let j = 0; j < 3; j++) {
        getOE(64 + 19 + j); getOE(19 + j); tb.op(2, null, HFN.SUB_PK, 'INVOKE');
        tb.pick('selRomUpd'); tb.op(2, null, FN.MULE_PK, 'INVOKE');
        tb.roll(`rf${j}`); tb.op(2, 'cr', HFN.SUB_PK, 'INVOKE'); pushC('cr');
      }
      tb.drop('selRomUpd');

      const dW0 = tb.depth('wC_0');
      tb.push(null, 318); tb.op(1, ['w8_0', 'w8_1', 'w8_2'], ...getW20Ops(dW0));
      tb.push(null, 319); tb.op(1, ['w9_0', 'w9_1', 'w9_2'], ...getW20Ops(dW0 + 3));

      tb.push('r0', 0); tb.push('r1', 0); tb.push('r2', 0);
      tb.pick('w9_0'); tb.pick('w9_1'); tb.pick('w9_2');
      tb.pick('deltaMeB'); tb.op(1, null, 2 * 24, HFN.GET_PK17, 'INVOKE');
      tb.pick('selP203'); tb.op(2, null, FN.MULE_PK, 'INVOKE');
      tb.op(7, ['a203_0', 'a203_1', 'a203_2'], P2BCFN.E3_ADD_IN, 'INVOKE',
        FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK',
      );
      tb.roll('w8_0'); tb.roll('w8_1'); tb.roll('w8_2');
      tb.op(3, 'w8pk', 136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD');
      tb.roll('w9_0'); tb.roll('w9_1'); tb.roll('w9_2');
      tb.op(3, 'w9pk', 136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD');
      tb.roll('deltaMeB'); tb.roll('fpWB'); tb.pick('selP203');
      tb.roll('w8pk'); tb.roll('w9pk');
      for (const nm of ['f203_0', 'f203_1', 'f203_2', 'l']) tb.push(nm, 0);
      const p203Vars = ['dmB', 'fpWB', 'selP203', 'w8pk', 'w9pk', 'f203_0', 'f203_1', 'f203_2', 'l'];
      tb.op(p203Vars.length, ['f203_0', 'f203_1', 'f203_2'],
        ...makeLoop(p203Vars, (pb) => {
          pb.pick('l'); pb.op(1, null, 2, 'LESSTHAN');
          pb.pick('w8pk'); pb.pick('w9pk'); pb.pick('l');
          pb.op(4, ['wpk', 'kk'], 3, 'ROLL', 'IF', 'NIP', 5, 'ADD', 'ELSE', 'ROT', 'DROP', 2, 'SUB', 'ENDIF');
          pb.roll('wpk'); pb.pick('fpWB'); pb.roll('kk');
          pb.op(3, ['wf0', 'wf1', 'wf2'], 24, 'MUL', HFN.GET_PK17, 'INVOKE', HFN.MULE_RAW, 'INVOKE', FN.UNPK_SK, 'INVOKE');
          pb.pick('dmB'); pb.pick('l'); pb.op(2, null, 24, 'MUL', HFN.GET_PK17, 'INVOKE');
          pb.pick('selP203'); pb.op(2, 'dl', FN.MULE_PK, 'INVOKE');
          pb.roll('f203_0'); pb.roll('f203_1'); pb.roll('f203_2');
          pb.roll('wf0'); pb.roll('wf1'); pb.roll('wf2'); pb.roll('dl');
          pb.op(7, ['f203_0', 'f203_1', 'f203_2'], P2BCFN.E3_ADD_IN, 'INVOKE');
          pb.roll('l'); pb.op(1, 'l', '1ADD');
          pb.pick('l'); pb.op(1, 'cond', 9, 'NUMEQUAL');
          reorderFrame(pb, [...p203Vars, 'cond']);
        }),
        'DROP',
        FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
        '2DROP', '2DROP', 'DROP',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      );
      tb.pick('ic'); tb.op(1, ['pe0_0', 'pe0_1', 'pe0_2'], IC_OFF.PUB_ELF, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
      tb.roll('ic'); tb.op(1, ['pe1_0', 'pe1_1', 'pe1_2'], IC_OFF.PUB_ELF + 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
      for (let j = 0; j < 3; j++) {
        getOE(16 + j); tb.roll(`pe0_${j}`); tb.op(2, null, HFN.SUB_PK, 'INVOKE');
        tb.pick('selP203'); tb.op(2, null, FN.MULE_PK, 'INVOKE');
        tb.roll(`a203_${j}`); tb.op(2, 'cr', HFN.ADD_PK, 'INVOKE'); pushC('cr');
      }
      for (let j = 0; j < 3; j++) {
        getOE(19 + j); tb.roll(`pe1_${j}`); tb.op(2, null, HFN.SUB_PK, 'INVOKE');
        tb.pick('selP203'); tb.op(2, null, FN.MULE_PK, 'INVOKE');
        tb.roll(`f203_${j}`); tb.op(2, 'cr', HFN.ADD_PK, 'INVOKE'); pushC('cr');
      }
      tb.drop('selP203'); tb.drop('oe'); tb.drop('a1');
      tb.roll('acc'); tb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
      tb.ops.push(...dropN(tb.frame.length), 'FROMALTSTACK');
      return tb.ops;
    })();
    const loTail = (() => {
      const lb = new StackBuilder(tailInNames);
      for (const nm of ['ra0', 'ra1', 'ra2', 'rf0', 'rf1', 'rf2']) lb.roll(nm);
      lb.op(6, [], new Uint8Array(0), 6,
        'BEGIN', 'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', 'TOALTSTACK',
      );
      lb.ops.push(...dropN(lb.frame.length), 'FROMALTSTACK');
      return lb.ops;
    })();
    sb.op(sb.frame.length, 'outB', 'IF', ...hiTail, 'ELSE', ...loTail, 'ENDIF');
    def(entryRom, ...sb.finish());
  }

  // -------------------- Entry 99: ELF INIT (1 SINGLE INPUT, ~6.8M ops!)
  // Stack in: [oe, preOutMe(912B), wBlob(8448B), spBlob(7008B), a24] -> [24B p2c]
  {
    const sb = new StackBuilder(['oe', 'preOutMe', 'wBlob', 'spBlob', 'a24']);
    sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
    // Unpack sp[203..291] (89 EFs = 2136B) + sumSp, and split w[32..351] (7680B) into wC_19..wC_0 (m = idx-32 in 0..319)!
    const initSpNames = ['sumSp', ...Array.from({length: 89}, (_, i) => `sp_${291 - i}`)];
    sb.roll('spBlob'); sb.op(1, initSpNames, 203 * 24, 'SPLIT', 'NIP', P2BCFN.UNPK_SP_SUM, 'INVOKE');
    sb.roll('wBlob'); sb.op(1, w20Names, 32 * 24, 'SPLIT', 'NIP', P2BCFN.SPLIT_W20, 'INVOKE');

    const initMetaA = Uint8Array.from([8, 1, 5, 9, 2, 6, 10, 3].flatMap((m0) => [m0, Math.floor((2242 + 3 * m0) / 11) - 203]));
    const initMetaB = Uint8Array.from([7, 0, 4].flatMap((m0) => [m0, Math.floor((2242 + 3 * m0) / 11) - 203]));
    const accNames = ['i0_0', 'i0_1', 'i0_2', 'i1_0', 'i1_1', 'i1_2', 'i2_0', 'i2_1', 'i2_2', 'i3_0', 'i3_1', 'i3_2'];
    sb.roll('deltaMeB');
    sb.push('meta', initMetaA);
    for (const nm of accNames) sb.push(nm, 0);
    sb.push('l0', 0);
    const initVars = ['dmB', 'meta', ...accNames, 'l0'];
    // Loop 1: l0 = 0..7 (ELF_L0_SUM_A + E3_ADD_SC_RAW, i3 accumulates i3_sub = sum ta*dm[l0+3], ZERO SELECT_E3!)
    sb.op(initVars.length, initVars,
      ...makeLoop(initVars, (ib) => {
        ib.roll('meta'); ib.op(1, ['mp2', 'meta'], 2, 'SPLIT');
        ib.roll('mp2'); ib.op(1, ['m0', 'pRel0'], 1, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP');
        ib.roll('pRel0'); ib.roll('m0'); ib.push('endIdx', 320); ib.push('pStep', 3);
        for (const nm of initVars) ib.roll(nm);
        ib.op(initVars.length, [], ...Array(initVars.length).fill('TOALTSTACK'));
        ib.op(4, ['ta0', 'ta1', 'ta2'], P2BCFN.ELF_L0_SUM_A, 'INVOKE');
        ib.op(0, [...initVars], ...Array(initVars.length).fill('FROMALTSTACK'));
        for (let k = 0; k < 4; k++) {
          ib.roll(`i${k}_0`); ib.roll(`i${k}_1`); ib.roll(`i${k}_2`);
          if (k < 3) { ib.pick('ta0'); ib.pick('ta1'); ib.pick('ta2'); }
          else { ib.roll('ta0'); ib.roll('ta1'); ib.roll('ta2'); }
          ib.pick('dmB'); ib.pick('l0');
          if (k === 0) ib.op(2, null, 24, 'MUL', HFN.GET_PK17, 'INVOKE');
          else ib.op(2, null, k, 'ADD', 11, 'MOD', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
          ib.op(7, [`i${k}_0`, `i${k}_1`, `i${k}_2`], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
        }
        ib.roll('l0'); ib.op(1, 'l0', '1ADD');
        ib.pick('meta'); ib.op(1, 'cond', 'SIZE', 'NIP', 'NOT');
        reorderFrame(ib, [...initVars, 'cond']);
      }),
    );
    // Loop 2: l0 = 8..10 (ELF_L0_SUM_AB + E3_ADD_SC_RAW!)
    sb.drop('meta'); sb.push('meta', initMetaB);
    reorderFrame(sb, initVars);
    sb.op(initVars.length, accNames,
      ...makeLoop(initVars, (ib) => {
        ib.roll('meta'); ib.op(1, ['mp2', 'meta'], 2, 'SPLIT');
        ib.roll('mp2'); ib.op(1, ['m0', 'pRel0'], 1, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP');
        ib.roll('pRel0'); ib.roll('m0'); ib.push('endIdx', 320); ib.push('pStep', 3);
        for (const nm of initVars) ib.roll(nm);
        ib.op(initVars.length, [], ...Array(initVars.length).fill('TOALTSTACK'));
        ib.op(4, ['ta0', 'ta1', 'ta2', 'tb0', 'tb1', 'tb2'], P2BCFN.ELF_L0_SUM_AB, 'INVOKE');
        ib.op(0, [...initVars], ...Array(initVars.length).fill('FROMALTSTACK'));

        // Special l0==9 correction for m=319 (idx=351) at p=291
        ib.pick('l0'); ib.op(1, null, 9, 'NUMEQUAL');
        const dFor319 = ib.frame.length - 1;
        ib.op(1, ['c0', 'c1', 'c2'],
          'IF',
            dFor319 + 20 + 88, 'PICK', 'TOALTSTACK',
            319, ...getW20Ops(dFor319),
            'FROMALTSTACK',
            'DUP', 4, 'ROLL', 'MUL', FN.CANON17, 'INVOKE', 'TOALTSTACK',
            'DUP', 3, 'ROLL', 'MUL', FN.CANON17, 'INVOKE', 'TOALTSTACK',
            'MUL', FN.CANON17, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT', 'SWAP',
          'ELSE', 0, 0, 0, 'ENDIF',
        );
        for (let j = 0; j < 3; j++) { ib.pick(`tb${j}`); ib.roll(`c${j}`); ib.op(2, `tl${j}`, HFN.SUB_PK, 'INVOKE'); }
        // i0 += ta * dm[l0]
        ib.roll('i0_0'); ib.roll('i0_1'); ib.roll('i0_2');
        ib.pick('ta0'); ib.pick('ta1'); ib.pick('ta2');
        ib.pick('dmB'); ib.pick('l0'); ib.op(2, null, 24, 'MUL', HFN.GET_PK17, 'INVOKE');
        ib.op(7, ['i0_0', 'i0_1', 'i0_2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
        // i3sub += tl * dm[(l0+3)%11] (for l0>=8, always tl!)
        ib.roll('i3_0'); ib.roll('i3_1'); ib.roll('i3_2');
        ib.roll('tl0'); ib.roll('tl1'); ib.roll('tl2');
        ib.pick('dmB'); ib.pick('l0'); ib.op(2, null, 3, 'ADD', 11, 'MOD', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
        ib.op(7, ['i3_0', 'i3_1', 'i3_2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
        // i1 += (l0<=9 ? ta : tb) * dm[(l0+1)%11]
        ib.roll('i1_0'); ib.roll('i1_1'); ib.roll('i1_2');
        ib.pick('ta0'); ib.pick('ta1'); ib.pick('ta2');
        ib.pick('tb0'); ib.pick('tb1'); ib.pick('tb2');
        ib.pick('l0'); ib.op(1, null, 9, 'LESSTHANOREQUAL');
        ib.op(7, ['s0', 's1', 's2'], P2BCFN.SELECT_E3, 'INVOKE');
        ib.pick('dmB'); ib.pick('l0'); ib.op(2, null, '1ADD', 11, 'MOD', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
        ib.op(7, ['i1_0', 'i1_1', 'i1_2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
        // i2 += (l0<=8 ? ta : tb) * dm[(l0+2)%11]
        ib.roll('i2_0'); ib.roll('i2_1'); ib.roll('i2_2');
        ib.roll('ta0'); ib.roll('ta1'); ib.roll('ta2');
        ib.roll('tb0'); ib.roll('tb1'); ib.roll('tb2');
        ib.pick('l0'); ib.op(1, null, 8, 'LESSTHANOREQUAL');
        ib.op(7, ['s0', 's1', 's2'], P2BCFN.SELECT_E3, 'INVOKE');
        ib.pick('dmB'); ib.pick('l0'); ib.op(2, null, 2, 'ADD', 11, 'MOD', 24, 'MUL', HFN.GET_PK17, 'INVOKE');
        ib.op(7, ['i2_0', 'i2_1', 'i2_2'], P2BCFN.E3_ADD_SC_RAW, 'INVOKE');
        ib.roll('l0'); ib.op(1, 'l0', '1ADD');
        ib.pick('meta'); ib.op(1, 'cond', 'SIZE', 'NIP', 'NOT');
        reorderFrame(ib, [...initVars, 'cond']);
      }),
      'DROP',
      ...Array(12).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      '2DROP',
      ...Array(12).fill('FROMALTSTACK'),
    );
    // Finalize i3 = i0 - i3_sub!
    for (let j = 0; j < 3; j++) {
      sb.pick(`i0_${j}`); sb.roll(`i3_${j}`); sb.op(2, `i3_${j}`, HFN.SUB_PK, 'INVOKE');
    }

    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    sb.roll('outMeB'); sb.pick('oe'); sb.op(2, 'dDiffB', P2BCFN.BUILD_DDIFF, 'INVOKE');

    sb.pick('sp_203'); sb.renameTop(1, ['selP203']);
    sb.pick('sumSp'); sb.renameTop(1, ['selInitAll']);
    sb.pick('selInitAll'); sb.roll('selP203'); sb.op(2, 'selInitUpd', HFN.SUB_PK, 'INVOKE');

    // Fast direct 2-block deltaCur at p in [240 (m0=132), 288 (m0=308)] — ZERO loops, ZERO IF, ZERO reorderFrame!
    for (let l = 0; l < 11; l++) {
      sb.pick('dDiffB'); sb.op(1, `dd_${l}`, l * 24, HFN.GET_PK17, 'INVOKE');
    }
    sb.drop('dDiffB');
    for (const [pVal, m0] of [[240, 132], [288, 308]]) {
      const dW0Now = sb.depth('wC_0');
      for (let k = 0; k < 5; k++) {
        sb.push(null, m0 + k);
        sb.op(1, [`wm${k}_0`, `wm${k}_1`, `wm${k}_2`], ...getW20Ops(dW0Now + 3 * k));
      }
      const accLinear = (outPfx, pairs) => {
        for (let j = 0; j < 3; j++) {
          pairs.forEach(([wk, dl], idx) => {
            sb.pick(`wm${wk}_${j}`); sb.pick(`dd_${dl}`);
            if (idx === 0) sb.op(2, `${outPfx}_${j}`, 'MUL');
            else sb.op(3, `${outPfx}_${j}`, 'MUL', 'ADD');
          });
          sb.roll(`${outPfx}_${j}`); sb.op(1, `${outPfx}_${j}`, FN.CANON17, 'INVOKE');
        }
      };
      accLinear('b0', [[1, 1], [2, 4], [3, 7], [4, 10]]);
      accLinear('b1', [[1, 2], [2, 5], [3, 8]]);
      accLinear('b2', [[0, 0], [1, 3], [2, 6], [3, 9]]);
      accLinear('b3s', [[0, 1], [1, 4], [2, 7], [3, 10]]);
      for (let j = 0; j < 3; j++) {
        sb.pick(`b0_${j}`); sb.roll(`b3s_${j}`); sb.op(2, `b3_${j}`, HFN.SUB_PK, 'INVOKE');
      }
      for (let k = 4; k >= 0; k--) { sb.drop(`wm${k}_2`); sb.drop(`wm${k}_1`); sb.drop(`wm${k}_0`); }
      for (let m = 0; m < 4; m++) {
        sb.roll(`i${m}_0`); sb.roll(`i${m}_1`); sb.roll(`i${m}_2`);
        sb.roll(`b${m}_0`); sb.roll(`b${m}_1`); sb.roll(`b${m}_2`);
        sb.pick(`sp_${pVal}`);
        sb.op(7, [`i${m}_0`, `i${m}_1`, `i${m}_2`], P2BCFN.E3_ADD_SC, 'INVOKE');
      }
    }
    for (let l = 10; l >= 0; l--) sb.drop(`dd_${l}`);

    const pushC = (cName) => { sb.roll('a1'); sb.roll('acc'); sb.roll(cName); sb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
    const getOE = (idx, name = null) => { sb.pick('oe'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };
    for (let m = 0; m < 4; m++) {
      for (let j = 0; j < 3; j++) {
        getOE(64 + 16 + 3 * m + j); sb.pick('selInitAll'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
        getOE(16 + 3 * m + j); sb.pick('selInitUpd'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
        sb.op(2, null, 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE');
        sb.roll(`i${m}_${j}`); sb.op(2, 'ci', HFN.SUB_PK, 'INVOKE'); pushC('ci');
      }
    }
    sb.drop('selInitAll'); sb.drop('selInitUpd'); sb.drop('oe'); sb.drop('a1');
    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryInit, ...sb.ops);
  }

  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...Object.values(P2BCFN), ...reservedIds, entryRom, entryInit, entryPreW, entryPreSp, entryPreEq8,
    98, 99, 100, 101, 102,
  ]);
  const frozenOrigIds = new Set(Object.values(P2BCFN));
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}

