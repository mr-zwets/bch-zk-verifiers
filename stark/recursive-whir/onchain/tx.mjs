// Complete End-to-End 1-Transaction, 12-Input BCH-2026 CashVM Verifier for Recursive-WHIR (Gate 2a):
//   - Outer Non-ZK M0=19 (8,192 x 64, N_NEXT=32, DEG_ZC=8, ZK=False, GKR=False)
//   - 3-Round SHA256-WHIR: LB0=9, K=[5,4,4], m_fin=6 (64 EFs = 1,536 B), Q=[23,16,13], H=[23,23,22], 0 B leaf salts
//   - Strict provable conservative [BCIKS20] Johnson soundness: Outer 128.84 bits, Inner 131.84 bits -> E2E 128.67 bits (> 128 bits!)
//   - Full 6-part Outer Recursive AIR (4-ary DM-GL20 + Inner WHIR + Inner MiniVM) + Inner-Public evaluators — ZERO stubs!
//   - Exact 12-input zero-dummy-padding layout (every input <= 10,000 B, total tx <= 100,000 B, 0 B malleability, sizeConstant: true):
//       IN  0: HEAD + CHK_IC + IP_B     [pub96(96), prog320(320), phead(5864), shared, T0p1_Lb(512)]
//       IN  1: CODE_CORE + EVAL_AIR_IN  [blob1, AUX_INPUB(144), AUX_AIR6(144)]
//       IN  2: AIR_A0                   [blob_a0, blob_airIn, T0p1_La(2304), T1p0_La(768)]
//       IN  3: AIR_A1a + EVAL_INPUB_A   [blob_a1a, outEvals(2304), INNER_CHAL(2808)]
//       IN  4: AIR_A1b                  [blob_airK, blob_a1b, T0p0_Lb(2048)]
//       IN  5: AIR_B0aB1                [blob_b0b, AUX_OUT(96), T1p0_Lb(4224)]
//       IN  6: AIR_B0b                  [blob_b0ab1, T0p0_Lc(256), T2_Lc(1920)]
//       IN  7: TREE-0p0 (12 leaves)     [OUT48(48), len2(2), sibs(7424), T2_Lb(1536)]
//       IN  8: TREE-0p1 (11 leaves)     [OUT48(48), len2(2), sibs(6848), T2_La(1536)]
//       IN  9: TREE-1p0 (13 leaves)     [OUT48(48), len2(2), sibs(8000), T1p1_All(1152)]
//       IN 10: TREE-1p1 ( 3 leaves)     [OUT48(48), len2(2), sibs(2048), T0p0_La(768)]
//       IN 11: TREE-2   (13 leaves)     [len2(2), sibs(7584), blob_inpubA]
//   - Single shared <= 75 B P2S locking bytecode R across ALL 12 inputs!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, INV_16, W28_INV, W27_INV, W26_INV, W23,
} from './lib/kernels.mjs';
import {
  buildRecCoreOpsDefs, buildCheckInnerChalCanonOps, HFN,
} from './lib/rec_ops.mjs';
import {buildRecAirKernelDefs, AFN_PINNED_IDS} from './lib/rec_air_kernels.mjs';
import {buildRecAirPartA0} from './lib/rec_air_part_a0.mjs';
import {buildRecAirPartA1a} from './lib/rec_air_part_a1a.mjs';
import {buildRecAirPartA1b} from './lib/rec_air_part_a1b.mjs';
import {buildRecAirPartB0aB1} from './lib/rec_air_part_b0ab1.mjs';
import {buildRecAirPartB0b} from './lib/rec_air_part_b0b.mjs';
import {buildEvalAirInBody, buildEvalInPubABody} from './lib/rec_air_inpub.mjs';
import {evalOuterAirPartsJS, INNER_PROD_CFG} from './lib/rec_air_ref.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u32le, u16le, encodeEF, efAdd, efMul, efSq, efZero, normPow3,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, parseRecOuterProof, shardPrunedMultiproof, domainHeader,
  LOG_ROWS, K0, K1, K2, Q0, Q1, Q2, TREE0_H, TREE1_H, TREE2_H, M1, M2, M_FINAL,
  DEG_ZC, N_COLS, PUB_BYTES_LEN, PROG_BYTES_LEN, INNER_CHAL_BYTES,
  OUT_EVALS_BYTES, FINAL_POLY_BYTES,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const N_INPUTS = 12;
export const SHARED_PREF_LEN = 1368;
export const AUX_OUT_BYTES = 96;    // AUX24_W(24) || SIGMA_NEXT(24) || T_VAL(24) || SIGMA_COL(24)
export const AUX_INPUB_BYTES = 144; // airEval || tShift || sigCol || sigNext || w0 || clExp (6 x 24 B)
export const AUX_AIR6_BYTES = 144;  // partA0 || partA1a || partA1b || partB0a || partB0b || partB1 (6 x 24 B)

// Exact leaf sharding & mathematical worst-case pruned Merkle sibling byte targets (H = [23, 23, 22]):
//   H=23: 12 leaves -> 232 sibs (7,424 B); 11 -> 214 (6,848 B); 13 -> 250 (8,000 B); 3 -> 64 (2,048 B)
//   H=22: 13 leaves -> 237 sibs (7,584 B)
export const Q0_SHARDS = [12];            // IN 7 (12 leaves), IN 8 (11 leaves)
export const Q1_SHARDS = [13];            // IN 9 (13 leaves), IN 10 ( 3 leaves)
export const T0_SIB_PAD_TARGETS = [7424, 6848];
export const T1_SIB_PAD_TARGETS = [8000, 2048];
export const T2_SIB_PAD_TARGET = 7584;

// Split-leaf chunk sizes (exact leaf boundaries, 0 B malleability!)
const T0P0_LA_BYTES  = 3 * 256;  //   768 B on IN 10 (last push)
const T0P0_LB_BYTES  = 8 * 256;  // 2,048 B on IN 4 (last push)
const T0P0_LC_BYTES  = 1 * 256;  //   256 B on IN 6 (push 1)
const T0P1_LA_BYTES  = 9 * 256;  // 2,304 B on IN 2 (push 2)
const T0P1_LB_BYTES  = 2 * 256;  //   512 B on IN 0 (last push)
const T1P0_LA_BYTES  = 2 * 384;  //   768 B on IN 2 (last push)
const T1P0_LB_BYTES  = 11 * 384; // 4,224 B on IN 5 (last push)
const T1P1_ALL_BYTES = 3 * 384;  // 1,152 B on IN 9 (last push, unsplit!)
const T2_LA_BYTES    = 4 * 384;  // 1,536 B on IN 8 (last push)
const T2_LB_BYTES    = 4 * 384;  // 1,536 B on IN 7 (last push)
const T2_LC_BYTES    = 5 * 384;  // 1,920 B on IN 6 (last push)

// Fixed disjoint OP_DEFINE ID namespaces:
//   blob1 (CODE_CORE): 0..69 & -2..-55
//   blob_airK        : 70..89 & -56..-75
//   per-input blobs  : 90..127 & -76..-127 (entry = 98; airK loader = 126; part loader = 127)
const AIRK_LOAD_ID = 126;
const PART_LOAD_ID = 127;
const PART_ENTRY_ID = 98;

const HFN_CTX        = 52;
const HFN_READ_SH    = 53;
const HFN_PUSH_RCN   = 55;
const HFN_MULE_RAW   = 56;
const ROLE_HEAD      = 58;
const ROLE_CODE_CORE = 59;
const ROLE_AIR_A0    = 60;
const ROLE_AIR_A1A   = 61;
const ROLE_AIR_A1B   = 62;
const ROLE_AIR_B0AB1 = 63;
const ROLE_AIR_B0B   = 64;
const ROLE_T01       = 65;
const ROLE_T2        = 67;
const HFN_POW_EF_PK  = 68;
const HFN_LOAD_AIRK  = 69;

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};

export function headOffsets(foldPowIn, queryPowIn) {
  const fpArr = normPow3(foldPowIn);
  const qpArr = normPow3(queryPowIn);
  const fp = (i) => (fpArr[i] > 0 ? 8 : 0);
  const qp = (i) => (qpArr[i] > 0 ? 8 : 0);

  const pubHdr = pushPrefix(PUB_BYTES_LEN);   // 2 B
  const progHdr = pushPrefix(PROG_BYTES_LEN); // 3 B
  const pubOff = pubHdr.length;               // 2
  const stInOff = pubOff + 32;                // 34
  const stOutOff = pubOff + 64;               // 66
  const progOff = pubOff + PUB_BYTES_LEN + progHdr.length; // 101

  const rt0Len = 32;
  const zcLen = LOG_ROWS * DEG_ZC * 24;       // 2,496
  const shLen = LOG_ROWS * 48 + 24;           // 648
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);
  const r1Len = K1 * (48 + fp(1)) + 32 + 24 + qp(1);
  const r2PreLen = K2 * (48 + fp(2));
  const fpLen = FINAL_POLY_BYTES;             // 1,536
  const finLen = M_FINAL * 48 + qp(2);
  const pheadLen = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen + fpLen + finLen;
  const phHdr = pushPrefix(pheadLen);         // 3 B
  const phOff = progOff + PROG_BYTES_LEN + phHdr.length; // 424
  const shStart = phOff + pheadLen;
  const fpOffInHead = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen;
  return {
    pubOff, stInOff, stOutOff, progOff,
    rt0Len, zcLen, shLen, r0Len, r1Len, r2PreLen, fpLen, finLen,
    pheadLen, phHdr, phOff, shStart, fpOffInHead,
  };
}

const encLen = (n) => pushPrefix(n).length + n;
const IN0_TAIL_BYTES = encLen(T0P1_LB_BYTES); // 515 B

// Reads SHARED via pinned helper HFN_READ_SH (saves ~180 B in blob1!)
function readHeadSharedBody(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
    'SPLIT', 'SWAP',
    'OVER', 'SIZE', 'NIP', IN0_TAIL_BYTES, 'NUMEQUALVERIFY',
    'NIP',
  ];
}
const readHeadShared = () => [HFN_READ_SH, 'INVOKE'];

const readFirstPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readSecondPush = (inIdx, firstLen, len) => {
  const skip = encLen(firstLen);
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', skip, 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readLastPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  const tot = hdr.length + len;
  return [
    inIdx, 'INPUTBYTECODE', 'SIZE', tot, 'SUB', 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
  ];
};

const readFromEnd = (inIdx, len, afterEncodedBytes) => {
  const hdr = pushPrefix(len);
  const tail = hdr.length + len + afterEncodedBytes;
  return [
    inIdx, 'INPUTBYTECODE', 'SIZE', tail, 'SUB', 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readOutEvals  = (meta) => readSecondPush(3, meta.a1a.len, OUT_EVALS_BYTES);
const readAuxOut    = (meta) => readSecondPush(5, meta.b0b.len, AUX_OUT_BYTES);
const readAuxInpub  = ()     => readFromEnd(1, AUX_INPUB_BYTES, encLen(AUX_AIR6_BYTES));
const readInnerChal = ()     => readLastPush(3, INNER_CHAL_BYTES);
const readAuxAir6   = ()     => readLastPush(1, AUX_AIR6_BYTES);
const readT0p1La    = ()     => readFromEnd(2, T0P1_LA_BYTES, encLen(T1P0_LA_BYTES));
const readT0p0Lc    = ()     => readFromEnd(6, T0P0_LC_BYTES, encLen(T2_LC_BYTES));

// Load a SHA-256 pinned per-input blob into PART_LOAD_ID and execute its OP_DEFINEs (defining PART_ENTRY_ID = 98!)
const loadPinnedBlob = (readOps, expectedHash) => [
  ...readOps, 'DUP', 'SHA256', expectedHash, 'EQUALVERIFY',
  PART_LOAD_ID, 'DEFINE', PART_LOAD_ID, 'INVOKE',
];

// ===================================================================== ROLE 58: HEAD + EVAL_INPUB_A (IN 0)
function buildRoleHead(cfg, off, meta) {
  const foldPow = normPow3(cfg.foldPow);
  const queryPow = normPow3(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));
  const ops = [];

  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY',
  ];

  // Entry stack: [PUB96(4), PROG320(3), PHEAD(2), SHARED(1), T0p1_Lb(0)]
  ops.push(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T0P1_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    3, 'PICK', 'SIZE', PUB_BYTES_LEN, 'NUMEQUALVERIFY',
    32, 'SPLIT',                                              // [..., PROG_HASH(32), ST_64(64)]
    4, 'PICK', 'SIZE', PROG_BYTES_LEN, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', 3, 'ROLL', 'EQUALVERIFY',                // SHA256(PROG320) == PROG_HASH
    64, 'SPLIT', 'NIP',                                       // PROG_IMM (256 B = 32 u64le)
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'DROP',                                        // [PUB96(2), PHEAD(1), SHARED(0)]
  );

  // 1. Compute CTX, absorb PUB96||CTX, absorb & canon-check INNER_CHAL (from IN 3), observe rt0 -> check SHARED[0..32]
  ops.push(
    HFN_CTX, 'INVOKE',
    INIT_ST, B0, 'CAT', 4, 'ROLL', 'CAT', 'SWAP', 'CAT', 'SHA256', // [PHEAD(2), SHARED(1), st1(0)]
    ...readInnerChal(),
    ...buildCheckInnerChalCanonOps(),                         // Fix A: canon-check all 351 u64le < P!
    'DUP', 'TOALTSTACK',                                      // alt: [ichal] (reused by EVAL_INPUB_B at end!)
    FN.OBS, 'INVOKE',                                         // [PHEAD(2), SHARED(1), st2(0)]
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',                     // alt: [ichal, remPhead] | [SHARED(2), st2(1), rt0(0)]
    'DUP', ...chkSh(3, 0, 32),
    FN.OBS, 'INVOKE',                                         // [SHARED(1), st3(0)]
  );

  // 2. Outer Deg-8 Zerocheck (LOG_ROWS = 13, Non-ZK, initial claim = 0!)
  //    Pre-slices zcStream(2,496 B) from remPhead so SC_DEG8 splits 2.5 KB instead of 5.8 KB (-150k ops!)
  ops.push(
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 1176, 24), // alphaAir
    new Uint8Array(0), LOG_ROWS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                            // alt: [ichal, remPhead, tau(312)]
    'FROMALTSTACK', 'FROMALTSTACK',                           // [SHARED(3), st(2), tau(1), remPhead(0)]
    off.zcLen, 'SPLIT', 'TOALTSTACK',                         // alt: [ichal, postZcPhead] | [SHARED(3), st(2), tau(1), zcStream(0)]
    'SWAP', 'TOALTSTACK',                                     // alt: [ichal, postZcPhead, tau] | [SHARED(2), st(1), zcStream(0)]
    'SWAP', LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,                  // [SHARED(6), 13(5), zcStream(4), st(3), 0, 0, 0]
    FN.SC_DEG8, 'INVOKE',                                     // [SHARED(6), empty(5), st'(4), zc0..zc2, rZc(0)]
    'DUP', ...chkSh(7, 552, 312),
    5, 'ROLL', 'DROP',                                        // drop empty zcStream
    4, 'ROLL', ...readOutEvals(meta), FN.OBS, 'INVOKE',       // observe outEvals(2,304 B) from IN 5!
    'TOALTSTACK',                                             // alt: [ichal, postZcPhead, tau, st''] | [SHARED(4), zc0..zc2, rZc(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',     // alt: [ichal, postZcPhead, st''] | [SHARED(5), zc0..zc2, rZc(1), tau(0)]
    FN.EVAL_EQ, 'INVOKE',                                     // [SHARED(4), zc0..zc2, eq_pk(0)]
    // Combine AUX_AIR6[0..144] = p0..p5 using shared alpha powers a2..a64 (16 MULE_PKs vs 41 -> -170k ops on IN 0!)
    4, 'PICK', 1176, HFN.GET_PK17, 'INVOKE',                  // [..., eq_pk(1), a1(0)]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [a1, a2]
    'TUCK', FN.MULE_PK, 'INVOKE',                             // [a2, a3]
    'OVER', 'DUP', FN.MULE_PK, 'INVOKE',                      // [a2, a3, a4]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [a2, a3, a4, a8]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [a2, a3, a4, a8, a16]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [a2, a3, a4, a8, a16, a32]
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',                       // [a2(6), a3(5), a4(4), a8(3), a16(2), a32(1), a64(0)]
    2, 'ROLL', 2, 'PICK', FN.MULE_PK, 'INVOKE',               // [a2(6), a3(5), a4(4), a8(3), a32(2), a64(1), a48(0)]
    'DUP', 6, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',     // alt: [..., a51=a48*a3]
    2, 'ROLL', 5, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', // alt: [..., a51, a35=a32*a3]
    'OVER', 5, 'PICK', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',    // alt: [..., a51, a35, a67=a64*a3]
    2, 'PICK', FN.MULE_PK, 'INVOKE', 5, 'ROLL', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', // alt: [..., a51, a35, a67, a58]
    FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE', 'TOALTSTACK', // alt: [..., a51, a35, a67, a58, a79]
    ...readAuxAir6(), 24, 'SPLIT', 'SWAP', ...pk24To17,       // [..., eq_pk(2), rem120(1), acc=p0(0)]
    'BEGIN',
      'FROMALTSTACK', FN.MULE_PK, 'INVOKE',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
      'ADD', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'SWAP',
      'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'NIP',                                                    // [SHARED(5), zc0..zc2, eq_pk(1), airV_pk(0)]
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',     // alt: [ichal, st''] | [SHARED(1), postZcPhead(0)]
  ); // Stack: [SHARED(1), remPhead'(0)] | alt: [ichal, st'']

  // 3. Outer Deg-2 Shift Sumcheck (LOG_ROWS = 13, Non-ZK; SIGMA_NEXT & T_VAL verified in IN 1!)
  ops.push(
    'FROMALTSTACK',                                           // [SHARED(2), remPhead(1), st(0)]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(3, 1200, 24), // betaSh
    ...readAuxOut(meta),                                      // [SHARED(3), remPhead(2), st(1), AUX96(0)]
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',                    // [..., AUX24_W(3), SIGMA_NEXT(2), T_VAL(1), SIGMA_COL(0)]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [AUX24_W]
    'TOALTSTACK', 'TOALTSTACK',                               // alt: [AUX24_W, SIGMA_COL, T_VAL] | [SHARED(3), remPhead(2), st(1), SIGMA_NEXT(0)]
    FN.UNP_EF, 'INVOKE',
    0, LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',                                     // [SHARED(6), remPhead'(5), st'(4), sh0..sh2, rSh(0)]
    ...chkSh(6, 864, 312),                                    // [SHARED(5), remPhead'(4), st'(3), sh0..sh2]
    4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',                     // alt: [..., remPhead''] | [SHARED(5), st'(4), sh0..sh2, sigSh(0)]
    4, 'ROLL', 'OVER', FN.OBS, 'INVOKE', 'TOALTSTACK',        // alt: [..., remPhead'', st''] | [SHARED(4), sh0..sh2, sigSh(0)]
    'DUP', FN.UNP_EF, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [..., ss0..ss2, st'', remPhead'', T_VAL]
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',                // alt: [AUX24_W, SIGMA_COL, st'', remPhead'']
    FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
    'SWAP', 'TOALTSTACK',                                     // alt: [AUX24_W, SIGMA_COL, st'', remPhead'', sigSh]
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  ); // Stack: [SHARED(0)] | alt: [AUX24_W, SIGMA_COL, st'', remPhead'', sigSh]

  // 4. Combine into initial WHIR claim: SIGMA_COL + eta * sigma_shift (Non-ZK!)
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [SHARED(3), sigSh(2), remPhead(1), st(0)]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(4, 1224, 24), // gammaCol
    FN.SQZ_EF, 'INVOKE',                                      // [SHARED(6), sigSh(5), remPhead(4), st'(3), e0..e2]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(7, 1248, 24), // eta
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',   // [SHARED(5), remPhead(4), st'(3), cl0..cl2] | alt: [AUX24_W]
    5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK', // alt: [AUX24_W, qStream]
  );

  const addShardS = (inIdx) => [
    ...readFirstPush(inIdx, 48), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
  ];
  const verifyNextQ = (qCount, treeH) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << treeH, 3, 'ROLL', 3, 'ROLL',
    FN.SQZ_Q_VERIFY, 'INVOKE',
  ];

  // 5. WHIR ROUND 0 (K0=5, Q0=23, H=23, Tree 0 shards = IN 7, 8)
  ops.push(
    th(foldPow[0]), K0, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 96, 120),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 32, 32),
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(5, 1272, 24),
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN.OBS, 'INVOKE',
    ...(queryPow[0] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(queryPow[0]), FN.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(Q0, TREE0_H),
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(10, 1296, 24),
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...addShardS(7), ...addShardS(8),
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 6. WHIR ROUND 1 (K1=4, Q1=16, H=23, Tree 1 shards = IN 9, 10)
  ops.push(
    th(foldPow[1]), K1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 216, 96),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 64, 32),
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(5, 1320, 24),
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN.OBS, 'INVOKE',
    ...(queryPow[1] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(queryPow[1]), FN.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(Q1, TREE1_H),
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(10, 1344, 24),
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...addShardS(9), ...addShardS(10),
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 7. WHIR ROUND 2 (K2=4, Q2=13, H=22) + Explicit a_final (1,536 B) + Final 6-rd SC + Terminal Check!
  ops.push(
    th(foldPow[2]), K2, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 312, 96),
    4, 'ROLL', FINAL_POLY_BYTES, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    'FROMALTSTACK', 'SWAP',
    0, M_FINAL, 3, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 408, 144),
    ...(queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(queryPow[2]), FN.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(Q2, TREE2_H), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    FN.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',                            // claim == AUX24_W (verified in IN 1!)
    'DROP',
  ); // Stack is now EMPTY!

  // 8. Piggybacked inline EVAL_INPUB_B (ZERO airK load needed! Reuses ichal from altstack!):
  //    Verifies clExp24 == fFin * (w0 + wOod + ch.sum_w0) == AUX_INPUB[120..144]!
  ops.push(
    'FROMALTSTACK',                                           // [ichal]
    'DUP', 824, HFN.GET_PK17, 'INVOKE',                       // [ichal, g0]
    1, 'PICK', 776, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',      // ood_z1(24)
    2, 'PICK', 584, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',     // z1(192)
    HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17,
    FN.MULE_PK, 'INVOKE',                                     // [ichal, wOod]
    1, 'PICK', 80, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',      // a_final_in(384)
    2, 'PICK', 680, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',      // alphas_fin(96)
    FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17,                     // [ichal, wOod, fFin]
    2, 'PICK', 872, HFN.GET_PK17, 'INVOKE',                   // [ichal, wOod, fFin, sumW0]
    ...readAuxInpub(), 96, 'SPLIT', 'NIP', 24, 'SPLIT',       // [..., sumW0, w0_24, clExp24]
    'TOALTSTACK',
    ...pk24To17, 'ADD', 'ROT', 'ADD', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY', 'DROP', 1,
  );
  return asm(...ops);
}

// ===================================================================== ROLE 59: CODE_CORE + EVAL_AIR_IN (IN 1)
function buildRoleCodeCore(off, meta) {
  // Entry stack: [blob1(2), AUX_INPUB(144B)(1), AUX_AIR6(144B)(0)]
  const ops = [
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', AUX_AIR6_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AUX_INPUB_BYTES, 'NUMEQUALVERIFY',
    24, 'SPLIT', 'DROP', 'TOALTSTACK',                        // alt: [auxInpub[0..24] = airEvalPub]
    'DROP',                                                   // drop blob1
    ...readAuxOut(meta),                                      // [AUX_OUT(0)]
    ...readOutEvals(meta),                                    // [AUX_OUT(1), outEvals(0)]
    ...readHeadShared(off),                                   // [AUX_OUT(2), outEvals(1), SH(0)]

    // 1. AUX24_W = a_final(alphaFin) * W_FINAL_V (Non-ZK EVAL_W0_REC!)
    'DUP', 96, 'SPLIT', 'NIP', 456, 'SPLIT', 'DROP',          // zFull (456 B)
    1, 'PICK', 552, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',     // rZc
    2, 'PICK', 864, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',     // rSh
    3, 'PICK', 1224, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // gammaCol
    4, 'PICK', 1200, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // betaSh
    5, 'PICK', 1248, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // eta
    FN.EVAL_W0_REC, 'INVOKE',                                 // [AUX_OUT, outEvals, SH, w0, w1, w2]
    3, 'PICK', 1272, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // zOod0
    4, 'PICK', 216, 'SPLIT', 'NIP', 336, 'SPLIT', 'DROP',     // z1
    HFN.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 1296, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...[7, 8].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ]),
    3, 'PICK', 1320, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // zOod1
    4, 'PICK', 312, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',     // z2
    HFN.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 1344, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...[9, 10].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ]),
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', FINAL_POLY_BYTES, 'SPLIT', 'DROP',
    4, 'PICK', 408, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP',     // alphaFin
    FN.EVAL_FINAL_MLE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',      // alt: [AUX24_W]

    // 2. SIGMA_NEXT = HORNER_BLOB_CANON(next_eval(768 B), COLSK(betaSh))
    1, 'PICK', N_COLS * 24, 'SPLIT', 'NIP',
    1, 'PICK', 1200, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 3. T_VAL = EVAL_SHIFT_T_13(rZc, rSh)
    'DUP', 552, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    1, 'PICK', 864, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    FN.EVAL_SHIFT_T_13, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 4. SIGMA_COL = HORNER_BLOB_CANON(col_eval(1,536 B), COLSK(gammaCol))
    1, 'PICK', N_COLS * 24, 'SPLIT', 'DROP',
    1, 'PICK', 1224, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
    'NIP', 'NIP', 'EQUALVERIFY',                              // Stack is now EMPTY!

    // 5. Piggybacked EVAL_AIR_IN: verifies AUX_INPUB[0..24] (already on alt!) == airEvalPub!
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readSecondPush(2, meta.a0.len, meta.airIn.len), meta.airIn.hash),
    0, 'INPUTBYTECODE', off.progOff, 'SPLIT', 'NIP', PROG_BYTES_LEN, 'SPLIT', 'DROP', // prog320
    0, 'INPUTBYTECODE', off.stInOff, 'SPLIT', 'NIP', 64, 'SPLIT', 'DROP', 32, 'SPLIT', // stIn, stOut
    ...readInnerChal(),
    PART_ENTRY_ID, 'INVOKE',                                  // [airEvalPub_24]
    'FROMALTSTACK', 'EQUALVERIFY', 1,
  ];
  return asm(...ops);
}

// Shared helper HFN_PUSH_RCN: reads SH ONCE, pushes [rZc(312), col(1536), nxt(768)], saves [alphaAir(24)] on alt!
const pushRcnBody = (meta) => [
  ...readHeadShared(),
  'DUP', 1176, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'TOALTSTACK', // alt: [alphaAir]
  552, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',                      // rZc
  ...readOutEvals(meta), N_COLS * 24, 'SPLIT',                    // col(1536), nxt(768)
];
const checkAuxAir6Slice = (byteOff) => [
  ...readAuxAir6(),
  ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []),
  24, 'SPLIT', 'DROP', 'EQUALVERIFY',
];

// ===================================================================== ROLE 60: AIR_A0 (IN 2)
function buildRoleAirA0(off, meta) {
  // Entry stack: [blob_a0, blob_airIn, T0p1_La(2304), T1p0_La(768)]
  return asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T1P0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0P1_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.airIn.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.a0.hash, 'EQUALVERIFY',
    PART_LOAD_ID, 'DEFINE', PART_LOAD_ID, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    HFN_PUSH_RCN, 'INVOKE',
    'FROMALTSTACK',
    PART_ENTRY_ID, 'INVOKE',
    ...checkAuxAir6Slice(0),
    1,
  );
}

// ===================================================================== ROLE 61: AIR_A1a + EVAL_INPUB_A (IN 3)
function buildRoleAirA1a(off, meta) {
  // Entry stack: [blob_a1a, outEvals(2304), INNER_CHAL(2808)]
  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY',
    'TOALTSTACK',                                             // alt: [ichal]
    'SIZE', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.a1a.hash, 'EQUALVERIFY',
    PART_LOAD_ID, 'DEFINE', PART_LOAD_ID, 'INVOKE',           // defines Part A1a (entry 98) directly from stack!
    HFN_LOAD_AIRK, 'INVOKE',

    // 1. EVAL_INPUB_A (entry 97, blob_inpubA is last push on IN 11!)
    'FROMALTSTACK', 'DUP', 'TOALTSTACK',                      // [ichal] | alt: [ichal]
    ...readLastPush(11, meta.inpubA.len), 'DUP', 'SHA256', meta.inpubA.hash, 'EQUALVERIFY',
    125, 'DEFINE', 125, 'INVOKE',
    97, 'INVOKE',                                             // [out96]
    ...readAuxInpub(), 24, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
    'EQUALVERIFY',

    // 2. Part A1a: [rZc, col, nxt, ichal, alphaAir] -> AUX_AIR6[24..48]
    HFN_PUSH_RCN, 'INVOKE',                                   // alt: [ichal, alphaAir] | [rZc, col, nxt]
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',                   // [rZc, col, nxt, ichal, alphaAir]
    PART_ENTRY_ID, 'INVOKE',
    ...checkAuxAir6Slice(24),
    1,
  );
}

// ===================================================================== ROLE 62: AIR_A1b (IN 4)
function buildRoleAirA1b(off, meta) {
  // Entry stack: [blob_airK, blob_a1b, T0p0_Lb(2048)]
  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0P0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.a1b.hash, 'EQUALVERIFY',
    PART_LOAD_ID, 'DEFINE', PART_LOAD_ID, 'INVOKE',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    AIRK_LOAD_ID, 'DEFINE', AIRK_LOAD_ID, 'INVOKE',
    HFN_PUSH_RCN, 'INVOKE',
    ...readInnerChal(),
    'FROMALTSTACK',
    PART_ENTRY_ID, 'INVOKE',
    ...checkAuxAir6Slice(48),
    1,
  );
}

// ===================================================================== ROLE 63: AIR_B0aB1 (IN 5)
function buildRoleAirB0aB1(off, meta) {
  // Entry stack: [blob_b0b, AUX_OUT(96), T1p0_Lb(4224)]
  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T1P0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', AUX_OUT_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.b0b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readFirstPush(6, meta.b0ab1.len), meta.b0ab1.hash),
    HFN_PUSH_RCN, 'INVOKE',                                   // alt: [alphaAir] | [rZc, col, nxt]
    0, 'INPUTBYTECODE', off.pubOff, 'SPLIT', 'NIP', PUB_BYTES_LEN, 'SPLIT', 'DROP', // pub96
    HFN_CTX, 'INVOKE',                                        // ctx32
    ...readInnerChal(),                                       // ichal
    ...readAuxInpub(), 120, 'SPLIT', 'NIP',                   // clExp24
    'FROMALTSTACK',                                           // alphaAir
    PART_ENTRY_ID, 'INVOKE',                                  // [partB0a(24) || partB1(24)]
    24, 'SPLIT',
    ...checkAuxAir6Slice(120),
    ...checkAuxAir6Slice(72),
    1,
  );
}

// ===================================================================== ROLE 64: AIR_B0b (IN 6)
function buildRoleAirB0b(off, meta) {
  // Entry stack: [blob_b0ab1, T0p0_Lc(256), T2_Lc(1920)]
  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T2_LC_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0P0_LC_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.b0ab1.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readFirstPush(5, meta.b0b.len), meta.b0b.hash),
    HFN_PUSH_RCN, 'INVOKE',                                   // alt: [alphaAir] | [rZc, col, nxt]
    ...readInnerChal(),
    ...readAuxInpub(), 96, 'SPLIT', 'DROP',                   // auxInpub96
    'FROMALTSTACK',                                           // alphaAir
    PART_ENTRY_ID, 'INVOKE',
    ...checkAuxAir6Slice(96),
    1,
  );
}

// ===================================================================== SHARED QUERY EXTRACTOR & PADDED SIBS UNPACKER
function unpackSibsPadded(targetOps) {
  return [
    'DUP', 'SIZE', 'NIP', ...targetOps, 'DUP', 'TOALTSTACK', 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'FROMALTSTACK', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  ];
}

function extractTreeQSlice(treeIdx) {
  const ops = ['DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP'];
  if (treeIdx >= 1) ops.push(1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP');
  if (treeIdx >= 2) ops.push(1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q1, 'ADD', 'SPLIT', 'NIP');
  ops.push(1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP');
  if (treeIdx === 0) {
    // IN 7 (12 leaves -> 48 B), IN 8 (<=11 leaves)
    ops.push(
      'INPUTINDEX', 7, 'NUMEQUAL', 'IF', 48, 'SPLIT', 'DROP', 0,
      'ELSE', 48, 'SPLIT', 'NIP', 12,
      'ENDIF',
    );
  } else if (treeIdx === 1) {
    // IN 9 (8 leaves -> 32 B), IN 10 (<=8 leaves)
    ops.push(
      'INPUTINDEX', 9, 'NUMEQUAL', 'IF', 32, 'SPLIT', 'DROP', 0,
      'ELSE', 32, 'SPLIT', 'NIP', 8,
      'ENDIF',
    );
  } else {
    // IN 11 (all <=13 leaves!)
    ops.push(0);
  }
  return ops;
}

// ===================================================================== ROLE 65: UNIFIED TREE-0 & TREE-1 (IN 7..10!)
//   Single shared role (-280 B in blob1!) + deferred-CANON17 raw Kronecker sumW/sumS (-490k ops across IN 7..10!)
function buildRoleTree01Unified(off, meta) {
  const isT0 = ['INPUTINDEX', 9, 'LESSTHAN'];
  const ops = [
    // Assemble [OUT48, leaves, len2, sibs] from each input's exact packed layout!
    ...isT0, 'IF',
      'INPUTINDEX', 7, 'NUMEQUAL', 'IF',
        // IN 7: [OUT48, len2, sibs(7424), T2_Lb(1536)]
        'DEPTH', 4, 'NUMEQUALVERIFY',
        'SIZE', T2_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
        ...readLastPush(10, T0P0_LA_BYTES),
        ...readLastPush(4, T0P0_LB_BYTES), 'CAT',
        ...readT0p0Lc(), 'CAT',
        'ROT', 'ROT',
      'ELSE',
        // IN 8: [OUT48, len2, sibs(6848), T2_La(1536)]
        'DEPTH', 4, 'NUMEQUALVERIFY',
        'SIZE', T2_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
        ...readT0p1La(),
        ...readLastPush(0, T0P1_LB_BYTES), 'CAT',
        'ROT', 'ROT',
      'ENDIF',
    'ELSE',
      'DEPTH', 4, 'NUMEQUALVERIFY',
      'INPUTINDEX', 9, 'NUMEQUAL', 'IF',
        // IN 9: [OUT48, len2, sibs(8000), T1p1_All(1152)]
        'SIZE', T1P1_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
        ...readLastPush(2, T1P0_LA_BYTES),
        ...readLastPush(5, T1P0_LB_BYTES), 'CAT',
        'ROT', 'ROT',
      'ELSE',
        // IN 10: [OUT48, len2, sibs(2048), T0p0_La(768)]
        'SIZE', T0P0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
        ...readLastPush(9, T1P1_ALL_BYTES),
        'ROT', 'ROT',
      'ENDIF',
    'ENDIF',
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...unpackSibsPadded([
      ...isT0, 'IF',
        'INPUTINDEX', 7, 'NUMEQUAL', 'IF', T0_SIB_PAD_TARGETS[0], 'ELSE', T0_SIB_PAD_TARGETS[1], 'ENDIF',
      'ELSE',
        'INPUTINDEX', 9, 'NUMEQUAL', 'IF', T1_SIB_PAD_TARGETS[0], 'ELSE', T1_SIB_PAD_TARGETS[1], 'ENDIF',
      'ENDIF',
    ]),
    ...readHeadShared(off),
    // Extract qSlice & lo:
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'INPUTINDEX', 7, 'NUMEQUAL', 'IF', 48, 'SPLIT', 'DROP', 0, 'ELSE', 48, 'SPLIT', 'NIP', 12, 'ENDIF',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'INPUTINDEX', 9, 'NUMEQUAL', 'IF', 52, 'SPLIT', 'DROP', 0, 'ELSE', 52, 'SPLIT', 'NIP', 13, 'ENDIF',
    'ENDIF',
    'TOALTSTACK',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', ...isT0, 'IF', 256, 'ELSE', 384, 'ENDIF', 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', ...isT0, 'NOTIF', 32, 'SPLIT', 'NIP', 'ENDIF', 32, 'SPLIT', 'DROP',
    TREE0_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',

    // Compute gamma and gp = gamma^(lo + 2); save [gp_S, gamma_S] onto altstack; keep [gamma_W, gp_W] on main
    1, 'PICK', ...isT0, 'IF', 1296, 'ELSE', 1344, 'ENDIF', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE', ...pk17,
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',

    // Single MK_POW(wInvDom, 6) table -> Pass 1 (ybi -> alt), Pass 2 (u = POW6(2^23-idx)^(32|16) -> u_blob)
    ...isT0, 'IF', W28_INV, 'ELSE', W27_INV, 'ENDIF', 6, FN.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    8, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW6, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    new Uint8Array(0), 'TOALTSTACK',
    8, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 1 << TREE0_H, 'SWAP', 'SUB', FN.POW6, 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      ...isT0, 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK',

    // Evaluate sumW against OUT48[24..48] using 2-bit paired PREP_EQ2 + deferred-CANON17 raw Kronecker acc!
    //   <= 12 leaves x 15*P^2 = 180*P^2 < 256*P^2 -> ZERO CANON17 inside loop (-245k ops!)
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK', ...isT0, 'IF', 216, 'SPLIT', 'NIP', 336, 'ELSE', 312, 'SPLIT', 'NIP', 240, 'ENDIF', 'SPLIT', 'DROP',
    FN.PREP_EQ2, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', ...isT0, 'IF', M1 / 2, 'ELSE', M2 / 2, 'ENDIF', 'SWAP',
      FN.EVAL_EQ_POW_BASE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    ...isT0, 'IF', 2 * M1, 'ELSE', 2 * M2, 'ENDIF', 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
    HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',

    // Pair leaves with ybi & fold -> check sumS against OUT48[0..24] (deferred-CANON17 raw Kronecker acc!)
    'DROP',
    ...isT0, 'IF', 96, 'SPLIT', 'NIP', 120, 'ELSE', 216, 'SPLIT', 'NIP', 96, 'ENDIF', 'SPLIT', 'DROP', 'SWAP',
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', ...isT0, 'IF', 256, 'ELSE', 384, 'ENDIF', 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
    ...isT0, 'IF', INV_32, 'ELSE', INV_16, 'ENDIF', 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',

    'DEPTH', 2, 'SUB', 'ROLL',
    ...isT0, 'IF',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
    'ENDIF',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',

    'BEGIN',
      ...isT0, 'IF',
        12, 'ROLL', 12, 'ROLL', FN.FOLD_T0_BASE_K5, 'INVOKE',
      'ELSE',
        13, 'ROLL', 13, 'ROLL', FN.FOLD_EXT_K4, 'INVOKE', 'DROP',
      'ENDIF',
      FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
      ...isT0, 'IF', 11, 'ELSE', 12, 'ENDIF', 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY', 1,
  ];
  return asm(...ops);
}

// ===================================================================== ROLE 67: TREE-2 (IN 11, 13 leaves, K2=4, H=22, m_fin=6)
function buildRoleTree2(off, meta) {
  const leafBytes = 384;
  const ops = [
    // Entry stack: [len2(2), sibs(7584), blob_inpubA]
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', meta.inpubA.len, 'NUMEQUALVERIFY', 'DROP',
    ...readLastPush(8, T2_LA_BYTES),
    ...readLastPush(7, T2_LB_BYTES), 'CAT',
    ...readLastPush(6, T2_LC_BYTES), 'CAT',                  // leaves = T2_La(1152) || T2_Lb(1536) || T2_Lc(2304) (4,992 B)
    'ROT', 'ROT',                                             // [leaves, len2, sibs]
    ...unpackSibsPadded([T2_SIB_PAD_TARGET]),
    ...readHeadShared(off),
    ...extractTreeQSlice(2), 'DROP',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', leafBytes, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    TREE2_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    1, 'PICK', 312, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
    -1, 'TOALTSTACK',
    W26_INV, 6, FN.MK_POW, 'INVOKE',
    6, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW6, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP',
    new Uint8Array(0), 4, 'PICK',
    'BEGIN',
      'SIZE', leafBytes, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'FROMALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    -1, 'TOALTSTACK',
    'BEGIN',
      13, 'ROLL', 13, 'ROLL',
      FN.FOLD_EXT_K4, 'INVOKE',
      'TOALTSTACK', FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      12, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL',
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', FINAL_POLY_BYTES, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',
      FN.FINAL_EVAL, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      6, 'ROLL', INV_16, 'MUL', P, 'MOD', FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    64, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

/**
 * Compile the complete 12-input BCH-2026 P2S verifier program for recursive-whir (Gate 2a)!
 */
export function buildProgram(cfg, {
  innerCfg = INNER_PROD_CFG,
  compact = true,
  maxCodeLen = 9920,
} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const recCoreDefs = buildRecCoreOpsDefs();

  // Fixed disjoint ID reservation sets -> zero OP_DEFINE collisions across blob1 / blob_airK / per-input blobs!
  //   Note: IN 3 runs BOTH blob_inpubA (entry=97, helpers in 90..96 & -76..-92) AND blob_a1a (entry=98, helpers in 99..124 & -93..-127)!
  const airKReserved = new Set([
    ...rangeIds(-55, 69), ...rangeIds(90, 127), ...rangeIds(-127, -76),
  ]);
  const inpubAReserved = new Set([
    ...rangeIds(-75, 89), 91, 92, 93, ...rangeIds(98, 127), ...rangeIds(-127, -101), 97,
  ]);
  const a1aReserved = new Set([
    ...rangeIds(-100, 97), 125, AIRK_LOAD_ID, PART_LOAD_ID, PART_ENTRY_ID,
  ]);
  const partReserved = new Set([
    ...rangeIds(-75, 89), 125, AIRK_LOAD_ID, PART_LOAD_ID, PART_ENTRY_ID,
  ]);

  const blobAirK = buildRecAirKernelDefs({compact, reservedIds: airKReserved});
  const blobA0 = buildRecAirPartA0({compact, reservedIds: partReserved});
  const blobA1a = buildRecAirPartA1a({compact, reservedIds: a1aReserved});
  const blobA1b = buildRecAirPartA1b({compact, reservedIds: partReserved});
  const blobB0aB1 = buildRecAirPartB0aB1(innerCfg, {compact, reservedIds: partReserved});
  const blobB0b = buildRecAirPartB0b({compact, reservedIds: partReserved});
  const blobAirIn = buildEvalAirInBody({compact, reservedIds: partReserved});
  const blobInpubA = buildEvalInPubABody({compact, reservedIds: inpubAReserved, entryId: 97});

  const blobs = {
    airK: blobAirK, a0: blobA0, a1a: blobA1a, a1b: blobA1b,
    b0ab1: blobB0aB1, b0b: blobB0b, airIn: blobAirIn, inpubA: blobInpubA,
  };
  const meta = Object.fromEntries(
    Object.entries(blobs).map(([k, b]) => [k, {len: b.length, hash: sha256(b)}]),
  );

  // Small shared helper in blob1:
  //   69. HFN_LOAD_AIRK: reads blob_airK from IN 4 push 0, verifies SHA256, defines & invokes AIRK_LOAD_ID!
  const loadAirKBody = asm(
    ...readFirstPush(4, meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    AIRK_LOAD_ID, 'DEFINE', AIRK_LOAD_ID, 'INVOKE',
  );

  const rHead = buildRoleHead(cfg, off, meta);
  const rCodeCore = buildRoleCodeCore(off, meta);
  const rAirA0 = buildRoleAirA0(off, meta);
  const rAirA1a = buildRoleAirA1a(off, meta);
  const rAirA1b = buildRoleAirA1b(off, meta);
  const rAirB0aB1 = buildRoleAirB0aB1(off, meta);
  const rAirB0b = buildRoleAirB0b(off, meta);
  const rT01 = buildRoleTree01Unified(off, meta);
  const rT2 = buildRoleTree2(off, meta);

  // Dispatch (12 inputs): 0..6 -> 58..64, 7..10 -> 65, 11 -> 67
  const dispatch = asm(
    'INPUTINDEX',
    'DUP', 7, 'LESSTHAN', 'IF', 58, 'ADD',
    'ELSE', 11, 'LESSTHAN', 'IF', 65, 'ELSE', 67, 'ENDIF', 'ENDIF',
    'INVOKE',
  );

  // Pin every ID invoked by blob_airK or any per-input blob, PLUS reserve [70..127] and [-127..-56]!
  const pinnedIds = new Set([
    ...rangeIds(70, 127), ...rangeIds(-127, -56),
    HFN_CTX, HFN_READ_SH, HFN_PUSH_RCN, HFN_MULE_RAW,
    ROLE_HEAD, ROLE_CODE_CORE, ROLE_AIR_A0, ROLE_AIR_A1A, ROLE_AIR_A1B, ROLE_AIR_B0AB1, ROLE_AIR_B0B,
    ROLE_T01, ROLE_T2, HFN_POW_EF_PK, HFN_LOAD_AIRK,
    FN.MULE, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_F, FN.UNP_EF, FN.PK_EF,
    FN.MK_POW, FN.POW6, FN.COLSK, FN.PAIRK, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.P_PK, FN.MULE_PK,
    FN.EVAL_EQ, FN.EVAL_SHIFT_T_13, FN.EVAL_FINAL_MLE,
    HFN.UNPF_FAST, HFN.GET_PK17, HFN.UNP_PK_CANON, HFN.UNP_FWD_PK,
    HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK, HFN.EVAL_EQ_POW_EF, HFN.PK17_TO_24,
  ]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_F, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.COLSK, FN.PAIRK, FN.QUAD_STEP, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17,
    FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG8, FN.SQZ_Q_VERIFY, FN.P_PK,
    FN.POW6, FN.FOLD_T0_BASE_K5, FN.FOLD_EXT_K4, FN.PREP_EQ2, FN.EQ2_STEP, FN.EVAL_EQ_POW_BASE,
    HFN.UNPF_FAST, HFN.PK17_TO_24, HFN_MULE_RAW,
    HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK, HFN.GET_PK17, HFN.UNP_PK_CANON, HFN.UNP_FWD_PK, HFN.HORNER_BLOB_CANON,
  ]);
  const hotOrigIds = new Set([FN.MK_POW, FN.EVAL_FINAL_MLE, FN.FINAL_EVAL, FN.PACK_FP, FN.EVAL_SHIFT_T_13, FN.EVAL_EQ]);

  const muleRawBody = asm('MUL', 85, 'NUM2BIN', 51, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD');
  const roleDefs = [
    asm(ctxCode(), HFN_CTX, 'DEFINE'),
    asm(asm(...readHeadSharedBody(off)), HFN_READ_SH, 'DEFINE'),
    asm(asm(...pushRcnBody(meta)), HFN_PUSH_RCN, 'DEFINE'),
    asm(muleRawBody, HFN_MULE_RAW, 'DEFINE'),
    asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    asm(rHead, ROLE_HEAD, 'DEFINE'),
    asm(rCodeCore, ROLE_CODE_CORE, 'DEFINE'),
    asm(rAirA0, ROLE_AIR_A0, 'DEFINE'),
    asm(rAirA1a, ROLE_AIR_A1A, 'DEFINE'),
    asm(rAirA1b, ROLE_AIR_A1B, 'DEFINE'),
    asm(rAirB0aB1, ROLE_AIR_B0AB1, 'DEFINE'),
    asm(rAirB0b, ROLE_AIR_B0B, 'DEFINE'),
    asm(rT01, ROLE_T01, 'DEFINE'),
    asm(rT2, ROLE_T2, 'DEFINE'),
  ];
  const rawBlob = Uint8Array.from([
    ...coreDefs, ...recCoreDefs,
    ...roleDefs.flatMap((d) => [...d]),
    ...dispatch,
  ]);
  const rawCoreLen = rawBlob.length;
  let codeCoreBlob, compactStats = null;
  if (compact) {
    compactStats = compactProgram(rawBlob, {
      pinnedIds, frozenOrigIds, hotOrigIds,
      maxOutlines: 180, minSave: 2, hotMinBytes: 12, hotMinTokens: 5, skipLoops: false,
    });
    codeCoreBlob = compactStats.bytecode;
  } else {
    codeCoreBlob = rawBlob;
  }

  if (codeCoreBlob.length > maxCodeLen) {
    throw new Error(`CODE_CORE blob ${codeCoreBlob.length} B > ${maxCodeLen} B (raw ${rawCoreLen} B)`);
  }

  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);

  // Single ~70 B P2S locking bytecode R shared by ALL 12 inputs!
  const locking = asm(
    'TXINPUTCOUNT', N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', p0.length, 'SPLIT', 'SWAP', p0, 'EQUALVERIFY',
    codeCoreBlob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h0, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );

  if (locking.length > 201) {
    throw new Error(`P2S locking bytecode ${locking.length} B > 201 B!`);
  }
  return {locking, codeCoreBlob, blobs, meta, innerCfg, rawCoreLen, compactStats, off, h0};
}

function padSibs(sibsBuf, targetLen) {
  if (sibsBuf.length > targetLen) {
    throw new Error(`sibs length ${sibsBuf.length} exceeds PAD_TARGET ${targetLen}`);
  }
  const out = new Uint8Array(targetLen);
  out.set(sibsBuf, 0);
  return [u16le(sibsBuf.length / 32), out];
}

/**
 * Build the complete 12-input BCH-2026 spending transaction for a REAL recursive-whir proof!
 */
export function buildSpendTx(prog, proofBytes, pub96, prog320, ctxBytes32, innerChalBytes, outputs, cfg) {
  let partsRes = null;
  const evalAirFn = (r, c, n, p320, _si, _so, ichal, alpha) => {
    partsRes = evalOuterAirPartsJS(r, c, n, p320, pub96, ctxBytes32, ichal, alpha, prog.innerCfg);
    return partsRes.airV;
  };
  const parsed = parseRecOuterProof(proofBytes, pub96, prog320, ctxBytes32, innerChalBytes, cfg, evalAirFn);
  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));

  const shared = Buffer.concat([
    parsed.rt0, parsed.rt1, parsed.rt2,
    ...parsed.zFull.map(encodeEF),
    ...parsed.rZc.map(encodeEF),
    ...parsed.rSh.map(encodeEF),
    encodeEF(parsed.alphaAir), encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol), encodeEF(parsed.eta),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0,
    Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1,
    Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u32le), pos2,
  ]);

  const finalVal = evalFinalMleJS(parsed.fpoly, parsed.alphaFin);
  const aux24W = encodeEF(efMul(finalVal, parsed.wFinalV));
  const auxOut96 = Buffer.concat([
    aux24W,
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.tVal),
    encodeEF(parsed.sigmaCol),
  ]);

  const ip = partsRes.inpub;
  const auxInpub144 = Buffer.concat([
    encodeEF(ip.airEvalPub),
    encodeEF(ip.tShiftPub),
    encodeEF(ip.sigColPub),
    encodeEF(ip.sigNextPub),
    encodeEF(ip.w0Pub),
    encodeEF(ip.clExpectedPub),
  ]);
  const auxAir6_144 = Buffer.concat([
    encodeEF(partsRes.partA0),
    encodeEF(partsRes.partA1a),
    encodeEF(partsRes.partA1b),
    encodeEF(partsRes.partB0a),
    encodeEF(partsRes.partB0b),
    encodeEF(partsRes.partB1),
  ]);

  const makeT01Shard = (treeH, leavesAll, sibAll, qUnique, gamma, zNext, mNext, lo, hi, sibTarget) => {
    const subIdx = qUnique.slice(lo, hi);
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(treeH, allPairs, sibAll, subIdx);
    const leaves = Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = lo; j < hi; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(W23, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {out48: Buffer.concat([encodeEF(sumS), encodeEF(sumW)]), leaves, len2, sibPad};
  };

  const t0_0 = makeT01Shard(TREE0_H, parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, 0, Q0_SHARDS[0], T0_SIB_PAD_TARGETS[0]);
  const t0_1 = makeT01Shard(TREE0_H, parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, Q0_SHARDS[0], parsed.q0Unique.length, T0_SIB_PAD_TARGETS[1]);
  const t1_0 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, 0, Q1_SHARDS[0], T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, Q1_SHARDS[0], parsed.q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const t2LeavesAll = Buffer.concat(parsed.t2Leaves.map((l) => l.raw));
  const t2AllPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
  const t2Dfs = shardPrunedMultiproof(TREE2_H, t2AllPairs, parsed.sib2, parsed.q2Unique);
  const t2SibsBuf = Buffer.concat(t2Dfs.subSibs);
  const [t2Len2, t2SibPad] = padSibs(t2SibsBuf, T2_SIB_PAD_TARGET);

  // Split leaf arrays across inputs at exact leaf boundaries (pad zero leaves if duplicate queries shortened unique count!)
  const padExact = (buf, len) => {
    if (buf.length === len) return buf;
    if (buf.length > len) throw new Error(`leaf chunk ${buf.length} > ${len}`);
    const out = new Uint8Array(len);
    out.set(buf, 0);
    return out;
  };
  const t0p0L = padExact(t0_0.leaves, T0P0_LA_BYTES + T0P0_LB_BYTES + T0P0_LC_BYTES);
  const t0p1L = padExact(t0_1.leaves, T0P1_LA_BYTES + T0P1_LB_BYTES);
  const t1p0L = padExact(t1_0.leaves, T1P0_LA_BYTES + T1P0_LB_BYTES);
  const t1p1L = padExact(t1_1.leaves, T1P1_ALL_BYTES);
  const t2L   = padExact(t2LeavesAll, T2_LA_BYTES + T2_LB_BYTES + T2_LC_BYTES);

  const items = [
    [pub96, prog320, parsed.proofHead, shared, t0p1L.subarray(T0P1_LA_BYTES)],                           // 0: HEAD + CHK_IC + IP_B
    [prog.codeCoreBlob, auxInpub144, auxAir6_144],                                                       // 1: CODE_CORE + AIR_IN
    [prog.blobs.a0, prog.blobs.airIn, t0p1L.subarray(0, T0P1_LA_BYTES), t1p0L.subarray(0, T1P0_LA_BYTES)], // 2: AIR_A0
    [prog.blobs.a1a, parsed.outEvals, innerChalBytes],                                                   // 3: AIR_A1a + INPUB_A
    [prog.blobs.airK, prog.blobs.a1b, t0p0L.subarray(T0P0_LA_BYTES, T0P0_LA_BYTES + T0P0_LB_BYTES)],     // 4: AIR_A1b
    [prog.blobs.b0b, auxOut96, t1p0L.subarray(T1P0_LA_BYTES)],                                           // 5: AIR_B0aB1
    [prog.blobs.b0ab1, t0p0L.subarray(T0P0_LA_BYTES + T0P0_LB_BYTES), t2L.subarray(T2_LA_BYTES + T2_LB_BYTES)], // 6: AIR_B0b
    [t0_0.out48, t0_0.len2, t0_0.sibPad, t2L.subarray(T2_LA_BYTES, T2_LA_BYTES + T2_LB_BYTES)],                  // 7: TREE-0p0 (12)
    [t0_1.out48, t0_1.len2, t0_1.sibPad, t2L.subarray(0, T2_LA_BYTES)],                                          // 8: TREE-0p1 (11)
    [t1_0.out48, t1_0.len2, t1_0.sibPad, t1p1L],                                                         // 9: TREE-1p0 (13)
    [t1_1.out48, t1_1.len2, t1_1.sibPad, t0p0L.subarray(0, T0P0_LA_BYTES)],                              // 10: TREE-1p1 (3)
    [t2Len2, t2SibPad, prog.blobs.inpubA],                                                               // 11: TREE-2 (13)
  ];

  const unl = items.map((its) => pushes(its));
  const tokOut = outputs.find((o) => o.token);
  const sourceOutputs = unl.map((_, i) => ({
    lockingBytecode: prog.locking,
    valueSatoshis: i === 0 ? 1_000_000n : 2_000n,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
  const transaction = {
    version: 2,
    locktime: 0,
    inputs: unl.map((u, i) => ({
      outpointTransactionHash: new Uint8Array(32).fill(0x70 + i),
      outpointIndex: i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs,
  };
  return {
    transaction,
    sourceOutputs,
    unl,
    txBytes: encodeTransaction(transaction).length,
    items,
    parsed,
    partsRes,
    shared,
  };
}
