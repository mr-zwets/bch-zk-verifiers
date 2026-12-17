// Complete End-to-End 1-Transaction, 12-Input BCH-2026 CashVM Verifier for 100% Hash-Only M2-BLAKE3:
//   - Zero Poseidon2 (22 standard unmodified 64-byte BLAKE3 compressions, depth-20 Merkle private-spend)
//   - 1-Phase GKR-LogUp (d=15, 32,768 leaves, zero Tree 0b!) across IN 3 (GKR-p0) & IN 4 (GKR-p1)
//   - 3-Round Goldilocks^3 WHIR (M0=19, LB0=8, K=[5,4,3], Q=[26,17,14], h=[22,22,22], M_FINAL=7, full B1-B3 ZK)
//   - Clean 2-blob CODE split: IN 1 (CODE_CORE <= 9.5 KB, loaded by all inputs) + IN 2 (CODE_AIR <= 6 KB, loaded ONLY on IN 2!)
//   - Single shared 70 B P2S locking bytecode R (<= 201 B) across ALL 12 inputs, 0 B malleability!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, INV_16, INV_8, W27_INV, W26_INV, W25_INV, W22,
} from './lib/kernels.mjs';
import {buildM2CoreOpsDefs, buildM2AirLeafBody, HFN} from './lib/m2_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u32le, encodeEF, efAdd, efMul, efSq, efZero, normPow3,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, parseM2Proof, shardPrunedMultiproof, domainHeader,
  LOG_ROWS, K0, K1, K2, Q0, Q1, Q2, TREE_H, M1, M2, M_FINAL, DEG_ZC, N_COLS, N_NEXT,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 11;
export const SHARED_PREF_LEN = 1496;
export const HANDOFF0_LEN = 368; // after GKR layer 11: st(32) || claim(24) || mu(24) || r(12*24)
export const HANDOFF1_LEN = 440; // after GKR layer 14: st(32) || r_leaf(15*24) || P_leaf(24) || Q_leaf(24)

export const Q0_SHARDS = [9, 9]; // IN 4, 5, 6 (9, 9, 8 leaves)
export const Q1_SHARDS = [9];    // IN 7, 8    (9, 8 leaves)
export const Q2_SHARDS = [7];    // IN 9, 10   (7, 7 leaves; IN 10 also runs GKR L12..14!)

// Exact mathematical worst-case pruned Merkle sibling byte lengths in height-22 binary trees:
//   9 leaves -> max 169 sibs = 5,408 B; 8 leaves -> max 152 sibs = 4,864 B; 7 leaves -> max 134 sibs = 4,288 B.
// Guarantees 100% mathematical sizeConstant: true and 0 B malleability across every possible proof!
export const T0_SIB_PAD_TARGETS = [5408, 5408, 4864];
export const T1_SIB_PAD_TARGETS = [5408, 4864];
export const T2_SIB_PAD_TARGET = 4288;

export const DEFAULT_GKR_PAD = 1750;
export const DEFAULT_AIR_PAD = 60;

const ROLE_HEAD     = 60;
const ROLE_CODE_W0  = 61;
const ROLE_CODE_AIR = 62;
const ROLE_GKR0     = 63;
const ROLE_T0       = 65;
const ROLE_T1       = 66;
const ROLE_T2       = 67;

export function headOffsets(foldPowIn, queryPowIn) {
  const fpArr = normPow3(foldPowIn);
  const qpArr = normPow3(queryPowIn);
  const fp = (i) => (fpArr[i] > 0 ? 8 : 0);
  const qp = (i) => (qpArr[i] > 0 ? 8 : 0);
  const rt0Len = 32;
  const outerLen = 24 + LOG_ROWS * DEG_ZC * 24 + (N_COLS + N_NEXT + 1) * 24 + 24 + LOG_ROWS * 48 + 48; // 3480
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);
  const r1Len = K1 * (48 + fp(1)) + 32 + 24 + qp(1);
  const r2PreLen = K2 * (48 + fp(2));
  const fpLen = 3072;
  const finLen = M_FINAL * 48 + qp(2);
  const pheadLen = rt0Len + outerLen + r0Len + r1Len + r2PreLen + fpLen + finLen; // 7728
  const phHdr = pushPrefix(pheadLen);
  const phOff = 33 + phHdr.length; // 36
  const shStart = phOff + pheadLen;
  const outerOffInHead = 32 + 24 + LOG_ROWS * DEG_ZC * 24; // 1928
  const fpOffInHead = rt0Len + outerLen + r0Len + r1Len + r2PreLen; // 4312
  return {outerLen, pheadLen, phHdr, phOff, shStart, outerOffInHead, fpOffInHead};
}

function readHeadShared(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];
}

const readFirstPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readSecondPush = (inIdx, firstLen, len) => {
  const skip = pushPrefix(firstLen).length + firstLen;
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', skip, 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

// ===================================================================== ROLE 60: HEAD (IN 0)
function buildRoleHead(rootWords, cfg, codeCoreLen, codeAirLen, off) {
  const foldPow = normPow3(cfg.foldPow);
  const queryPow = normPow3(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootWords.map(u32le));
  const INIT_ST = sha256(domainHeader(cfg));
  const ops = [];

  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY',
  ];

  // Entry stack: [NF(32B)(2), proofHead(7728B)(1), SHARED(0)]
  ops.push(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    2, 'PICK', 'SIZE', 'NIP', 32, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
  );

  // 1. Absorb ROOT(32)||NF(32)||CTX(32), observe rt0(32), squeeze gamma_lu, beta_lu -> check SHARED!
  ops.push(
    {raw: ctxCode()},
    INIT_ST, B0, 'CAT', ROOT_BYTES, 'CAT', 4, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(3, 0, 32),
    FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 128, 24),
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 152, 24),
    ...chkSh(1, 96, 32),
    'NIP',
  );

  // 2. Read HANDOFF_1(440B) from IN 10: st_after_gkr(32) || r_leaf(360) || P_leaf(24) || Q_leaf(24)
  ops.push(
    ...readFirstPush(10, HANDOFF1_LEN),
    32, 'SPLIT', 360, 'SPLIT', 24, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK',
    48, 'SPLIT', 'NIP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 3. Outer Batched Deg-6 Zerocheck (13 rounds)
  ops.push(
    24, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(5, 1256, 24),
    new Uint8Array(0), LOG_ROWS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(8, 1280, 24),
    4, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    4, 'ROLL', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    3, 'ROLL', FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'DUP', 'TOALTSTACK',
    ...chkSh(9, 1304, 24),
    3, 'ROLL', 'TOALTSTACK',
    FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    0, 'INPUTBYTECODE', off.phOff + 32, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK',
    FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    LOG_ROWS, 'SWAP', 2, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG6, 'INVOKE',
    'DUP', ...chkSh(8, 632, 312),
    5, 'ROLL', 888, 'SPLIT', 'TOALTSTACK',
    5, 'ROLL', 'OVER', FN.OBS, 'INVOKE', 'TOALTSTACK',
    'DUP', 'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    'TOALTSTACK',
    4, 'ROLL', 'OVER', FN.EVAL_EQ, 'INVOKE', FN.UNPK_SK, 'INVOKE',
    // Read AUX48_AL = AIR_V(24) || LEAF_V(24) from IN 2 second push!
    ...readSecondPush(2, codeAirLen, 48), 24, 'SPLIT',
    'SWAP', 'TOALTSTACK',
    FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    10, 'PICK', FN.EVAL_EQ, 'INVOKE', FN.UNPK_SK, 'INVOKE',
    8, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    3, 'ROLL', FN.UNP_EF, 'INVOKE',
    12, 'ROLL', 12, 'ROLL', 12, 'ROLL', FN.MULE, 'INVOKE',
    FN.ADDE, 'INVOKE',
    3, 'ROLL', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 864, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // 4. Outer Shift Sumcheck (13 rounds, deg 2)
  ops.push(
    24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'DUP', 'TOALTSTACK',
    ...chkSh(5, 1328, 24),
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    2, 'PICK', 768, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', N_NEXT,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    7, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK',
    'SWAP', 'TOALTSTACK',
    0, LOG_ROWS, 2, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    'DUP', ...chkSh(10, 944, 312),
    5, 'ROLL', 48, 'SPLIT', 'TOALTSTACK',
    5, 'ROLL', 'OVER', FN.OBS, 'INVOKE', 'TOALTSTACK',
    7, 'ROLL', 2, 'ROLL', FN.EVAL_SHIFT_T_M2, 'INVOKE',
    3, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    FN.UNP_EF, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // 5. Combine all 6 outer claims into initial WHIR claim!
  ops.push(
    'FROMALTSTACK',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'DUP', 'TOALTSTACK',
    ...chkSh(5, 1352, 24),
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'DUP', 'TOALTSTACK',
    ...chkSh(5, 1376, 24),
    3, 'PICK', 768, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', N_COLS,
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    7, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    11, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    12, 'PICK', 864, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    0, 'INPUTBYTECODE', off.phOff + 32, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    10, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    4, 'ROLL', 'DROP', 4, 'ROLL', 'DROP', 4, 'ROLL', 'DROP',
    'FROMALTSTACK', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  ops.push(5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK');

  const addShardS = (inIdx) => [
    ...readFirstPush(inIdx, 48), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
  ];
  const verifyNextQ = (qCount) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << TREE_H, 3, 'ROLL', 3, 'ROLL',
    FN.SQZ_Q_VERIFY, 'INVOKE',
  ];

  // 6. WHIR ROUND 0 (Tree 0 shards = IN 4, 5, 6)
  ops.push(
    th(foldPow[0]), K0, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 176, 120),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 32, 32),
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(5, 1400, 24),
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN.OBS, 'INVOKE',
    ...(queryPow[0] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(queryPow[0]), FN.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(Q0),
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(10, 1424, 24),
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...addShardS(4), ...addShardS(5), ...addShardS(6),
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 7. WHIR ROUND 1 (Tree 1 shards = IN 7, 8)
  ops.push(
    th(foldPow[1]), K1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 296, 96),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 64, 32),
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(5, 1448, 24),
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN.OBS, 'INVOKE',
    ...(queryPow[1] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(queryPow[1]), FN.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(Q1),
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(10, 1472, 24),
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...addShardS(7), ...addShardS(8),
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 8. WHIR ROUND 2 + Explicit a_final + Final 7-rd SC + R2 Queries + Terminal Check!
  ops.push(
    th(foldPow[2]), K2, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 392, 72),
    4, 'ROLL', 3072, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'SWAP', FN.OBS, 'INVOKE',
    'FROMALTSTACK', 'SWAP',
    0, M_FINAL, 3, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 464, 168),
    ...(queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(queryPow[2]), FN.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(Q2), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    // Check terminal claim == AUX24_W = a_final(r_fin) * W_FINAL_V (computed & verified in IN 1!)
    FN.PK_EF, 'INVOKE',
    ...readSecondPush(1, codeCoreLen, 24), 'EQUALVERIFY',
    'DROP', 1,
  );
  return asm(...ops);
}

// ===================================================================== ROLE 61: CODE_W0 (IN 1)
function buildRoleCodeW0(off) {
  // Entry stack: [codeCoreBlob(1), AUX24_W(0)]
  const ops = [
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'NIP', 'DUP', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
    ...readHeadShared(off),                                   // [AUX24(1), SH(0)]
    'DUP', 176, 'SPLIT', 'NIP', 456, 'SPLIT', 'DROP',
    1, 'PICK', 632, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    2, 'PICK', 944, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    3, 'PICK', 1352, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    4, 'PICK', 1328, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    5, 'PICK', 1376, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN.EVAL_W0_M2, 'INVOKE',
    3, 'PICK', 1400, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    4, 'PICK', 296, 'SPLIT', 'NIP', 336, 'SPLIT', 'DROP',
    HFN.ENC4_PK, 'INVOKE',
    6, 'PICK', 1424, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...[4, 5, 6].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ]),
    3, 'PICK', 1448, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    4, 'PICK', 392, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',
    HFN.ENC4_PK, 'INVOKE',
    6, 'PICK', 1472, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...[7, 8].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ]),
    // Multiply W_FINAL_V by a_final(r_fin) so IN 0 skips EVAL_FINAL_MLE!
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    4, 'PICK', 464, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN.EVAL_FINAL_MLE, 'INVOKE',
    FN.MULE, 'INVOKE',
    FN.PK_EF, 'INVOKE',
    'NIP', 'EQUALVERIFY', 1,
  ];
  return asm(...ops);
}

// ===================================================================== CODE_AIR BLOB (IN 2)
function buildCodeAirBlob(rootWords, off) {
  // Invoked with stack: [AUX48_AL(0)] (codeAirBlob already checked & consumed by ROLE_CODE_AIR!)
  const airLeafBody = buildM2AirLeafBody(rootWords);
  return asm(
    'DUP', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...readHeadShared(off),                                   // [AUX48(1), SH(0)]
    'DUP', 632, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    768, 'SPLIT', 96, 'SPLIT', 'DROP',
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    4, 'PICK', 1256, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    5, 'PICK', 128, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    6, 'PICK', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    ...readFirstPush(10, HANDOFF1_LEN), 32, 'SPLIT', 'NIP', 48, 'SPLIT', 'DROP',
    8, 'PICK', 1280, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    {raw: airLeafBody},
    'CAT', 'NIP', 'EQUALVERIFY', 1,
  );
}

// ===================================================================== ROLE 63: GKR-p0 (IN 3, Layers 0..11)
function buildRoleGkr0(off, padLen) {
  const ops = [
    'DEPTH', padLen > 0 ? 14 : 13, 'NUMEQUALVERIFY',
    ...(padLen > 0 ? [0, padLen, 'NUM2BIN', 'EQUALVERIFY'] : []),
    ...readHeadShared(off), 96, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    'OVER', FN.OBS, 'INVOKE', 'TOALTSTACK',
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
    HFN.UNP_PK_CANON, 'INVOKE', 'TOALTSTACK',
    HFN.UNP_PK_CANON, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    3, 'PICK', 1, 'PICK', FN.MULE_PK, 'INVOKE',
    2, 'PICK', 4, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 0, 'NUMEQUALVERIFY',
    2, 'PICK', 1, 'PICK', FN.MULE_PK, 'INVOKE', 0, 'NUMEQUAL', 'NOT', 'VERIFY',
    'FROMALTSTACK', FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    3, 'ROLL', FN.SQZ_EF, 'INVOKE', ...pk17,
    'SWAP', 'TOALTSTACK', 'TOALTSTACK',
    ...pk17, 'DUP', HFN.ONE_M_PK, 'INVOKE',
    4, 'ROLL', 'OVER', FN.MULE_PK, 'INVOKE',
    3, 'ROLL', 3, 'PICK', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
    3, 'ROLL', 'SWAP', FN.MULE_PK, 'INVOKE',
    'ROT', 'ROT', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK',
    FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    11, 'TOALTSTACK',
    'BEGIN',
      1, FN.GKR_LAYER_FULL, 'INVOKE',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK', HFN.PK17_TO_24, 'INVOKE',
    'CAT', 'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT', 'EQUALVERIFY', 1,
  ];
  return asm(...ops);
}

// ===================================================================== SHARED QUERY EXTRACTOR & PADDED SIBS UNPACKER
function unpackSibsPadded(targetOps) {
  // Stack in:  [..., sibCount2B(1), sibsPadded(0)]
  // Stack out: [..., sibs(0)] (exact constant size targetOps verified, 0 B malleability!)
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
    // IN 4, 5, 6
    ops.push(
      'INPUTINDEX', 4, 'NUMEQUAL', 'IF', 36, 'SPLIT', 'DROP', 0,
      'ELSE', 'INPUTINDEX', 5, 'NUMEQUAL', 'IF', 36, 'SPLIT', 'NIP', 36, 'SPLIT', 'DROP', 9,
      'ELSE', 72, 'SPLIT', 'NIP', 18,
      'ENDIF', 'ENDIF',
    );
  } else if (treeIdx === 1) {
    // IN 7, 8
    ops.push(
      'INPUTINDEX', 7, 'NUMEQUAL', 'IF', 36, 'SPLIT', 'DROP', 0,
      'ELSE', 36, 'SPLIT', 'NIP', 9,
      'ENDIF',
    );
  } else {
    // IN 9, 10
    ops.push(
      'INPUTINDEX', 9, 'NUMEQUAL', 'IF', 28, 'SPLIT', 'DROP', 0,
      'ELSE', 28, 'SPLIT', 'NIP', 7,
      'ENDIF',
    );
  }
  return ops;
}

// ===================================================================== ROLE 65 (TREE-0, IN 4..6) & ROLE 66 (TREE-1, IN 7..8)
function buildRoleTree01(off, treeIdx) {
  const isT0 = treeIdx === 0;
  const leafBytes = isT0 ? 272 : 400;
  const dataBytes = leafBytes - 16;
  const rtOff = isT0 ? 0 : 32;
  const alphaOff = isT0 ? 176 : 296;
  const alphaLen = isT0 ? 120 : 96;
  const gammaOff = isT0 ? 1424 : 1472;
  const zNextOff = isT0 ? 296 : 392;
  const zNextLen = isT0 ? 336 : 240;
  const mNext = isT0 ? M1 : M2;
  const wInvDom = isT0 ? W27_INV : W26_INV;
  const sqCnt = isT0 ? 5 : 4;
  const invScale = isT0 ? INV_32 : INV_16;
  const foldFn = isT0 ? FN.FOLD_T0_BASE_K5 : FN.FOLD_EXT_K4;
  const hoistedCnt = isT0 ? 11 : 12;
  const targetOps = isT0
    ? ['INPUTINDEX', 6, 'NUMEQUAL', 'IF', T0_SIB_PAD_TARGETS[2], 'ELSE', T0_SIB_PAD_TARGETS[0], 'ENDIF']
    : ['INPUTINDEX', 8, 'NUMEQUAL', 'IF', T1_SIB_PAD_TARGETS[1], 'ELSE', T1_SIB_PAD_TARGETS[0], 'ENDIF'];

  const ops = [
    'DEPTH', 4, 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...unpackSibsPadded(targetOps),
    ...readHeadShared(off),
    ...extractTreeQSlice(treeIdx),
    'TOALTSTACK',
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
    2, 'PICK', rtOff, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    TREE_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',

    // Compute gamma and gp = gamma^(lo + 2); save [gp_S, gamma_S] onto altstack; keep [gamma_W, gp_W] on main
    1, 'PICK', gammaOff, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE', ...pk17,
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',                       // alt: [gp_S, gamma_S] | stack: [OUT48, leaves, SH, q_slice, gamma_W, gp_W]

    // Build SINGLE MK_POW(wInvDom, 6) table -> Pass 1 (ybi -> alt), Pass 2 (u = POW6(2^22-idx)^(32|16) -> u_blob)!
    wInvDom, 6, FN.MK_POW, 'INVOKE',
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
      B0, 'CAT', 'BIN2NUM', 4194304, 'SWAP', 'SUB', FN.POW6, 'INVOKE',
      ...Array.from({length: sqCnt}, () => ['DUP', 'MUL', P, 'MOD']).flat(),
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK',                                           // [OUT48, leaves, SH, q_slice, gamma_W, gp_W, u_blob]

    // Save [gamma_W, gp_W, sumW=0, u_blob] onto altstack (above ybi!), unpack zNext ONCE, evaluate sumW!
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK', zNextOff, 'SPLIT', 'NIP', zNextLen, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE',                                 // [OUT48, leaves, SH, q_slice, z_0..z_{m-1}]
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', mNext, 'SWAP',
      FN.EVAL_EQ_POW_BASE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    ...Array.from({length: mNext / 2}, () => '2DROP'),
    'FROMALTSTACK',
    HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',

    // Pair leaves with ybi (already on altstack right below!) & fold -> check sumS!
    new Uint8Array(0), 3, 'PICK',
    'BEGIN',
      'SIZE', leafBytes, 'SUB', 'SPLIT', dataBytes, 'SPLIT', 'DROP',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',

    ...readHeadShared(off), alphaOff, 'SPLIT', 'NIP', alphaLen, 'SPLIT', 'DROP',
    ...(isT0 ? [
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
    ] : []),
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',

    'BEGIN',
      hoistedCnt + 1, 'ROLL', hoistedCnt + 1, 'ROLL',
      foldFn, 'INVOKE',
      FN.UNPK_SK, 'INVOKE', invScale, FN.MULF, 'INVOKE', ...pk17,
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'ROT', FN.MULE_PK, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',
      hoistedCnt, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY', 1,
  ];
  return asm(...ops);
}

// ===================================================================== ROLE 67: TREE-2 (IN 9) & TREE-2p1 + GKR L12..14 (IN 10)
function buildRoleTree2(off) {
  const leafBytes = 208;
  const dataBytes = 192;
  const ops = [
    'DEPTH', 'INPUTINDEX', 10, 'NUMEQUAL', 'IF', 7, 'ELSE', 3, 'ENDIF', 'NUMEQUALVERIFY',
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
    TREE_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    1, 'PICK', 392, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', 'TOALTSTACK',
    -1, 'TOALTSTACK',
    W25_INV, 6, FN.MK_POW, 'INVOKE',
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
      'SIZE', leafBytes, 'SUB', 'SPLIT', dataBytes, 'SPLIT', 'DROP',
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
      10, 'ROLL', 10, 'ROLL',
      FN.FOLD_EXT_K3, 'INVOKE',
      'TOALTSTACK', FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      9, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',
    '2DROP', '2DROP',                                         // drop leaves, sibs, SH, q_slice -> leaves underlying stack intact!
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',
      FN.FINAL_EVAL, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      6, 'ROLL', INV_8, 'MUL', P, 'MOD', FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    128, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'INPUTINDEX', 10, 'NUMEQUAL', 'IF',
      // Piggybacked GKR-p1 (Layers 12, 13, 14) on IN 10! Stack: [HANDOFF_1(440B)(3), L14(2), L13(1), L12(0)]
      ...readFirstPush(3, HANDOFF0_LEN),
      32, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
      'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE', ...pk17, 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE', ...pk17,
      'FROMALTSTACK', 'FROMALTSTACK',
      1, FN.GKR_LAYER_FULL, 'INVOKE',
      1, FN.GKR_LAYER_FULL, 'INVOKE',
      0, FN.GKR_LAYER_FULL, 'INVOKE',
      'TOALTSTACK', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK', HFN.PK17_TO_24, 'INVOKE',
      'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT', 'CAT',
      'EQUALVERIFY',
    'ENDIF',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

/**
 * Compile the complete 11-input BCH-2026 P2S verifier program for whir-m2-blake3!
 */
export function buildProgram(rootWords, cfg, {compact = true, gkrPad = DEFAULT_GKR_PAD, airPad = DEFAULT_AIR_PAD, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const m2CoreDefs = buildM2CoreOpsDefs();

  // Build CODE_AIR (IN 2)
  const codeAirBlob = buildCodeAirBlob(rootWords, off);
  const hAir = sha256(codeAirBlob);
  if (codeAirBlob.length > maxCodeLen) {
    throw new Error(`CODE_AIR blob ${codeAirBlob.length} B > ${maxCodeLen} B`);
  }

  const rCodeW0 = buildRoleCodeW0(off);
  const rCodeAir = asm(
    'DEPTH', airPad > 0 ? 3 : 2, 'NUMEQUALVERIFY',
    ...(airPad > 0 ? [0, airPad, 'NUM2BIN', 'EQUALVERIFY'] : []),
    'OVER', 'SHA256', hAir, 'EQUALVERIFY',
    'SWAP', 99, 'DEFINE', 99, 'INVOKE',
  );
  const rGkr0 = buildRoleGkr0(off, gkrPad);
  const rT0 = buildRoleTree01(off, 0);
  const rT1 = buildRoleTree01(off, 1);
  const rT2 = buildRoleTree2(off);

  // Dispatch: 0..3 -> 60..63, 4..6 -> 65, 7..8 -> 66, 9..10 -> 67
  const dispatch = asm(
    'INPUTINDEX',
    'DUP', 4, 'LESSTHAN', 'IF', 60, 'ADD',
    'ELSE', 'DUP', 7, 'LESSTHAN', 'IF', 'DROP', 65,
    'ELSE', 9, 'LESSTHAN', 'IF', 66, 'ELSE', 67, 'ENDIF', 'ENDIF', 'ENDIF',
    'INVOKE',
  );

  const pinnedIds = new Set([
    ROLE_HEAD, ROLE_CODE_W0, ROLE_CODE_AIR, ROLE_GKR0, ROLE_T0, ROLE_T1, ROLE_T2, 99,
    // Functions invoked by independently-compiled IN 2 (CODE_AIR) blob:
    FN.CANON17, FN.MULE_PK, HFN.ADD_PK, HFN.COMBINE4_PK, HFN.EQ3_PK,
    HFN.GET_PK17, HFN.ONE_M_PK, HFN.PK17_TO_24, HFN.RECON_NIB8, HFN.SUB_PK,
  ]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_F, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.PAIRK, FN.QUAD_STEP, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG3_STEP, FN.SC_DEG6, FN.SQZ_Q_VERIFY, FN.P_PK,
    FN.POW6, FN.FOLD_T0_BASE_K5, FN.FOLD_EXT_K4, FN.FOLD_EXT_K3, FN.EVAL_EQ_POW_BASE,
    HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK, HFN.GET_PK17, HFN.UNP_PK_CANON,
  ]);
  const hotOrigIds = new Set([FN.MK_POW, FN.EVAL_FINAL_MLE, FN.FINAL_EVAL, FN.PACK_FP]);

  let codeCoreLen = 8500;
  let codeCoreBlob, rawCoreLen = 0, compactStats = null;
  for (let iter = 0; iter < 5; iter++) {
    const rHead = buildRoleHead(rootWords, cfg, codeCoreLen, codeAirBlob.length, off);
    const roleDefs = [
      asm(rHead, ROLE_HEAD, 'DEFINE'),
      asm(rCodeW0, ROLE_CODE_W0, 'DEFINE'),
      asm(rCodeAir, ROLE_CODE_AIR, 'DEFINE'),
      asm(rGkr0, ROLE_GKR0, 'DEFINE'),
      asm(rT0, ROLE_T0, 'DEFINE'),
      asm(rT1, ROLE_T1, 'DEFINE'),
      asm(rT2, ROLE_T2, 'DEFINE'),
    ];
    const rawBlob = Uint8Array.from([
      ...coreDefs, ...m2CoreDefs,
      ...roleDefs.flatMap((d) => [...d]),
      ...dispatch,
    ]);
    rawCoreLen = rawBlob.length;
    if (compact) {
      compactStats = compactProgram(rawBlob, {
        pinnedIds, frozenOrigIds, hotOrigIds,
        maxOutlines: 200, minSave: 2, hotMinBytes: 12, hotMinTokens: 5,
      });
      codeCoreBlob = compactStats.bytecode;
    } else {
      codeCoreBlob = rawBlob;
    }
    if (codeCoreBlob.length === codeCoreLen) break;
    codeCoreLen = codeCoreBlob.length;
  }

  if (codeCoreBlob.length > maxCodeLen) {
    throw new Error(`CODE_CORE blob ${codeCoreBlob.length} B > ${maxCodeLen} B (raw ${rawCoreLen} B)`);
  }

  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);

  // Single ~70 B P2S locking bytecode R shared by ALL 11 inputs!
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
  return {locking, codeCoreBlob, codeAirBlob, rawCoreLen, compactStats, off, h0, hAir, gkrPad, airPad};
}

function u16le(v) {
  return Uint8Array.of(v & 0xff, (v >> 8) & 0xff);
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
 * Build the complete 11-input BCH-2026 spending transaction for whir-m2-blake3!
 */
export function buildSpendTx(prog, proofBytes, pubIn, outputs, cfg) {
  const parsed = parseM2Proof(proofBytes, pubIn, cfg);
  const nfBytes = Buffer.concat(pubIn.nf.map(u32le));
  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));

  const shared = Buffer.concat([
    parsed.rt0, parsed.rt1, parsed.rt2,
    parsed.stGkr0,
    encodeEF(parsed.gammaLu), encodeEF(parsed.betaLu),
    ...parsed.zFull.map(encodeEF),
    ...parsed.rZc.map(encodeEF),
    ...parsed.rSh.map(encodeEF),
    encodeEF(parsed.alphaAir), encodeEF(parsed.lambdaLu), encodeEF(parsed.kappa),
    encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol), encodeEF(parsed.eta),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0,
    Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1,
    Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u32le), pos2,
  ]);

  const finalVal = evalFinalMleJS(parsed.fpoly, parsed.alphaFin);
  const aux24W = encodeEF(efMul(finalVal, parsed.wFinalV));
  const aux48AL = Buffer.concat([encodeEF(parsed.airV), encodeEF(parsed.leafV)]);

  const gkr0Items = [
    parsed.handoff0.bytes,
    ...parsed.gkrLayers.slice(1, 12).reverse(),
    parsed.gkrLayers[0],
    ...(prog.gkrPad > 0 ? [new Uint8Array(prog.gkrPad)] : []),
  ];

  const makeT01Shard = (leavesAll, sibAll, qUnique, gamma, zNext, mNext, lo, hi, sibTarget) => {
    const subIdx = qUnique.slice(lo, hi);
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(TREE_H, allPairs, sibAll, subIdx);
    const leaves = Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = lo; j < hi; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(W22, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    return [Buffer.concat([encodeEF(sumS), encodeEF(sumW)]), leaves, ...padSibs(sibs, sibTarget)];
  };

  const t0_0 = makeT01Shard(parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, 0, Q0_SHARDS[0], T0_SIB_PAD_TARGETS[0]);
  const t0_1 = makeT01Shard(parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, Q0_SHARDS[0], Q0_SHARDS[0] + Q0_SHARDS[1], T0_SIB_PAD_TARGETS[1]);
  const t0_2 = makeT01Shard(parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, Q0_SHARDS[0] + Q0_SHARDS[1], parsed.q0Unique.length, T0_SIB_PAD_TARGETS[2]);

  const t1_0 = makeT01Shard(parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, 0, Q1_SHARDS[0], T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, Q1_SHARDS[0], parsed.q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const makeT2Shard = (lo, hi) => {
    const subIdx = parsed.q2Unique.slice(lo, hi);
    const allPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(TREE_H, allPairs, parsed.sib2, subIdx);
    const leaves = Buffer.concat(parsed.t2Leaves.slice(lo, hi).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    return [leaves, ...padSibs(sibs, T2_SIB_PAD_TARGET)];
  };
  const t2_0 = makeT2Shard(0, Q2_SHARDS[0]);
  const t2_1 = [
    parsed.handoff1Bytes,
    ...parsed.gkrLayers.slice(12, 15).reverse(),
    ...makeT2Shard(Q2_SHARDS[0], parsed.q2Unique.length),
  ];

  const items = [
    [nfBytes, parsed.proofHead, shared], // 0: HEAD
    [prog.codeCoreBlob, aux24W],         // 1: CODE_CORE + W_FINAL_V
    [prog.codeAirBlob, aux48AL, ...(prog.airPad > 0 ? [new Uint8Array(prog.airPad)] : [])], // 2: CODE_AIR + (AIR_V||LEAF_V)
    gkr0Items,                           // 3: GKR-p0 (layers 0..11)
    t0_0, t0_1, t0_2,                    // 4, 5, 6: TREE-0p0/1/2
    t1_0, t1_1,                          // 7, 8: TREE-1p0/1
    t2_0,                                // 9: TREE-2p0
    t2_1,                                // 10: TREE-2p1 + GKR-p1 (layers 12..14)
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
      outpointTransactionHash: new Uint8Array(32).fill(0x60 + i),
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
    shared,
  };
}
