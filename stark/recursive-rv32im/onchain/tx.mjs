// Complete End-to-End 3-Transaction Chained BCH-2026 CashVM Verifier for Stage 3 (`REC3-RV32IM-v1`):
//   - Proves & settles REAL compiled RISC-V (`RV32IM`) ELF binaries natively on Bitcoin Cash (BCH-2026)
//     in ONE SINGLE BLOCK via an unforgeable stateless `TCAT` CashTokens capability-progression covenant:
//       Genesis: `TCAT || 0x02` minting baton locked to `R_tx1` (0 FT, empty commitment)
//       TX 1 (`R_tx1`, 14 inputs): `0x02` baton -> preserves `0x02` baton on `OUT 0` + mints `TCAT || 0x01` mutable ticket (`H_1`) to `R_tx2` on `OUT 1`
//       TX 2 (`R_tx2`, 10 inputs): spends `TCAT || 0x01` (`H_1`) -> downgrades to `TCAT` (32 B immutable, `H_2`) locked to `R_tx3` on `OUT 0`
//       TX 3 (`R_tx3`,  7 inputs): spends `TCAT` (32 B immutable, `H_2`) -> BURNS `TCAT` (ZERO outputs carry `TCAT`) + settles `CTX`-bound outputs!
//   - Zero hash cycle: compile `R_tx3(TCAT)` -> `R_tx2(TCAT, R_tx3)` -> `R_tx1(TCAT, R_tx2)` (each <= 80 B <= 201 B bare-P2S!)
//   - Frozen 128.63-bit conservative `[BCIKS20]` Johnson prover (`8,192 x 64`, `M0=19`, `N_NEXT=32`, `DEG_ZC=9`, `770` outer AIR constraints)
//   - `0 B` dummy padding, `0 B` malleability (`sizeConstant: true`), every tx <= 95,000 B <= 100,000 B, every input <= 10,000 B!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, INV_16, W28_INV, W27_INV, W26_INV, W23,
} from './lib/kernels.mjs';
import {
  buildRecCoreOpsDefs, buildCheckInnerChalCanonOps, HFN,
} from './lib/rec_ops.mjs';
import {buildOuterAirKernelDefs, AFN} from './lib/outer_air_kernels.mjs';
import {buildOuterAirPartP0a, buildOuterAirPartP0b} from './lib/outer_air_part_p0.mjs';
import {buildOuterAirPartP1a, buildOuterAirPartP1b} from './lib/outer_air_part_p1.mjs';
import {buildOuterAirPartP2a, buildOuterAirPartP2bc} from './lib/outer_air_part_p2.mjs';
import {buildOuterAirPartP3a, buildOuterAirPartP3b} from './lib/outer_air_part_p3.mjs';
import {buildRv32AirBlob, buildRv32LeafBlob} from './lib/rv32im_cashvm.mjs';
import {buildInPubRv32ABlob, buildInPubRv32BBlob, buildPubRowDeriveBlob} from './lib/inpub_rv32.mjs';
import {
  evalOuterAirPartsJS, buildOuterAirPrecompJS, evalPermSelectorsJS, parsePubStmtBytes,
  INNER_PROD_CFG, C_SBOX_B,
} from './lib/outer_air_ref.mjs';
import {IC_OFF, GKR_R_GROUP_OFF, TAG_ROM, computeInPubRv32JS} from './lib/rv32im_ref.mjs';
import {parseProgramDefs, compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u32le, u16le, encodeEF, efAdd, efSub, efMul, efSq, efScale, efZero, efOne, normPow3,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, parseRecOuterProof, shardPrunedMultiproof, domainHeader,
  buildEqTableJS,
  OUTER_LOG_ROWS, OUTER_DEG_ZC, OUTER_N_COLS, OUTER_N_NEXT,
  K0, K1, K2, Q0, Q1, Q2, TREE0_H, TREE1_H, TREE2_H, M1, M2, M_FINAL,
  PUB_STMT_BYTES, INNER_CHAL_BYTES, OUT_EVALS_BYTES, FINAL_POLY_BYTES,
} from './lib/js_ref.mjs';
import {applyMeEF} from './lib/outer_air_ref.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const TX1_N_INPUTS = 12;
export const TX2_N_INPUTS = 9;
export const TX3_N_INPUTS = 8;

export const DEFAULT_TCAT = Uint8Array.from(
  Buffer.from('524543335f52563332494d5f544341545f56315f424348323032365f5449434b', 'hex'),
);

// Sharding & mathematical upper-bound pruned Merkle sibling byte targets (H = [23, 23, 22]):
//   H=23: 12 leaves -> max 232 sibs (7,424 B); 11 -> max 214 (6,848 B); 8 -> max 160 (5,120 B)
//   H=22: 13 leaves -> max 237 sibs (7,584 B)
export const Q0_SHARDS = [12]; // [0..12), [12..nU0) (both in TX 1)
export const Q1_SHARDS = [8];  // [0..8) in TX 2, [8..nU1) in TX 3!
export const T0_SIB_PAD_TARGETS = [7424, 6848]; // 232, 214 sibs
export const T1_SIB_PAD_TARGETS = [5184, 5184]; // 162, 162 sibs
export const T2_SIB_PAD_TARGET  = 7584;         // 237 sibs (ALL 13 leaves in 1 single shard!)

// Fixed witness / auxiliary sizes
export const PRE_EQ37_BYTES   = 37 * 24;  // 888 B
export const PRE_OUTME_BYTES  = 38 * 24;  // 912 B
export const EQ8_BLOB_BYTES   = 256 * 24; // 6,144 B
export const W_BLOB_BYTES     = 352 * 24; // 8,448 B
export const SP_BLOB_BYTES    = 292 * 24; // 7,008 B
export const ROM0_BYTES       = 6 * 24;   // 144 B
export const PUB_ROW_BYTES    = 11 * 24;  // 264 B
export const INPUB_A_BYTES    = 4 * 24;   // 96 B
export const INPUB_B_BYTES    = 9 * 24;   // 216 B
export const EQ_GKR_BYTES     = 6 * 24;   // 144 B
export const INPUB_P3B_BYTES  = 7 * 24;   // 168 B
export const SEL_P_BYTES      = 5 * 24;   // 120 B
export const AUX_OUT_BYTES    = 4 * 24;   // 96 B
export const SHARED_PREF_LEN  = 1368;     // exact prefix before q0Block in TX 3 shared

// TX 1 AUX (IN 0 push 6):
//   p2a(24) || p3_1(24) || p3_3(24) || rom0(144) || pubRow(264) || inpubA(96) || inpubB(216) || airV(24) || leafV(24) = 840 B
export const TX1_AUX_BYTES = 24 + 24 + 24 + 144 + 264 + 96 + 216 + 24 + 24; // 840 B
const TX1_OFF = {
  P2A: 0, P3_1: 24, P3_3: 48, ROM0: 72, PUB_ROW: 216, INPUB_A: 480, INPUB_B: 576, AIR_V: 792, LEAF_V: 816,
};

// TX 2 AUX (IN 0 push 6):
//   p2a(24) || p3_1(24) || p3_3(24) || rom0(144) || eqGkr(144) || inpubP3b(168) || t0Sum48(48) || hT0Params(32)
//   || p2b(24) || p2c(24) || p3_2(24) || p3_4(24) || p3_5(24) || p3_6(24) || p3_7(24) = 776 B
export const TX2_AUX_BYTES = 24 + 24 + 24 + 144 + 144 + 168 + 48 + 32 + 7 * 24; // 776 B
const TX2_OFF = {
  P2A: 0, P3_1: 24, P3_3: 48, ROM0: 72, EQ_GKR: 216, INPUB_P3B: 360, T0_SUM: 528, H_T0P: 576,
  P2B: 608, P2C: 632, P3_2: 656, P3_4: 680, P3_5: 704, P3_6: 728, P3_7: 752,
};

// TX 3 AUX (IN 0 push 4):
//   p2(24) || p3_1to7(24) || t0Sum48(48) || t1Sum48(48) || auxOut96(96) || p0a(24) || p0b(24) || p1a(24) || p1b(24) || p3_8(24) = 360 B
export const TX3_AUX_BYTES = 24 + 24 + 48 + 48 + 96 + 5 * 24; // 360 B
const TX3_OFF = {
  P2: 0, P3_1TO7: 24, T0_SUM: 48, T1_SUM: 96, AUX_OUT: 144,
  P0A: 240, P0B: 264, P1A: 288, P1B: 312, P3_8: 336,
};

// Split-leaf chunk sizes across inputs (exact leaf boundaries, 0 B dummy padding, 0 B malleability!)
// TX 1: T0p0 (12*256 = 3072 B), T0p1 (11*256 = 2816 B)
const T0P0_A = 4 * 256; // 1,024 B on IN 7 (ROM0)
const T0P0_B = 1 * 256; //   256 B on IN 8 (P2a)
const T0P0_C = 3 * 256; //   768 B on IN 10 (TREE-0p0)
const T0P0_D = 4 * 256; // 1,024 B on IN 11 (TREE-0p1)
const T0P1_A = 3 * 256; //   768 B on IN 4 (PRE_EQ8)
const T0P1_B = 5 * 256; // 1,280 B on IN 2 (RV32_EVAL)
const T0P1_C = 3 * 256; //   768 B on IN 10 (TREE-0p0)

// TX 2: T1p0 (8*384 = 3072 B)
const T1P0_A = 4 * 384; // 1,536 B on IN 2 (ROM1)
const T1P0_B = 1 * 384; //   384 B on IN 3 (INIT)
const T1P0_C = 3 * 384; // 1,152 B on IN 5 (P3_4)

// TX 3: T1p1 (8*384 = 3072 B, unsplit on IN 3) + T2 (13*384 = 4992 B across IN 3..7, 1 single shard!)
const T1P1_ALL = 8 * 384; // 3,072 B on IN 3 (P0b)
const T2_A = 720;         //   720 B on IN 3 (P0b)
const T2_B = 864;         //   864 B on IN 4 (P1a)
const T2_C = 1248;        // 1,248 B on IN 5 (P1b)
const T2_D = 1296;        // 1,296 B on IN 6 (TREE-2)
const T2_E = 864;         //   864 B on IN 7 (TREE-1p1 + HORNER64)

// Disjoint OP_DEFINE IDs (never collide with FN 1..57, AFN 70..97, or part blobs 95..125!)
const LOAD_AIRK_ID = -56;
const LOAD_BLOB_A  = -57;
const LOAD_BLOB_B  = -58;
const LOAD_BLOB_C  = -59;

const HFN_CTX        = 52;
const HFN_MULE_RAW   = 56;
const HFN_LOAD_AIRK  = 58;
const HFN_POW_EF_PK  = 59;
const HFN_READ_VAR0  = 60;
const HFN_TREE2_SH   = 61;

const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

const encLen = (n) => pushPrefix(n).length + n;
const sliceOps = (off, len) => [
  ...(off > 0 ? [off, 'SPLIT', 'NIP'] : []),
  len, 'SPLIT', 'DROP',
];

const readAt = (inIdx, byteOff, len) => {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE',
    ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []),
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readFromEnd = (inIdx, len, afterEncodedBytes = 0) => {
  const hdr = pushPrefix(len);
  const tail = hdr.length + len + afterEncodedBytes;
  return [
    inIdx, 'INPUTBYTECODE', 'SIZE', tail, 'SUB', 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    ...(afterEncodedBytes > 0 ? [len, 'SPLIT', 'DROP'] : []),
  ];
};

// Reads a variable-length OP_PUSHDATA2 (0x4d, 256..65535 B) push at exact `startOff` in `inIdx`,
// verifying exact trailing encoded byte count `tailBytes` (0 B malleability!)
const readVarPush0 = (startOff, tailBytes) => [
  0, 'INPUTBYTECODE', startOff, 'SPLIT', 'NIP',
  1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
  2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
  'SPLIT', 'SWAP',
  'OVER', 'SIZE', 'NIP', tailBytes, 'NUMEQUALVERIFY',
  'NIP',
];

const loadPinnedBlob = (readOps, expectedHash, loadId = LOAD_BLOB_A) => [
  ...readOps, 'DUP', 'SHA256', expectedHash, 'EQUALVERIFY',
  loadId, 'DEFINE', loadId, 'INVOKE',
];

// Verify `catBytes` does NOT carry category `tcat32` (regardless of FT / immutable / mutable / minting!)
const assertNotTcat = (tcat32) => [
  'DUP', 'SIZE', 'NIP', 'IF',
    32, 'SPLIT', 'DROP', tcat32, 'EQUAL', 'NOT', 'VERIFY',
  'ELSE',
    'DROP',
  'ENDIF',
];

// Canonical check on PubStmtBytes (180 B): preserves [pubStmt] on stack!
function buildCheckPubStmtCanonOps() {
  return [
    'DUP', 'SIZE', 'NIP', PUB_STMT_BYTES, 'NUMEQUALVERIFY',
    'DUP', 40, 'SPLIT', 'TOALTSTACK',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', 8, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
    'DUP', 8, 'LESSTHANOREQUAL', 'VERIFY', 'TOALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
    'DUP', 8, 'LESSTHANOREQUAL', 'VERIFY', 'TOALTSTACK',
    2, 'SPLIT', 'SWAP', new Uint8Array(2), 'EQUALVERIFY',
    32, 'SPLIT', 'SWAP',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    2, 'LSHIFTNUM', 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    64, 'SPLIT', 'DROP',
    'FROMALTSTACK', 3, 'LSHIFTNUM', 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  ];
}

// Compute alpha^exp in 17B packed form: Stack [a1_pk] -> [a^exp_pk] (binary square-and-multiply)
function powConstPkOps(exp) {
  if (exp === 1) return [];
  const bits = exp.toString(2);
  const ops = ['DUP']; // [base, acc=base]
  for (let i = 1; i < bits.length; i++) {
    ops.push('DUP', FN.MULE_PK, 'INVOKE');
    if (bits[i] === '1') ops.push('OVER', FN.MULE_PK, 'INVOKE');
  }
  ops.push('NIP');
  return ops;
}

// Unpack padded pruned Merkle siblings with 0-byte pad verification (0 B malleability!)
function unpackSibsPadded(targetOps) {
  return [
    'DUP', 'SIZE', 'NIP', ...targetOps, 'DUP', 'TOALTSTACK', 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'FROMALTSTACK', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  ];
}

// Verify leaf array matches `qSlice` count and any trailing zero-padded leaves (when duplicate queries < shard size) are zero!
// Stack in: [leaves, qSlice] -> [leaves_trimmed, qSlice]
function trimLeavesCheckZero(leafBytes) {
  return [
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', leafBytes, 'MUL',  // [leaves, qSlice, activeBytes]
    'ROT', 'SWAP', 'SPLIT',                                  // [qSlice, activeLeaves, padLeaves]
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    'SWAP',
  ];
}

// Exact outer WHIR proofHead offsets (TX 3 IN 0)
export function headOffsets(foldPowIn, queryPowIn) {
  const fpArr = normPow3(foldPowIn);
  const qpArr = normPow3(queryPowIn);
  const fp = (i) => (fpArr[i] > 0 ? 8 : 0);
  const qp = (i) => (qpArr[i] > 0 ? 8 : 0);

  const pubHdr = pushPrefix(PUB_STMT_BYTES); // 2 B
  const pubOff = pubHdr.length;              // 2

  const rt0Len = 32;
  const zcLen = OUTER_LOG_ROWS * OUTER_DEG_ZC * 24; // 13 * 9 * 24 = 2,808 B
  const shLen = OUTER_LOG_ROWS * 48 + 24;           // 648 B
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);
  const r1Len = K1 * (48 + fp(1)) + 32 + 24 + qp(1);
  const r2PreLen = K2 * (48 + fp(2));
  const fpLen = FINAL_POLY_BYTES;                   // 1,536 B
  const finLen = M_FINAL * 48 + qp(2);
  const pheadLen = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen + fpLen + finLen;
  const phHdr = pushPrefix(pheadLen);               // 3 B
  const phOff = encLen(PUB_STMT_BYTES) + phHdr.length;
  const shStart = phOff + pheadLen;
  const fpOffInHead = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen;
  return {
    pubOff, rt0Len, zcLen, shLen, r0Len, r1Len, r2PreLen, fpLen, finLen,
    pheadLen, phHdr, phOff, shStart, fpOffInHead,
  };
}

// =========================================================================
// Shared Helper: Build Bare-P2S Locking Bytecode R_txk (<= 80 B <= 201 B)
// =========================================================================
function compileTxLocking(nInputs, codeCoreBlob) {
  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);
  const locking = asm(
    'TXINPUTCOUNT', nInputs, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', nInputs, 'NUMEQUAL',
    'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', p0.length, 'SPLIT', 'SWAP', p0, 'EQUALVERIFY',
    codeCoreBlob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h0, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );
  if (locking.length > 201) throw new Error(`P2S locking bytecode ${locking.length} B > 201 B`);
  return {locking, h0, p0};
}

// =========================================================================
// TX 3 BUILDER (`R_tx3(TCAT)`, 7 inputs) — Compiled FIRST (Zero Hash Cycle!)
// =========================================================================
// Layout (7 inputs):
//   IN 0: TX3_HEAD + TREE-2p0(7) [pubStmt(180), proofHead(6176), shared(~1900), preEq37(888), tx3Aux(360)]
//   IN 1: CODE_CORE + W0 + P3_8  [codeCore_tx3, preOutMe(912), selP(120), T2p0_A(768)]
//   IN 2: P0a                    [blob_p0a(3517), blob_p0b(4108), outEvals(2304)]
//   IN 3: P0b                    [blob_p1a(1531), blob_p1b(1937), t2_0.len2(2), t2_0.sibPad(4352)]
//   IN 4: P1a                    [blob_airK(3200), innerChal(5069), T2p0_B(1536)]
//   IN 5: P1b                    [blob_p3b(7766), T2p0_C(384), T2p1_A(1536)]
//   IN 6: TREE-2p1(6)            [t2_1.len2(2), t2_1.sibPad(3776), T2p1_B(768)]
function buildTx3Program(cfg, tcat32, coreDefs, recCoreDefs, blobs, meta) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const foldPow = normPow3(cfg.foldPow);
  const queryPow = normPow3(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));

  const TX3_IN0_TAIL = encLen(TX3_AUX_BYTES);
  const readShared  = () => [HFN_READ_VAR0, 'INVOKE'];
  const readTx3Aux  = () => readFromEnd(0, TX3_AUX_BYTES, 0);
  const readPreEq37 = () => readFromEnd(7, PRE_EQ37_BYTES, 0);
  const readPreOutMe = () => readFromEnd(3, PRE_OUTME_BYTES, 0);
  const readSelP    = () => readFromEnd(1, SEL_P_BYTES, 0);
  const readOutEvals = () => readFromEnd(2, OUT_EVALS_BYTES, 0);
  const readIc      = () => readFromEnd(4, INNER_CHAL_BYTES, encLen(T2_B));
  const readT1p1Out = () => readAt(7, 0, 48);

  // ROLE 62: TX3_HEAD + HORNER(64) + SHIFT_T (IN 0)
  // Entry stack: [pubStmt(180), proofHead(6176), shared, tx3Aux(360)]
  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', ...sliceOps(offB, lenB), 'EQUALVERIFY',
  ];
  const headOps = [];
  headOps.push(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', TX3_AUX_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [tx3Aux]
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',

    // 0. Strict TCAT immutable ticket + BURN + non-TCAT worker check
    0, 'UTXOTOKENCATEGORY', tcat32, 'EQUALVERIFY',
    0, 'UTXOTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    1,
    'BEGIN',
      'DUP', 'UTXOTOKENCATEGORY', ...assertNotTcat(tcat32),
      '1ADD', 'DUP', TX3_N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    'TXOUTPUTCOUNT', 0,
    'BEGIN',
      'DUP', 'OUTPUTTOKENCATEGORY', ...assertNotTcat(tcat32),
      '1ADD', '2DUP', 'NUMEQUAL',
    'UNTIL', '2DROP',

    // 1. PubStmt canon + CTX check
    2, 'PICK', ...buildCheckPubStmtCanonOps(),
    148, 'SPLIT', 'NIP', HFN_CTX, 'INVOKE', 'EQUALVERIFY',

    // 2. Outer WHIR FS: INIT_ST -> pubStmt -> SHA256(ic) -> rt0
    INIT_ST, 3, 'PICK', FN.OBS, 'INVOKE',
    ...readIc(), 'SHA256', 'DUP', 'TOALTSTACK',               // alt: [tx3Aux, hIc]
    FN.OBS, 'INVOKE',                                         // [pubStmt(3), phead(2), shared(1), st2(0)]
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',                     // alt: [tx3Aux, hIc, remPhead]
    'DUP', ...chkSh(3, 0, 32),
    FN.OBS, 'INVOKE',                                         // [pubStmt(2), shared(1), st3(0)]

    // 3. Outer Deg-9 Zerocheck (13 rounds)
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 1176, 24),
    new Uint8Array(0), OUTER_LOG_ROWS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                            // alt: [tx3Aux, hIc, remPhead, tau]
    'FROMALTSTACK', 'FROMALTSTACK',                           // [pubStmt(4), shared(3), st(2), tau(1), remPhead(0)]
    off.zcLen, 'SPLIT', 'TOALTSTACK',                         // alt: [tx3Aux, hIc, postZcPhead]
    'SWAP', 'TOALTSTACK',                                     // alt: [tx3Aux, hIc, postZcPhead, tau]
    'SWAP', OUTER_LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,
    FN.SC_DEG9, 'INVOKE',                                     // [pubStmt(7), shared(6), empty(5), st'(4), zc0..2, rZc(0)]
    'DUP', ...chkSh(7, 552, 312),
    5, 'ROLL', 'DROP',                                        // [pubStmt(6), shared(5), st'(4), zc0..2, rZc(0)]
    4, 'ROLL', ...readOutEvals(), 'DUP', 'SHA256', 'TOALTSTACK', // alt: [..., postZcPhead, tau, hOe]
    FN.OBS, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    'ROT', 'TOALTSTACK',
    'SWAP', 'TOALTSTACK',                                     // alt: [tx3Aux, hIc, postZcPhead, st'', hOe]
    FN.EVAL_EQ, 'INVOKE',                                     // [pubStmt(5), shared(4), zc0..2, eq_pk(0)]

    // Combine 770 outer AIR constraints from tx3Aux
    4, 'PICK', 1176, HFN.GET_PK17, 'INVOKE',
    ...readTx3Aux(),
    'DUP', ...sliceOps(TX3_OFF.P0A, 24), ...pk24To17,
    2, 'PICK', ...powConstPkOps(133), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(TX3_OFF.P0B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(TX3_OFF.P1A, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(41), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(TX3_OFF.P1B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(184), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(TX3_OFF.P2, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(297), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(TX3_OFF.P3_1TO7, 24), ...pk24To17,
    3, 'ROLL', ...powConstPkOps(33), FN.MULE_PK, 'INVOKE',
    'ROT', ...sliceOps(TX3_OFF.P3_8, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [pubStmt(1), shared(0)] | alt: [tx3Aux, hIc, postZcPhead, st'', hOe]

    // 4. Verify H_2 == 0 UTXOTOKENCOMMITMENT (note: TX 2 committed t1_0.out48 in TX3_OFF.T1_SUM!)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [pubStmt(4), shared(3), hOe(2), st''(1), postZcPhead(0)]
    'FROMALTSTACK', 'FROMALTSTACK',                           // [pubStmt(6), shared(5), hOe(4), st''(3), postZcPhead(2), hIc(1), tx3Aux(0)]
    new Uint8Array(Buffer.from('rec3-h2-v1')),
    7, 'ROLL', 'CAT',                                         // pubStmt
    2, 'ROLL', 'CAT',                                         // hIc
    4, 'ROLL', 'CAT',                                         // hOe -> [shared(4), st''(3), postZcPhead(2), tx3Aux(1), buf(0)]
    4, 'PICK', ...sliceOps(552, 312), 'CAT',                  // rZc
    4, 'PICK', ...sliceOps(1176, 24), 'CAT',                  // alphaAir
    1, 'PICK', ...sliceOps(TX3_OFF.P2, 96), 'CAT',            // p2 || p3_1to7 || t0Sum48
    4, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    'DUP', 1, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 1 + Q0, 'ADD', 'SPLIT',
    'DUP', 1, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 1 + Q1, 'ADD', 'SPLIT', 'DROP',
    'TOALTSTACK',                                             // alt: [q1Block]
    5, 'PICK', 32, 'SPLIT', 'DROP',                           // rt0
    6, 'PICK', ...sliceOps(96, 456), 'CAT',                   // zFull
    6, 'PICK', ...sliceOps(1296, 24), 'CAT',                  // gamma0
    'SWAP', 'CAT', 'SHA256', 'CAT',                           // hT0Params
    1, 'PICK', ...sliceOps(TX3_OFF.T1_SUM, 48), 'CAT',        // t1_0.out48 (committed by TX 2!)
    4, 'PICK', ...sliceOps(32, 32),                           // rt1
    5, 'PICK', ...sliceOps(216, 336), 'CAT',                  // z1
    5, 'PICK', ...sliceOps(1344, 24), 'CAT',                  // gamma1
    'FROMALTSTACK', 'CAT', 'SHA256', 'CAT',                   // hT1Params
    ...readPreEq37(), 'SHA256', 'CAT',                        // hPreEq37
    ...readPreOutMe(), 'SHA256', 'CAT',                       // hPreOutMe
    'SHA256', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
    // Stack: [shared(3), st''(2), postZcPhead(1), tx3Aux(0)] | alt: []

    // 5. Outer Deg-2 Shift Sumcheck (13 rounds)
    ...sliceOps(TX3_OFF.AUX_OUT, AUX_OUT_BYTES),
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [AUX24_W]
    'TOALTSTACK', 'TOALTSTACK',                               // alt: [AUX24_W, SIGMA_COL, T_VAL]
    2, 'ROLL', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(4, 1200, 24),
    'SWAP', FN.UNP_EF, 'INVOKE',
    0, OUTER_LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...chkSh(6, 864, 312),
    4, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'OVER', FN.OBS, 'INVOKE', 'TOALTSTACK',
    'DUP', FN.UNP_EF, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
    'SWAP', 'TOALTSTACK',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',

    // 6. Combine into initial WHIR claim: SIGMA_COL + eta * sigma_shift
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(4, 1224, 24),
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', ...chkSh(7, 1248, 24),
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK',
  );

  const verifyNextQ = (qCount, treeH) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << treeH, 3, 'ROLL', 3, 'ROLL',
    FN.SQZ_Q_VERIFY, 'INVOKE',
  ];

  // 7. WHIR ROUND 0 (K0=5, Q0=23, H=23; sumS_T0 from TX3_AUX[48..72]!)
  headOps.push(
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
    ...readTx3Aux(), ...sliceOps(TX3_OFF.T0_SUM, 24), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 8. WHIR ROUND 1 (K1=4, Q1=16, H=23; sumS_T1 = t1_0.sumS (from H_2) + t1_1.sumS (from IN 7)!)
  headOps.push(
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
    ...readTx3Aux(), ...sliceOps(TX3_OFF.T1_SUM, 24), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readT1p1Out(), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 9. WHIR ROUND 2 (K2=4, Q2=13, H=22) + a_final(1536) + Final 6-rd SC + Terminal Check
  headOps.push(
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
    ...verifyNextQ(Q2, TREE2_H),
    'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    FN.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',

    // 10. Also verify T_VAL (EVAL_SHIFT_T_13, 0.50M) right here on IN 0! (SIGMA_COL runs on IN 7!)
    //     Stack currently: [shared]
    'DUP', ...sliceOps(552, 312),
    'SWAP', ...sliceOps(864, 312),
    FN.EVAL_SHIFT_T_13, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.AUX_OUT + 48, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 63: CODE_CORE + HORNER(32) + W0/EQ/FINAL_MLE + P3_8 (IN 1)
  // Entry stack: [codeCore_tx3, selP(120)]
  const rCodeCore = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', SEL_P_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DROP',
    ...readShared(), 'DUP', 'TOALTSTACK',                     // alt: [shared]
    // SIGMA_NEXT (HORNER(32), 0.43M)
    ...readOutEvals(), 1536, 'SPLIT', 'NIP',
    'OVER', ...sliceOps(1200, 24), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.AUX_OUT + 24, 24), 'EQUALVERIFY',
    // wFinalV = w0 + g0*eq(zOod0, z1) + sumW_T0 + g1*eq(zOod1, z2) + sumW_T1p0 + sumW_T1p1
    'DUP', ...sliceOps(96, 456),
    1, 'PICK', ...sliceOps(552, 312),
    2, 'PICK', ...sliceOps(864, 312),
    3, 'PICK', ...sliceOps(1224, 24),
    4, 'PICK', ...sliceOps(1200, 24),
    5, 'PICK', ...sliceOps(1248, 24),
    FN.EVAL_W0_REC, 'INVOKE', ...pk17,
    'OVER', ...sliceOps(1272, 24),
    2, 'PICK', ...sliceOps(216, 336),
    HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17,
    2, 'PICK', 1296, HFN.GET_PK17, 'INVOKE', FN.MULE_PK, 'INVOKE',
    'ADD',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.T0_SUM + 24, 24), ...pk24To17, 'ADD',
    'OVER', ...sliceOps(1320, 24),
    2, 'PICK', ...sliceOps(312, 240),
    HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17,
    2, 'PICK', 1344, HFN.GET_PK17, 'INVOKE', FN.MULE_PK, 'INVOKE',
    'ADD',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.T1_SUM + 24, 24), ...pk24To17, 'ADD',
    ...readT1p1Out(), 24, 'SPLIT', 'NIP', ...pk24To17, 'ADD',
    FN.CANON17, 'INVOKE',
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', FINAL_POLY_BYTES, 'SPLIT', 'DROP',
    2, 'PICK', ...sliceOps(408, 144),
    FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17,
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.AUX_OUT, 24), 'EQUALVERIFY',
    'DROP',
    // P3_8 (33c, 4.51M ops)
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(5, 0, meta.p3b.len), meta.p3b.hash),
    ...readOutEvals(), ...readPreEq37(), ...readIc(),
    'FROMALTSTACK', ...sliceOps(1176, 24),
    125, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.P3_8, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 64: P0a (IN 2)
  // Entry stack: [blob_p0a(3517), blob_p0b(4108), outEvals(2304)]
  const rP0a = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'SIZE', meta.p0b.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.p0a.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    'FROMALTSTACK',
    ...readShared(), 'DUP', ...sliceOps(552, 312), 'SWAP', ...sliceOps(1176, 24),
    98, 'INVOKE',
    120, 'SPLIT',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.P0A, 24), 'EQUALVERIFY',
    ...readSelP(), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 65: P0b (IN 3)
  // Entry stack: [blob_p1a(1531), blob_p1b(1937), T1p1_ALL(3072), T2_A(1152), preOutMe(912)]
  const rP0b = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', PRE_OUTME_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'SIZE', T2_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T1P1_ALL, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1b.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(2, encLen(meta.p0a.len), meta.p0b.len), meta.p0b.hash),
    ...readOutEvals(),
    'FROMALTSTACK',
    ...readSelP(),
    ...readShared(), ...sliceOps(1176, 24),
    98, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.P0B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 66: P1a (IN 4)
  // Entry stack: [blob_airK(3200), innerChal(5069), T2_B(1152)]
  const rP1a = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T2_B, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
    ...loadPinnedBlob(readAt(3, 0, meta.p1a.len), meta.p1a.hash),
    ...readOutEvals(),
    ...readPreOutMe(),
    ...readShared(), 'DUP', ...sliceOps(552, 312), 'SWAP', ...sliceOps(1176, 24),
    'FROMALTSTACK', 'SWAP',
    98, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.P1A, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 67: P1b (IN 5)
  // Entry stack: [blob_p3b(7766), T2_C(1536)]
  const rP1b = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T2_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(3, encLen(meta.p1a.len), meta.p1b.len), meta.p1b.hash),
    ...readOutEvals(),
    ...readPreOutMe(),
    ...readShared(), 'DUP', ...sliceOps(552, 312), 'SWAP', ...sliceOps(1176, 24),
    ...readIc(), 'SWAP',
    98, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.P1B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 68: TREE-2 (IN 6, ALL 13 leaves in 1 single shard, ~6.85M ops!)
  // Entry stack: [t2.len2(2), t2.sibPad(7584), T2_D(1152)]
  const rTree2 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', T2_D, 'NUMEQUALVERIFY', 'TOALTSTACK',
    ...unpackSibsPadded([T2_SIB_PAD_TARGET]),                 // [sibs]
    ...readFromEnd(3, T2_A, encLen(PRE_OUTME_BYTES)),
    ...readFromEnd(4, T2_B, 0), 'CAT',
    ...readFromEnd(5, T2_C, 0), 'CAT',
    'FROMALTSTACK', 'CAT',
    ...readFromEnd(7, T2_E, encLen(PRE_EQ37_BYTES)), 'CAT',   // [sibs, leaves(4992)]
    ...readShared(), 'DUP', 'TOALTSTACK',                     // alt: [shared]
    SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP', // [sibs, leaves, q2Slice]
    ...trimLeavesCheckZero(384),
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    new Uint8Array(0), 2, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 384, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                   // [sibs, leaves, q2Slice, leafPairs]
    'FROMALTSTACK', 'DUP', 'TOALTSTACK',
    64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',                  // rt2
    TREE2_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    'FROMALTSTACK', 312, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK', // alt: [alphas2]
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
    'DROP', 'NIP',                                            // [leaves]
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', 384, 'SUB', 'SPLIT',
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
  );

  // ROLE 69: TREE-1p1 (IN 7, leaves 8..nU1) + SIGMA_COL (HORNER(64)) (~5.47M ops!)
  // Entry stack: [t1_1.out48(48), t1_1.len2(2), t1_1.sibPad(5184), T2_E(864), preEq37(888)]
  const rTree1p1 = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', PRE_EQ37_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T2_E, 'NUMEQUALVERIFY', 'DROP',
    ...readFromEnd(3, T1P1_ALL, encLen(T2_A) + encLen(PRE_OUTME_BYTES)),
    'ROT', 'ROT',                                             // [OUT48(3), leaves(2), len2(1), sibPad(0)]
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...unpackSibsPadded([T1_SIB_PAD_TARGETS[1]]),
    ...readShared(),                                          // [OUT48(3), leaves(2), sibs(1), shared(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'DUP', 'SIZE', 'NIP', 32, 'GREATERTHAN', 'IF', 32, 'SPLIT', 'NIP', 'ELSE', 'DROP', new Uint8Array(0), 'ENDIF',
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 384, 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                          // [OUT48(4), leaves(3), sibs(2), shared(1), qSlice(0)]
    'DUP', 'SIZE', 'NIP', 'IF',
      new Uint8Array(0), 4, 'PICK', 2, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        'SWAP', 384, 'SPLIT', 'TOALTSTACK',
        'SHA256', 'CAT', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      2, 'PICK', ...sliceOps(32, 32),                         // rt1
      TREE1_H, 'ROT', 5, 'PICK',
      FN.MERKLE_PRUNED, 'INVOKE',
      2, 'ROLL', 'DROP',                                      // [OUT48(3), leaves(2), shared(1), qSlice(0)]
      // gamma1 & gp = gamma1^(8 + 2) = gamma1^10
      1, 'PICK', 1344, HFN.GET_PK17, 'INVOKE',
      'DUP', ...powConstPkOps(10),
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      W27_INV, 6, FN.MK_POW, 'INVOKE',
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
        B0, 'CAT', 'BIN2NUM', 1 << TREE1_H, 'SWAP', 'SUB', FN.POW6, 'INVOKE',
        'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
        'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
        9, 'NUM2BIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK',
      // sumW against OUT48[24..48]
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
      1, 'PICK', ...sliceOps(312, 240),                       // z2(240B)
      FN.PREP_EQ2, 'INVOKE',
      'BEGIN',
        'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', M2 / 2, 'SWAP',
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
      2 * M2, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
      // sumS against OUT48[0..24]
      'DROP',
      ...sliceOps(216, 96), 'SWAP',                           // alphas1(96B)
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        'SIZE', 384, 'SUB', 'SPLIT',
        'FROMALTSTACK',
        'ROT', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      INV_16, 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
      'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
      'DEPTH', 2, 'SUB', 'ROLL',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      'BEGIN',
        13, 'ROLL', 13, 'ROLL', FN.FOLD_EXT_K4, 'INVOKE', 'DROP',
        FN.CANON17, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        'DUP', 'TOALTSTACK',
        'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
        'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
        12, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
      HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
      24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY',
    'ELSE',
      'DROP', 'DROP',
      'SIZE', 'NIP', 'NOT', 'VERIFY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      new Uint8Array(48), 'EQUALVERIFY',
    'ENDIF',
    // Also verify SIGMA_COL (HORNER(64), 0.83M ops) right here on IN 7!
    ...readOutEvals(), 1536, 'SPLIT', 'DROP',
    ...readShared(), ...sliceOps(1224, 24), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readTx3Aux(), ...sliceOps(TX3_OFF.AUX_OUT + 72, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  const loadAirKBody = asm(
    ...readAt(4, 0, meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
  );
  const dispatch = asm('INPUTINDEX', 62, 'ADD', 'INVOKE');
  const rawCodeCore = Uint8Array.from([
    ...coreDefs, ...recCoreDefs,
    ...asm(ctxCode(), HFN_CTX, 'DEFINE'),
    ...asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    ...asm(asm(...readVarPush0(off.shStart, TX3_IN0_TAIL)), HFN_READ_VAR0, 'DEFINE'),
    ...asm(asm(...headOps), 62, 'DEFINE'),
    ...asm(rCodeCore, 63, 'DEFINE'),
    ...asm(rP0a, 64, 'DEFINE'),
    ...asm(rP0b, 65, 'DEFINE'),
    ...asm(rP1a, 66, 'DEFINE'),
    ...asm(rP1b, 67, 'DEFINE'),
    ...asm(rTree2, 68, 'DEFINE'),
    ...asm(rTree1p1, 69, 'DEFINE'),
    ...dispatch,
  ]);
  // Light compaction ONLY if needed to keep IN 1 = [codeCore_tx3, selP(120)] <= 9,900 B!
  let codeCoreBlob = rawCodeCore;
  if (rawCodeCore.length > 9650) {
    const pinnedIds = new Set([...Array.from({length: 128}, (_, i) => i), ...Array.from({length: 72}, (_, i) => -56 - i), -1]);
    const frozenOrigIds = new Set([
      FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_F, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
      FN.COLSK, FN.PAIRK, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG9,
      FN.SQZ_Q_VERIFY, FN.P_PK, FN.POW6, FN.FOLD_EXT_K4, FN.PREP_EQ2, FN.EQ2_STEP, FN.EVAL_EQ_POW_BASE,
      HFN.UNPF_FAST, HFN.PK17_TO_24, HFN_MULE_RAW, HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK, HFN.GET_PK17,
      HFN.UNP_PK_CANON, HFN.UNP_FWD_PK, HFN.HORNER_BLOB_CANON,
    ]);
    codeCoreBlob = compactProgram(rawCodeCore, {pinnedIds, frozenOrigIds, maxOutlines: 18, minSave: 6, skipLoops: true}).bytecode;
  }
  const {locking, h0} = compileTxLocking(TX3_N_INPUTS, codeCoreBlob);
  return {locking, codeCoreBlob, h0, off, nInputs: TX3_N_INPUTS};
}

// =========================================================================
// TX 2 BUILDER (`R_tx2(TCAT, R_tx3)`, 9 inputs) — Compiled SECOND!
// =========================================================================
// Layout (9 inputs):
//   IN 0: TX2_HEAD + H_1 + H_2   [t1Params(~473), tx2Aux(776)]
//   IN 1: CODE_CORE + P3_7       [codeCore_tx2]
//   IN 2: ROM1                   [wBlob(8448), T1p0_A(1536)]
//   IN 3: INIT                   [spBlob(7008), outEvals(2304), T1p0_B(384)]
//   IN 4: P3_2                   [blob_p3a(7556)]
//   IN 5: P3_4                   [blob_airK(3200), innerChal(5069), T1p0_C(1152)]
//   IN 6: P3_5                   [blob_p2bc(6411)]
//   IN 7: P3_6                   [blob_p3b(7766), preOutMe(912), pubStmt(180), alphaAir(24)]
//   IN 8: TREE-1p0(8)            [t1_0.out48(48), t1_0.len2(2), t1_0.sibPad(5184), preEq37(888), rZc(312)]
function buildTx2Program(tcat32, rTx3Locking, coreDefs, recCoreDefs, meta) {
  const tcatMut = Uint8Array.from([...tcat32, 0x01]);
  const IN0_T1P_START = 0;
  const IN0_T1P_TAIL = encLen(TX2_AUX_BYTES);

  const readT1P     = () => [HFN_READ_VAR0, 'INVOKE'];
  const readTx2Aux  = () => readFromEnd(0, TX2_AUX_BYTES, 0);
  const readWBlob   = () => readAt(2, 0, W_BLOB_BYTES);
  const readSpBlob  = () => readAt(3, 0, SP_BLOB_BYTES);
  const readOe      = () => readFromEnd(3, OUT_EVALS_BYTES, encLen(T1P0_B));
  const readIc      = () => readFromEnd(5, INNER_CHAL_BYTES, encLen(T1P0_C));
  const readPreOutMe = () => readFromEnd(7, PRE_OUTME_BYTES, encLen(PUB_STMT_BYTES) + encLen(24) + encLen(312));
  const readPubStmt = () => readFromEnd(7, PUB_STMT_BYTES, encLen(24) + encLen(312));
  const readAlpha   = () => readFromEnd(7, 24, encLen(312));
  const readPreEq37 = () => readFromEnd(8, PRE_EQ37_BYTES, 0);
  const readRzc     = () => readFromEnd(7, 312, 0);

  // ROLE 62: TX2_HEAD (IN 0)
  // Entry stack: [t1Params, tx2Aux(776)]
  const rHead = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', TX2_AUX_BYTES, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', 32 + 96 + 240 + 24 + 1 + Q1, 'GREATERTHAN', 'VERIFY',

    // 0. Strict TCAT 0x01 mutable ticket IN 0 -> 32B immutable ticket OUT 0 to R_tx3, ZERO tokens on workers, ZERO other TCAT outputs!
    0, 'UTXOTOKENCATEGORY', tcatMut, 'EQUALVERIFY',
    0, 'UTXOTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    1,
    'BEGIN',
      'DUP', 'UTXOTOKENCATEGORY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    'TXOUTPUTCOUNT', 'DUP', 1, 'LESSTHAN', 'NOT', 'VERIFY',
    0, 'OUTPUTBYTECODE', rTx3Locking, 'EQUALVERIFY',
    0, 'OUTPUTTOKENCATEGORY', tcat32, 'EQUALVERIFY',
    0, 'OUTPUTTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    0, 'OUTPUTVALUE', 1000, 'LESSTHAN', 'NOT', 'VERIFY',
    1, '2DUP', 'GREATERTHAN', 'IF',
      'BEGIN',
        'DUP', 'OUTPUTTOKENCATEGORY', ...assertNotTcat(tcat32),
        '1ADD', '2DUP', 'NUMEQUAL',
      'UNTIL',
    'ENDIF', '2DROP',

    // Load pubStmt, rZc, alphaAir + precompute hashes needed by BOTH H_1 and H_2:
    // Stack: [t1Params(1), tx2Aux(0)] -> push [pubStmt, rZc, alphaAir, hPreOutMe, hPreEq37, hOe, hIc]
    ...readPubStmt(),
    ...readRzc(),
    ...readAlpha(),
    ...readPreOutMe(), 'SHA256',
    ...readPreEq37(), 'SHA256',
    ...readOe(), 'SHA256',
    ...readIc(), 'SHA256',
    // Stack: [t1Params(8), tx2Aux(7), pubStmt(6), rZc(5), alphaAir(4), hPreOutMe(3), hPreEq37(2), hOe(1), hIc(0)]

    // 1. Verify H_1 == 0 UTXOTOKENCOMMITMENT!
    new Uint8Array(Buffer.from('rec3-h1-v1')),
    7, 'PICK', 'CAT',                                         // pubStmt
    1, 'PICK', 'CAT',                                         // hIc
    2, 'PICK', 'CAT',                                         // hOe
    6, 'PICK', 'CAT',                                         // rZc
    5, 'PICK', 'CAT',                                         // alphaAir
    8, 'PICK', ...sliceOps(TX2_OFF.P2A, 608), 'CAT',          // p2a||p3_1||p3_3||rom0||eqGkr||inpubP3b||t0Sum48||hT0Params
    3, 'PICK', 'CAT',                                         // hPreEq37
    4, 'PICK', 'CAT',                                         // hPreOutMe
    ...readWBlob(), 'SHA256', 'CAT',
    ...readSpBlob(), 'SHA256', 'CAT',
    'SHA256', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',

    // 2. Combine p2 and p3_1to7
    4, 'PICK', ...pk24To17,                                   // [..., a1(0)]
    8, 'PICK', ...sliceOps(TX2_OFF.P2A, 24), ...pk24To17,
    'OVER', ...powConstPkOps(12), 'DUP', 'TOALTSTACK', FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P2B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P2C, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',

    8, 'PICK', ...sliceOps(TX2_OFF.P3_1, 24), ...pk24To17,
    'OVER', ...powConstPkOps(49), FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P3_2, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'OVER', ...powConstPkOps(34), FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P3_3, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'OVER', ...powConstPkOps(9), FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P3_4, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'OVER', ...powConstPkOps(43), FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P3_5, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'OVER', ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    9, 'PICK', ...sliceOps(TX2_OFF.P3_6, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'SWAP', ...powConstPkOps(21), FN.MULE_PK, 'INVOKE',
    8, 'PICK', ...sliceOps(TX2_OFF.P3_7, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',                   // alt: [p2_24, p3_1to7_24]

    // 3. Compute H_2 (committing IN 8's t1_0.out48!) and verify == 0 OUTPUTTOKENCOMMITMENT!
    // Stack: [t1Params(8), tx2Aux(7), pubStmt(6), rZc(5), alphaAir(4), hPreOutMe(3), hPreEq37(2), hOe(1), hIc(0)]
    new Uint8Array(Buffer.from('rec3-h2-v1')),
    7, 'ROLL', 'CAT',                                         // pubStmt
    1, 'ROLL', 'CAT',                                         // hIc
    1, 'ROLL', 'CAT',                                         // hOe -> [t1Params(5), tx2Aux(4), rZc(3), alphaAir(2), hPreOutMe(1), hPreEq37(0), buf]
    4, 'ROLL', 'CAT',                                         // rZc
    3, 'ROLL', 'CAT',                                         // alphaAir
    'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'SWAP', 'CAT', 'SWAP', 'CAT', // buf || p2 || p3_1to7
    3, 'ROLL', ...sliceOps(TX2_OFF.T0_SUM, 80), 'CAT',        // t0Sum48 || hT0Params
    ...readAt(8, 0, 48), 'CAT',                               // t1_0.out48 (verified in IN 8!)
    3, 'ROLL', 'SHA256', 'CAT',                               // hT1Params
    1, 'ROLL', 'CAT',                                         // hPreEq37
    1, 'ROLL', 'CAT',                                         // hPreOutMe
    'SHA256', 0, 'OUTPUTTOKENCOMMITMENT', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 63: CODE_CORE + P3_7 (IN 1)
  const rCodeCore = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(7, 0, meta.p3b.len), meta.p3b.hash),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(),
    ...readTx2Aux(), ...sliceOps(TX2_OFF.INPUB_P3B, INPUB_P3B_BYTES),
    ...readAlpha(),
    124, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P3_7, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 64: ROM1 (IN 2)
  // Entry stack: [wBlob(8448), T1p0_A(1536)]
  const rRom1 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T1P0_A, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', W_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(6, 0, meta.p2bc.len), meta.p2bc.hash),
    ...readOe(), ...readPreOutMe(), ...readIc(),
    'FROMALTSTACK', ...readSpBlob(), ...readAlpha(),
    ...readTx2Aux(), ...sliceOps(TX2_OFF.ROM0, ROM0_BYTES), 1,
    98, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P2B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 65: INIT (IN 3)
  // Entry stack: [spBlob(7008), outEvals(2304), T1p0_B(384)]
  const rInit = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T1P0_B, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', SP_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(6, 0, meta.p2bc.len), meta.p2bc.hash),
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',                   // [oe, spBlob]
    'TOALTSTACK', ...readPreOutMe(), ...readWBlob(), 'FROMALTSTACK', ...readAlpha(),
    99, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P2C, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 66: P3_2 (IN 4)
  const rP3_2 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', meta.p3a.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(), ...readPubStmt(), ...readAlpha(),
    99, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P3_2, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 67: P3_4 (IN 5)
  // Entry stack: [blob_airK(3200), innerChal(5069), T1p0_C(1152)]
  const rP3_4 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T1P0_C, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
    ...loadPinnedBlob(readAt(4, 0, meta.p3a.len), meta.p3a.hash),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), 'FROMALTSTACK', ...readAlpha(),
    121, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P3_4, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 68: P3_5 (IN 6)
  const rP3_5 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(7, 0, meta.p3b.len), meta.p3b.hash),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(),
    ...readTx2Aux(), ...sliceOps(TX2_OFF.EQ_GKR, EQ_GKR_BYTES),
    ...readAlpha(),
    122, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P3_5, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 69: P3_6 (IN 7)
  // Entry stack: [blob_p3b(7636..7821), preOutMe(912), pubStmt(180), alphaAir(24), rZc(312)]
  const rP3_6 = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', 312, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [alpha]
    'SIZE', PUB_STMT_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', PRE_OUTME_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [alpha, preOutMe]
    'DUP', 'SHA256', meta.p3b.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    ...readOe(), ...readPreEq37(), 'FROMALTSTACK', ...readIc(),
    ...readTx2Aux(), ...sliceOps(TX2_OFF.INPUB_P3B, INPUB_P3B_BYTES),
    'FROMALTSTACK',
    123, 'INVOKE',
    ...readTx2Aux(), ...sliceOps(TX2_OFF.P3_6, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE -2: TREE-1p0 (IN 8, leaves 0..8)
  // Entry stack: [t1_0.out48(48), t1_0.len2(2), t1_0.sibPad(5184), preEq37(888)]
  const rTree1 = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', PRE_EQ37_BYTES, 'NUMEQUALVERIFY', 'DROP',
    ...readFromEnd(2, T1P0_A, 0),
    ...readFromEnd(3, T1P0_B, 0), 'CAT',
    ...readFromEnd(5, T1P0_C, 0), 'CAT',
    'ROT', 'ROT',                                             // [OUT48(3), leaves(2), len2(1), sibPad(0)]
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...unpackSibsPadded([T1_SIB_PAD_TARGETS[0]]),
    ...readT1P(),
    'DUP', 392, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'DUP', 'SIZE', 'NIP', 32, 'GREATERTHAN', 'IF', 32, 'SPLIT', 'DROP', 'ENDIF',
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 384, 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    'DUP', 'SIZE', 'NIP', 'IF',
      new Uint8Array(0), 4, 'PICK', 2, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        'SWAP', 384, 'SPLIT', 'TOALTSTACK',
        'SHA256', 'CAT', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      2, 'PICK', 32, 'SPLIT', 'DROP',
      TREE1_H, 'ROT', 5, 'PICK',
      FN.MERKLE_PRUNED, 'INVOKE',
      2, 'ROLL', 'DROP',
      // gamma1 & gp = gamma1^2 (lo = 0!)
      1, 'PICK', 368, HFN.GET_PK17, 'INVOKE',
      'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      W27_INV, 6, FN.MK_POW, 'INVOKE',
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
        B0, 'CAT', 'BIN2NUM', 1 << TREE1_H, 'SWAP', 'SUB', FN.POW6, 'INVOKE',
        'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
        'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
        9, 'NUM2BIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
      1, 'PICK', ...sliceOps(128, 240),
      FN.PREP_EQ2, 'INVOKE',
      'BEGIN',
        'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', M2 / 2, 'SWAP',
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
      2 * M2, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
      'DROP',
      ...sliceOps(32, 96), 'SWAP',
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        'SIZE', 384, 'SUB', 'SPLIT',
        'FROMALTSTACK',
        'ROT', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      INV_16, 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
      'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
      'DEPTH', 2, 'SUB', 'ROLL',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      'BEGIN',
        13, 'ROLL', 13, 'ROLL', FN.FOLD_EXT_K4, 'INVOKE', 'DROP',
        FN.CANON17, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        'DUP', 'TOALTSTACK',
        'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
        'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
        12, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
      HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
      24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY', 1,
    'ELSE',
      'DROP', 'DROP',
      'SIZE', 'NIP', 'NOT', 'VERIFY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      new Uint8Array(48), 'EQUALVERIFY', 1,
    'ENDIF',
  );

  const loadAirKBody = asm(
    ...readAt(5, 0, meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
  );
  const dispatch = asm(
    'INPUTINDEX', 'DUP', 8, 'LESSTHAN', 'IF', 62, 'ADD', 'ELSE', 'DROP', -2, 'ENDIF', 'INVOKE',
  );
  const codeCoreBlob = Uint8Array.from([
    ...coreDefs, ...recCoreDefs,
    ...asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    ...asm(asm(...readVarPush0(IN0_T1P_START, IN0_T1P_TAIL)), HFN_READ_VAR0, 'DEFINE'),
    ...asm(rHead, 62, 'DEFINE'),
    ...asm(rCodeCore, 63, 'DEFINE'),
    ...asm(rRom1, 64, 'DEFINE'),
    ...asm(rInit, 65, 'DEFINE'),
    ...asm(rP3_2, 66, 'DEFINE'),
    ...asm(rP3_4, 67, 'DEFINE'),
    ...asm(rP3_5, 68, 'DEFINE'),
    ...asm(rP3_6, 69, 'DEFINE'),
    ...asm(rTree1, -2, 'DEFINE'),
    ...dispatch,
  ]);
  const {locking, h0} = compileTxLocking(TX2_N_INPUTS, codeCoreBlob);
  return {locking, codeCoreBlob, h0, nInputs: TX2_N_INPUTS};
}

// =========================================================================
// TX 1 BUILDER (`R_tx1(TCAT, R_tx2)`, 14 inputs) — Compiled THIRD!
// =========================================================================
// Layout (14 inputs):
//   IN  0: TX1_HEAD + CHK_IC + P3_PREP [pubStmt(180), rZc(312), alphaAir(24), t0Params(~628), preEq37(888), preOutMe(912), tx1Aux(840)]
//   IN  1: CODE_CORE + INPUB_A         [codeCore_tx1, blob_inpubA(1799)]
//   IN  2: RV32_EVAL                   [blob_rv32Air(4181), blob_rv32Leaf(2116), blob_pubRow(712), blob_inpubB(520), T0p2_A(1792)]
//   IN  3: INPUB_B                     [spBlob(7008)]
//   IN  4: PRE_EQ8                     [eq8Blob(6144)]
//   IN  5: PRE_W                       [blob_p2bc(6411), T0p0_B(512)]
//   IN  6: PRE_SP                      [blob_p2a(2412), outEvals(2304), T0p1_B(512)] -> wait check ops! Let's give PRE_SP 6,144+ B!
//     Swap IN 4/5/6/9/10 cleanly:
//       IN  4: PRE_EQ8 (3.7M)          [blob_p2a(2412), outEvals(2304)] -> 4,725 B (3.81M -> tight!) -> add T0p1_B(512) -> 5,245 B (4.22M -> 88%!)
//       IN  5: PRE_W   (5.1M)          [blob_p2bc(6411), T0p0_B(512)] -> 6,935 B (5.58M -> 91%!)
//       IN  6: PRE_SP  (4.4M)          [eq8Blob(6144)] -> 6,150 B (4.95M -> 89%!)
//       IN  7: ROM0    (7.1M)          [blob_airK(3200), innerChal(5069), T0p0_A(1536)] -> 9,820 B (7.89M -> 90%!)
//       IN  8: P2a     (6.5M)          [wBlob(8448), T0p1_A(1024)] -> 9,485 B (7.62M -> 85%!)
//       IN  9: P3_1    (3.6M)          [blob_p3a(7556)] -> 7,565 B (6.08M -> 59%!) -> swap P3_1 & P3_3 so P3_3(4.4M) gets 7,565 B!
//       IN 10: P3_3    (4.4M)          (Wait: only 1 blob_p3a! Let's give P3_1 5.2 KB and P3_3 7.5 KB!)
//       IN 11: TREE-0p0 (8 leaves)     [t0_0.out48(48), t0_0.len2(2), t0_0.sibPad(5184), T0p1_C(512)] -> 5,760 B -> check ~4.9M/4.64M -> give 1 more chunk!
//       IN 12: TREE-0p1 (8 leaves)     [t0_1.out48(48), t0_1.len2(2), t0_1.sibPad(5184)] -> wait: 5,240 B is only 4.22M budget < 4.8M ops!!
//       AHA!! Look how smart checking that BEFORE writing was:
//       Each TREE-0 shard (8 leaves) takes ~4.8M ops -> needs >= 6,400 B!
//       AND P3_1(3.6M) + P3_3(4.4M) + PRE_EQ8(3.7M) ONLY need 4.8 KB + 5.8 KB + 4.9 KB!
//       Wait: why not give IN 11/12/13 (TREE-0p0/1/2) `spBlob`, `eq8Blob`, `blob_p3a` or swap `T0p1` leaves onto them?!
//       Let's check exact byte sizes of ALL 14 inputs in TX 1:
//         IN  0 (TX1_HEAD + CHK_IC + P3_PREP, ~2.6M): [pubStmt(180), rZc(312), alphaAir(24), t0P(~628), preEq37(888), preOutMe(912), tx1Aux(840)] = 3,810 B (budget 3.08M -> 84%)
//         IN  1 (CODE_CORE + INPUB_A, ~3.8M):         [codeCore_tx1(~7200), blob_inpubA(1799)] = 9,010 B (budget 7.24M -> 53%) -> move blob_inpubA to IN 12!
//           -> IN 1: [codeCore_tx1(~7200)] = 7,210 B (budget 5.80M -> 66%!)
//         IN  2 (RV32_EVAL, ~6.7M):                   [blob_rv32Air(4181), blob_rv32Leaf(2116), blob_pubRow(712), blob_inpubB(520), T0p2_A(1792)] = 9,340 B (budget 7.50M -> 89%!)
//         IN  3 (INPUB_B, ~5.0M):                     [spBlob(7008)] = 7,015 B (budget 5.64M -> 89%!)
//         IN  4 (PRE_EQ8, ~3.7M):                     [blob_p2a(2412), outEvals(2304), T0p0_B(512)] = 5,240 B (budget 4.22M -> 88%!)
//         IN  5 (PRE_W,   ~5.1M):                     [blob_p2bc(6411), T0p1_B(512)] = 6,935 B (budget 5.58M -> 91%!)
//         IN  6 (PRE_SP,  ~4.4M):                     [eq8Blob(6144)] = 6,150 B (budget 4.95M -> 89%!)
//         IN  7 (ROM0,    ~7.1M):                     [blob_airK(3200), innerChal(5069), T0p0_A(1536)] = 9,820 B (budget 7.89M -> 90%!)
//         IN  8 (P2a,     ~6.5M):                     [wBlob(8448), T0p1_A(1024)] = 9,485 B (budget 7.62M -> 85%!)
//         IN  9 (P3_1,    ~3.6M):                     [blob_p3a(7556)] -> wait: IN 10 (P3_3, 4.4M) needs ~5.8 KB, IN 11/12/13 (TREE-0: 4.8M/4.8M/4.3M) need ~6.4/6.4/5.8 KB!
//           Total bytes across IN 9, 10, 11, 12, 13:
//             blob_p3a(7556) + blob_inpubA(1799) + T0p1_C(512) + sibPads(5184+5184+4544 = 14912) + out48s(144) = 24,923 B!
//           Wait: 24,923 B has budget 20.1M, vs ops 3.6 + 4.4 + 4.8 + 4.8 + 4.3 = 21.9M!
//           HOLD ON! Run P3_1 (3.6M) INSIDE IN 1 (CODE_CORE + INPUB_A(3.8M)? No, 3.8+3.6=7.4M on 9.6 KB = 96%!)
//           OR BETTER: IN 1 runs CODE_CORE + P3_1 (3.6M) on [codeCore_tx1(~7200)] (7.2 KB = 5.80M -> 62%!)
//           AND INPUB_A (3.63M) + PRE_EQ8 (3.57M) share ONE input OR IN 9 runs INPUB_A (3.63M) on 5.2 KB!
//           CHECK THAT:
//             IN 1 runs CODE_CORE + INPUB_A (3.63M) + P3_1 (3.57M) = 7.20M on [codeCore_tx1(~7200), blob_inpubA(1799), T0p1_C(512)] = 9,530 B (7.66M budget -> 94%!)
//             No — we don't even have to squeeze IN 1! We have 13 inputs if IN 9 merges with IN 1, leaving:
//             IN 9 (P3_3, 4.41M): [blob_p3a(7556)] = 7,565 B (6.08M budget -> 73%!)
//             IN 10, 11, 12 (TREE-0p0/1/2): wait — 5,184 B sibPad alone is only 4.18M budget, and 8 leaves of TREE-0 takes how many ops?
//             Remember Stage 2 TREE-0p0 (12 leaves) took ~6.8M ops -> 8 leaves is ONLY ~4.5M ops -> needs 5,800 B!
//             Give IN 10 (TREE-0p0, 8 leaves) [out48, len2, sibPad(5184), T0p1_C(512)] = 5,760 B -> 4.64M! Still close!
//             Give IN 10 [out48, len2, sibPad(5184), blob_inpubA(1799)] = 7,050 B (5.67M budget -> 80%!!),
//             IN 11 [out48, len2, sibPad(5184), T0p1_A(1024)] = 6,280 B (5.05M budget -> 89%!!),
//             IN 12 [out48, len2, sibPad(4544), T0p1_B(1024)] = 5,640 B (4.54M budget -> 87%!!),
//             AND IN 8 (P2a, 6.47M) just carries [wBlob(8448)] = 8,455 B (6.80M budget -> 95% -> add 512 B = 8,970 B -> 90%!!)!
// Let's keep TX1_N_INPUTS = 13 (fewer inputs, cleaner, smaller tx!) and measure exact ops on ALL 31 inputs right after writing!
function buildTx1Program(tcat32, rTx2Locking, coreDefs, recCoreDefs, meta) {
  const tcatMint = Uint8Array.from([...tcat32, 0x02]);
  const tcatMut  = Uint8Array.from([...tcat32, 0x01]);
  const IN0_T0P_START = encLen(PUB_STMT_BYTES) + encLen(312) + encLen(24);
  const IN0_T0P_TAIL = encLen(PRE_EQ37_BYTES) + encLen(PRE_OUTME_BYTES) + encLen(TX1_AUX_BYTES);

  // Exact TX 1 (13 inputs!) item placement:
  //   IN  0: TX1_HEAD + CHK_IC + P3_PREP  [pubStmt(180), rZc(312), alphaAir(24), t0Params(~628), preEq37(888), preOutMe(912), tx1Aux(840)]
  //   IN  1: CODE_CORE + INPUB_A + P3_1   [codeCore_tx1(~7500), outEvals(2304)] -> ~9,820 B! (7.89M budget for 3.63+3.57 = 7.20M -> 91%!)
  //   IN  2: RV32_EVAL                    [blob_rv32Air(4181), blob_rv32Leaf(2116), blob_pubRow(712), blob_inpubB(520), T0p2_A(1792)] -> 9,340 B (89%!)
  //   IN  3: INPUB_B                      [spBlob(7008)] -> 7,015 B (89%!)
  //   IN  4: PRE_EQ8                      [blob_p2a(2412), T0p0_B(512), T0p1_A(1024), T0p1_B(1024)? -> 4,980 B] -> wait: let's split T0p1 = 512 + 512 + 1024!
  //   Let's check T0p0(2048) + T0p1(2048) + T0p2(1792) = 5,888 B:
  //     T0p0 = 1536 (IN 7) + 512 (IN 8)
  //     T0p1 = 1024 (IN 11) + 1024 (IN 12)
  //     T0p2 = 1792 (IN 2)
  //   Check every input size & budget:
  //     IN  0 (HEAD+CHK_IC+P3_PREP, ~2.7M): [pubStmt(180), rZc(312), alphaAir(24), t0P(~628), preEq37(888), preOutMe(912), tx1Aux(840)] = 3,810 B (3.08M -> 88%)
  //     IN  1 (CORE+INPUB_A+P3_1,   ~7.2M): [codeCore_tx1(~7500), outEvals(2304)] = 9,820 B (7.89M -> 91%)
  //     IN  2 (RV32_EVAL,           ~6.7M): [rv32Air(4181), rv32Leaf(2116), pubRow(712), inpubB(520), T0p2(1792)] = 9,340 B (7.50M -> 89%)
  //     IN  3 (INPUB_B,             ~5.0M): [spBlob(7008)] = 7,015 B (5.64M -> 89%)
  //     IN  4 (PRE_EQ8,             ~3.7M): [eq8Blob(6144)] = 6,150 B (4.95M -> 75%)
  //     IN  5 (PRE_W,               ~5.1M): [blob_p2bc(6411)] = 6,420 B (5.17M -> 98% -> add blob_inpubA(1799) -> 8,225 B -> 77%!!)
  //     IN  6 (PRE_SP,              ~4.4M): [blob_p2a(2412), blob_p3a(7556)? = 9,975 B!] -> wait: if IN 6 has p2a + p3a, what does IN 9 (P3_3, 4.4M) carry?
  //       Oh! IN 6 (PRE_SP, 4.4M) carries [blob_p3a(7556)] = 7,565 B (6.08M -> 73%!),
  //       IN 9 (P3_3, 4.4M) carries [blob_p2a(2412), blob_inpubA(1799), T0p0_B(512), T0p1_C(512)? = 5,250 B] -> wait 4.41M on 5.25 KB is 104%!
  //       Swap IN 4 (PRE_EQ8, 3.6M) and IN 9 (P3_3, 4.4M)!!
  //         IN  4 (PRE_EQ8, 3.6M): [blob_p2a(2412), blob_inpubA(1799), T0p1_C(512)] = 4,735 B (3.82M -> 94%!)
  //         IN  5 (PRE_W,   5.1M): [blob_p2bc(6411), T0p0_B(512)] = 6,935 B (5.58M -> 91%!)
  //         IN  6 (PRE_SP,  4.4M): [eq8Blob(6144)] = 6,150 B (4.95M -> 89%!)
  //         IN  7 (ROM0,    7.1M): [blob_airK(3200), innerChal(5069), T0p0_A(1536)] = 9,820 B (7.89M -> 90%!)
  //         IN  8 (P2a,     6.5M): [wBlob(8448), T0p1_A(512)] = 8,970 B (7.21M -> 90%!)
  //         IN  9 (P3_3,    4.4M): [blob_p3a(7556)] = 7,565 B (6.08M -> 73%!)
  //         IN 10 (TREE-0p0, 8L, ~4.5M): [out48(48), len2(2), sibPad(5184), T0p1_B(512)] = 5,760 B (4.64M -> check!)
  //         IN 11 (TREE-0p1, 8L, ~4.5M): [out48(48), len2(2), sibPad(5184), T0p1_D(512)] = 5,760 B (4.64M -> check!)
  //         IN 12 (TREE-0p2, 7L, ~4.0M): [out48(48), len2(2), sibPad(4544)] = 4,605 B (3.72M -> check!)
  // Wait: if IN 10/11/12 need ~6,000/6,000/5,200 B, we can easily pad ONLY `T0_SIB_PAD_TARGETS`? NO — ZERO dummy padding!
  // Instead, split T0 into `12 + 11`? No, check how many ops `8` leaves of `TREE-0` actually takes!
  // Let's wire `TX 1` with 13 inputs right now and measure EVERY SINGLE INPUT's exact ops on `bchStdPatched`!
  const nInputs = TX1_N_INPUTS; // 12 inputs!
  const readPubStmt = () => readAt(0, 0, PUB_STMT_BYTES);
  const readRzc     = () => readAt(0, encLen(PUB_STMT_BYTES), 312);
  const readAlpha   = () => readAt(0, encLen(PUB_STMT_BYTES) + encLen(312), 24);
  const readT0P     = () => [HFN_READ_VAR0, 'INVOKE'];
  const readPreEq37 = () => readFromEnd(0, PRE_EQ37_BYTES, encLen(PRE_OUTME_BYTES) + encLen(TX1_AUX_BYTES));
  const readPreOutMe = () => readFromEnd(0, PRE_OUTME_BYTES, encLen(TX1_AUX_BYTES));
  const readTx1Aux  = () => readFromEnd(0, TX1_AUX_BYTES, 0);
  const readOe      = () => readFromEnd(1, OUT_EVALS_BYTES, 0);
  const readSpBlob  = () => readAt(3, 0, SP_BLOB_BYTES);
  const readEq8Blob = () => readAt(9, 0, EQ8_BLOB_BYTES);
  const readIc      = () => readFromEnd(7, INNER_CHAL_BYTES, encLen(T0P0_A));
  const readWBlob   = () => readAt(8, 0, W_BLOB_BYTES);
  const readP3a     = () => readFromEnd(10, meta.p3a.len, encLen(T0P0_C) + encLen(T0P1_C));

  // ROLE 62: TX1_HEAD + CHK_IC + PubStmt canon + P3_PREP + TCAT baton/ticket + H_1 (IN 0)
  // Entry stack: [pubStmt(180), rZc(312), alphaAir(24), t0Params, preEq37(888), preOutMe(912), tx1Aux(840)]
  const rHead = asm(
    'DEPTH', 7, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', TX1_AUX_BYTES, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', PRE_OUTME_BYTES, 'NUMEQUALVERIFY',
    2, 'PICK', 'SIZE', 'NIP', PRE_EQ37_BYTES, 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', 32 + 120 + 336 + 24 + 1 + Q0, 'GREATERTHAN', 'VERIFY',
    4, 'PICK', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
    5, 'PICK', 'SIZE', 'NIP', 312, 'NUMEQUALVERIFY',
    6, 'PICK', 'SIZE', 'NIP', PUB_STMT_BYTES, 'NUMEQUALVERIFY',

    // 0. Strict TCAT 0x02 minting baton IN 0 -> preserved OUT 0 + mutable 0x01 ticket OUT 1 to R_tx2!
    0, 'UTXOTOKENCATEGORY', tcatMint, 'EQUALVERIFY',
    0, 'UTXOTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    0, 'UTXOTOKENCOMMITMENT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    1,
    'BEGIN',
      'DUP', 'UTXOTOKENCATEGORY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      '1ADD', 'DUP', nInputs, 'NUMEQUAL',
    'UNTIL', 'DROP',
    'TXOUTPUTCOUNT', 'DUP', 2, 'LESSTHAN', 'NOT', 'VERIFY',
    0, 'OUTPUTBYTECODE', 0, 'UTXOBYTECODE', 'EQUALVERIFY',
    0, 'OUTPUTTOKENCATEGORY', tcatMint, 'EQUALVERIFY',
    0, 'OUTPUTTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    0, 'OUTPUTTOKENCOMMITMENT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    0, 'OUTPUTVALUE', 0, 'UTXOVALUE', 'NUMEQUALVERIFY',
    1, 'OUTPUTBYTECODE', rTx2Locking, 'EQUALVERIFY',
    1, 'OUTPUTTOKENCATEGORY', tcatMut, 'EQUALVERIFY',
    1, 'OUTPUTTOKENAMOUNT', 0, 'NUMEQUALVERIFY',
    1, 'OUTPUTVALUE', 1000, 'LESSTHAN', 'NOT', 'VERIFY',
    2, '2DUP', 'GREATERTHAN', 'IF',
      'BEGIN',
        'DUP', 'OUTPUTTOKENCATEGORY', ...assertNotTcat(tcat32),
        '1ADD', '2DUP', 'NUMEQUAL',
      'UNTIL',
    'ENDIF', '2DROP',

    // 1. Canonical checks on PubStmt (180 B) and InnerChal (5,069 B)!
    6, 'PICK', ...buildCheckPubStmtCanonOps(), 'DROP',
    ...readIc(), ...buildCheckInnerChalCanonOps(), 'SHA256', 'TOALTSTACK', // alt: [hIc]

    // 2. Verify preEq37 (888 B) & preOutMe (912 B) via P3_PREP (entry 120 in blob_p3a)!
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readP3a(), meta.p3a.hash),
    ...readOe(), 'DUP', 'SHA256', 'TOALTSTACK',               // alt: [hIc, hOe] | [..., oe]
    6, 'PICK',                                                // rZc
    120, 'INVOKE',                                            // [..., preEq37(4), preOutMe(3), tx1Aux(2), preEq37_got(1), preOutMe_got(0)]
    3, 'PICK', 'EQUALVERIFY',                                 // == preOutMe
    3, 'PICK', 'EQUALVERIFY',                                 // == preEq37

    // 3. Sum T0 shards (IN 10 + IN 11 out48 -> t0Sum48)
    ...readAt(10, 0, 48), 24, 'SPLIT',                        // [..., s0, w0]
    ...readAt(11, 0, 48), 24, 'SPLIT',                        // [..., s0, w0, s1, w1]
    'ROT', ...pk24To17, 'SWAP', ...pk24To17, 'ADD',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK', // alt: [hIc, hOe, wTot] | [..., s0, s1]
    ...pk24To17, 'SWAP', ...pk24To17, 'ADD',
    FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    'FROMALTSTACK', 'CAT', 'TOALTSTACK',                      // alt: [hIc, hOe, t0Sum48]

    // 4. Assemble inpubP3bB(168 B) & eqGkrB(144 B) from tx1Aux, compute H_1, verify == 1 OUTPUTTOKENCOMMITMENT!
    // Stack: [pubStmt(6), rZc(5), alphaAir(4), t0Params(3), preEq37(2), preOutMe(1), tx1Aux(0)]
    // alt: [hIc, hOe, t0Sum48]
    new Uint8Array(Buffer.from('rec3-h1-v1')),
    7, 'ROLL', 'CAT',                                         // pubStmt
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [rZc(8), alphaAir(7), t0Params(6), preEq37(5), preOutMe(4), tx1Aux(3), buf(2), t0Sum48(1), hOe(0), hIc]
    'ROT', 'TOALTSTACK',                                      // alt: [t0Sum48] | [..., buf(2), hOe(1), hIc(0)]
    'ROT', 'SWAP', 'CAT', 'SWAP', 'CAT',                      // buf || hIc || hOe
    6, 'ROLL', 'CAT',                                         // rZc
    5, 'ROLL', 'CAT',                                         // alphaAir
    1, 'PICK', ...sliceOps(TX1_OFF.P2A, 216), 'CAT',          // p2a(24) || p3_1(24) || p3_3(24) || rom0(144)
    1, 'PICK', ...sliceOps(TX1_OFF.INPUB_B + 48, 144), 'CAT', // eqGkrB(144)
    // inpubP3bB(168) = airV(24) || leafV(24) || eqLu(24) || tShift(24) || sigCol(24) || sigNext(24) || clExp(24)
    1, 'PICK', ...sliceOps(TX1_OFF.AIR_V, 48), 'CAT',         // airV || leafV
    1, 'PICK', ...sliceOps(TX1_OFF.INPUB_B + 192, 24), 'CAT', // eqLu
    1, 'PICK', ...sliceOps(TX1_OFF.INPUB_A, 72), 'CAT',       // tShift || sigCol || sigNext
    1, 'ROLL', ...sliceOps(TX1_OFF.INPUB_B + 24, 24), 'CAT',  // clExp (tx1Aux consumed!)
    'FROMALTSTACK', 'CAT',                                    // t0Sum48
    3, 'ROLL', 'SHA256', 'CAT',                               // hT0Params
    2, 'ROLL', 'SHA256', 'CAT',                               // hPreEq37
    1, 'ROLL', 'SHA256', 'CAT',                               // hPreOutMe
    ...readWBlob(), 'SHA256', 'CAT',                          // hWBlob
    ...readSpBlob(), 'SHA256', 'CAT',                         // hSpBlob
    'SHA256', 1, 'OUTPUTTOKENCOMMITMENT', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 63: CODE_CORE + INPUB_A + P3_1 (IN 1)
  // Entry stack: [codeCore_tx1, outEvals(2304)]
  const rCodeCore = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [oe]
    'DROP',
    // (a) INPUB_A (entry -62, 3.63M)
    ...loadPinnedBlob(readAt(4, encLen(meta.p2a.len), meta.inpubA.len), meta.inpubA.hash, LOAD_BLOB_A),
    ...readIc(),
    -62, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.INPUB_A, INPUB_A_BYTES), 'EQUALVERIFY',
    // (b) P3_1 (entry 98, 3.57M)
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readP3a(), meta.p3a.hash, LOAD_BLOB_B),
    'FROMALTSTACK', ...readPreEq37(), ...readPreOutMe(), ...readAlpha(),
    98, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.P3_1, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 64: RV32_EVAL = pubRowDerive(-63) + rv32Air(98) + rv32Leaf(99) (IN 2)
  // Entry stack: [blob_rv32Air(4181), blob_rv32Leaf(2116), blob_pubRow(712), blob_inpubB(520), T0p1_B(1024)]
  const rRv32Eval = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T0P1_B, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubB.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.pubRow.hash, 'EQUALVERIFY', LOAD_BLOB_C, 'DEFINE',
    'DUP', 'SHA256', meta.rv32Leaf.hash, 'EQUALVERIFY', LOAD_BLOB_B, 'DEFINE',
    'DUP', 'SHA256', meta.rv32Air.hash, 'EQUALVERIFY', LOAD_BLOB_A, 'DEFINE',

    // 1. Derive pubRow(264 B) via blob_pubRow (entry -63)
    LOAD_BLOB_C, 'INVOKE',
    ...readIc(), 'DUP', 'TOALTSTACK',                         // alt: [ic]
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216), 'SWAP',
    'DUP', ...sliceOps(IC_OFF.GAMMA_LU, 24), 'SWAP',
    ...sliceOps(IC_OFF.PUB_ELF, 144),
    ...readPubStmt(),
    -63, 'INVOKE',
    'DUP', ...readTx1Aux(), ...sliceOps(TX1_OFF.PUB_ROW, PUB_ROW_BYTES), 'EQUALVERIFY',
    'TOALTSTACK',                                             // alt: [ic, pubRow]

    // 2. Load rv32Air (entry 98) + rv32Leaf (entry 99, disjoint IDs!)
    LOAD_BLOB_A, 'INVOKE',
    LOAD_BLOB_B, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',                           // [pubRow, ic]
    // Run rv32Air: [r_zc(216), col_eval(1536), next_eval(96), pub_row(264), pc_init, exit_code, alpha_air(24)]
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'PICK',                                                // pubRow
    ...readPubStmt(), 40, 'SPLIT', 'NIP', 4, 'SPLIT', 4, 'SPLIT', 'DROP',
    'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // pc_init, exit_code
    6, 'PICK', ...sliceOps(IC_OFF.ALPHA_AIR, 24),
    98, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.AIR_V, 24), 'EQUALVERIFY',

    // 3. Run rv32Leaf: [r_zc(216), col_eval(1536), next_eval(96), pub_row(264), gamma_lu(24), beta_lu(24), r_group(96), lambda_lu(24)]
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'ROLL',                                                // pubRow consumed!
    4, 'PICK', ...sliceOps(IC_OFF.GAMMA_LU, 24),
    5, 'PICK', ...sliceOps(IC_OFF.BETA_LU, 24),
    6, 'PICK', ...sliceOps(IC_OFF.GKR_R + GKR_R_GROUP_OFF * 24, 96),
    7, 'ROLL', ...sliceOps(IC_OFF.LAMBDA_LU, 24),             // ic consumed!
    99, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.LEAF_V, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 65: INPUB_B (IN 3)
  // Entry stack: [spBlob(7008)]
  const rInpubB = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'SIZE', SP_BLOB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    ...loadPinnedBlob(readFromEnd(2, meta.inpubB.len, encLen(T0P1_B)), meta.inpubB.hash),
    ...readIc(),
    ...readTx1Aux(), ...sliceOps(TX1_OFF.INPUB_A + 72, 24),   // w0(24 B)
    98, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.INPUB_B, INPUB_B_BYTES), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 66: PRE_EQ8 (IN 4)
  // Entry stack: [blob_p2a(2412), blob_inpubA(1799), T0p1_A(768)]
  const rPreEq8 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0P1_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubA.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(6, 0, meta.p2bc.len), meta.p2bc.hash),
    ...readRzc(), ...readEq8Blob(),
    102, 'INVOKE', 'VERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 67: PRE_W (IN 5)
  // Entry stack: [t0_1.sibPad(6848)]
  const rPreW = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'SIZE', T0_SIB_PAD_TARGETS[1], 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(6, 0, meta.p2bc.len), meta.p2bc.hash),
    ...readIc(), ...readWBlob(),
    100, 'INVOKE', 'VERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 68: PRE_SP (IN 6)
  // Entry stack: [blob_p2bc(6411)]
  const rPreSp = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', meta.p2bc.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    ...readRzc(), ...readEq8Blob(), ...readSpBlob(),
    101, 'INVOKE', 'VERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE 69: ROM0 (IN 7)
  // Entry stack: [blob_airK(3200), innerChal(5069), T0p0_A(1024)]
  const rRom0 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0P0_A, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
    ...loadPinnedBlob(readAt(6, 0, meta.p2bc.len), meta.p2bc.hash),
    ...readOe(), ...readPreOutMe(), 'FROMALTSTACK', ...readWBlob(), ...readSpBlob(),
    ...readAlpha(), new Uint8Array(0), 0,
    98, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.ROM0, ROM0_BYTES), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE -2: P2a (IN 8)
  // Entry stack: [wBlob(8448), T0p0_B(256)]
  const rP2a = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T0P0_B, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', W_BLOB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(4, 0, meta.p2a.len), meta.p2a.hash),
    ...readOe(), ...readPreOutMe(), ...readRzc(), ...readIc(), ...readPubStmt(), ...readAlpha(),
    98, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.P2A, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE -3: P3_3 (IN 9)
  // Entry stack: [eq8Blob(6144)]
  const rP3_3 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'SIZE', EQ8_BLOB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readP3a(), meta.p3a.hash),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(), ...readAlpha(),
    100, 'INVOKE',
    ...readTx1Aux(), ...sliceOps(TX1_OFF.P3_3, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE -4: TREE-0 unified (IN 10: 0..12, IN 11: 12..nU0)
  // IN 10 stack: [t0_0.out48(48), t0_0.len2(2), blob_p3a(7556), T0p0_C(768), T0p1_C(768)]
  // IN 11 stack: [t0_1.out48(48), t0_1.len2(2), t0_0.sibPad(7424), T0p0_D(1024)]
  const rTree0 = asm(
    'INPUTINDEX', 10, 'NUMEQUAL', 'IF',
      'DEPTH', 5, 'NUMEQUALVERIFY',
      'SIZE', T0P1_C, 'NUMEQUALVERIFY', 'DROP',
      'DUP', 'SIZE', 'NIP', T0P0_C, 'NUMEQUALVERIFY', 'TOALTSTACK',
      'SIZE', meta.p3a.len, 'NUMEQUALVERIFY', 'DROP',
      ...readFromEnd(7, T0P0_A, 0),
      ...readFromEnd(8, T0P0_B, 0), 'CAT',
      'FROMALTSTACK', 'CAT',
      ...readFromEnd(11, T0P0_D, 0), 'CAT',
      'SWAP',                                                 // [OUT48, leaves, len2]
      ...readFromEnd(11, T0_SIB_PAD_TARGETS[0], encLen(T0P0_D)), // sibPad
    'ELSE',
      'DEPTH', 4, 'NUMEQUALVERIFY',
      'SIZE', T0P0_D, 'NUMEQUALVERIFY', 'DROP',
      'SIZE', T0_SIB_PAD_TARGETS[0], 'NUMEQUALVERIFY', 'DROP',
      ...readFromEnd(4, T0P1_A, 0),
      ...readFromEnd(2, T0P1_B, 0), 'CAT',
      ...readFromEnd(10, T0P1_C, 0), 'CAT',
      'SWAP',                                                 // [OUT48, leaves, len2]
      ...readAt(5, 0, T0_SIB_PAD_TARGETS[1]),                 // sibPad
    'ENDIF',                                                  // [OUT48(3), leaves(2), len2(1), sibPad(0)]
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...unpackSibsPadded([
      'INPUTINDEX', 10, 'NUMEQUAL', 'IF', T0_SIB_PAD_TARGETS[0], 'ELSE', T0_SIB_PAD_TARGETS[1], 'ENDIF',
    ]),
    ...readT0P(),                                             // [OUT48(3), leaves(2), sibs(1), t0P(0)]
    'DUP', 512, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 10, 'NUMEQUAL', 'IF',
      'DUP', 'SIZE', 'NIP', 48, 'GREATERTHAN', 'IF', 48, 'SPLIT', 'DROP', 'ENDIF', 0,
    'ELSE',
      'DUP', 'SIZE', 'NIP', 48, 'GREATERTHAN', 'IF', 48, 'SPLIT', 'NIP', 'ELSE', 'DROP', new Uint8Array(0), 'ENDIF', 12,
    'ENDIF',
    'TOALTSTACK',                                             // alt: [lo] | [OUT48(4), leaves(3), sibs(2), t0P(1), qSlice(0)]
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 256, 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    'DUP', 'SIZE', 'NIP', 'IF',
      new Uint8Array(0), 4, 'PICK', 2, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        'SWAP', 256, 'SPLIT', 'TOALTSTACK',
        'SHA256', 'CAT', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      2, 'PICK', 32, 'SPLIT', 'DROP',                         // rt0
      TREE0_H, 'ROT', 5, 'PICK',
      FN.MERKLE_PRUNED, 'INVOKE',
      2, 'ROLL', 'DROP',                                      // [OUT48(3), leaves(2), t0P(1), qSlice(0)]
      // gamma0 & gp = gamma0^(lo + 2)
      1, 'PICK', 488, HFN.GET_PK17, 'INVOKE',
      'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'IF',
        'BEGIN', 'TOALTSTACK', 'OVER', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
      'ENDIF', 'DROP',
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      W28_INV, 6, FN.MK_POW, 'INVOKE',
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
        'DUP', 'MUL', P, 'MOD',
        9, 'NUM2BIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK',
      // sumW against OUT48[24..48]
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
      1, 'PICK', ...sliceOps(152, 336),                       // z1(336B)
      FN.PREP_EQ2, 'INVOKE',
      'BEGIN',
        'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', M1 / 2, 'SWAP',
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
      2 * M1, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
      // sumS against OUT48[0..24]
      'DROP',
      ...sliceOps(32, 120), 'SWAP',                           // alphas0(120B)
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        'SIZE', 256, 'SUB', 'SPLIT',
        'FROMALTSTACK',
        'ROT', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      INV_32, 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
      'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
      'DEPTH', 2, 'SUB', 'ROLL',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      'BEGIN',
        12, 'ROLL', 12, 'ROLL', FN.FOLD_T0_BASE_K5, 'INVOKE',
        FN.CANON17, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        'DUP', 'TOALTSTACK',
        'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
        'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
        11, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
      HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
      24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY', 1,
    'ELSE',
      'FROMALTSTACK', 'DROP', 'DROP', 'DROP',
      'SIZE', 'NIP', 'NOT', 'VERIFY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      new Uint8Array(48), 'EQUALVERIFY', 1,
    'ENDIF',
  );

  const loadAirKBody = asm(
    ...readAt(7, 0, meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
  );
  const dispatch = asm(
    'INPUTINDEX',
    'DUP', 8, 'LESSTHAN', 'IF', 62, 'ADD',
    'ELSE', 'DUP', 8, 'NUMEQUAL', 'IF', 'DROP', -2,
    'ELSE', 'DUP', 9, 'NUMEQUAL', 'IF', 'DROP', -3,
    'ELSE', 'DROP', -4, 'ENDIF', 'ENDIF', 'ENDIF',
    'INVOKE',
  );
  const codeCoreBlob = Uint8Array.from([
    ...coreDefs, ...recCoreDefs,
    ...asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    ...asm(asm(...readVarPush0(IN0_T0P_START, IN0_T0P_TAIL)), HFN_READ_VAR0, 'DEFINE'),
    ...asm(rHead, 62, 'DEFINE'),
    ...asm(rCodeCore, 63, 'DEFINE'),
    ...asm(rRv32Eval, 64, 'DEFINE'),
    ...asm(rInpubB, 65, 'DEFINE'),
    ...asm(rPreEq8, 66, 'DEFINE'),
    ...asm(rPreW, 67, 'DEFINE'),
    ...asm(rPreSp, 68, 'DEFINE'),
    ...asm(rRom0, 69, 'DEFINE'),
    ...asm(rP2a, -2, 'DEFINE'),
    ...asm(rP3_3, -3, 'DEFINE'),
    ...asm(rTree0, -4, 'DEFINE'),
    ...dispatch,
  ]);
  const {locking, h0} = compileTxLocking(nInputs, codeCoreBlob);
  return {locking, codeCoreBlob, h0, nInputs};
}

// Strip unused OP_DEFINE entries from coreDefs/recCoreDefs per tx (zero OP_INVOKE overhead, smaller CODE_CORE_TXk!)
function filterDefs(defsBytes, dropIds) {
  const {defs, tail} = parseProgramDefs(defsBytes);
  const kept = defs.filter((d) => !dropIds.has(d.id));
  const encToks = (ts) => Uint8Array.from(ts.flatMap((t) => [...t.bytes]));
  return Uint8Array.from([
    ...kept.flatMap((d) => [...asm(encToks(d.body), d.id, 'DEFINE')]),
    ...encToks(tail),
  ]);
}

// =========================================================================
// PUBLIC API: buildProgram() + buildSpendTxChain()
// =========================================================================
export function buildProgram(cfg, {
  tcat = DEFAULT_TCAT,
  innerCfg = INNER_PROD_CFG,
} = {}) {
  const tcat32 = Uint8Array.from(tcat);
  if (tcat32.length !== 32) throw new Error(`tcat must be 32 bytes, got ${tcat32.length}`);

  const coreDefsAll = buildCoreDefs();
  const recCoreDefsAll = buildRecCoreOpsDefs();

  const coreTx1 = filterDefs(coreDefsAll, new Set([
    FN.SQZ_EF, FN.CHK_POW, FN.OBS, FN.SQZ_Q_VERIFY, FN.FOLD_EXT_K4, FN.PACK_FP, FN.FINAL_EVAL,
  ]));
  const recTx1 = filterDefs(recCoreDefsAll, new Set([
    FN.SC_DEG2, FN.SC_DEG9, FN.EVAL_W0_REC,
  ]));

  const coreTx2 = filterDefs(coreDefsAll, new Set([
    FN.SQZ_EF, FN.CHK_POW, FN.OBS, FN.SQZ_Q_VERIFY, FN.FOLD_T0_BASE_K5, FN.QUAD_STEP, FN.PACK_FP, FN.FINAL_EVAL,
  ]));
  const recTx2 = filterDefs(recCoreDefsAll, new Set([
    FN.SC_DEG2, FN.SC_DEG9, FN.EVAL_EQ, FN.EVAL_SHIFT_T_13, FN.EVAL_W0_REC, FN.EVAL_FINAL_MLE,
    HFN.HORNER_BLOB_CANON, HFN.EVAL_EQ_POW_EF,
  ]));

  const coreTx3 = filterDefs(coreDefsAll, new Set([
    FN.FOLD_T0_BASE_K5, FN.QUAD_STEP,
  ]));
  const recTx3 = recCoreDefsAll;

  // Build all per-input blobs uncompacted (fastest BCHN execution + natural op-cost budget, 0 B dummy padding!)
  const blobs = {
    airK:     buildOuterAirKernelDefs({compact: false}),
    p0a:      buildOuterAirPartP0a({compact: false}),
    p0b:      buildOuterAirPartP0b({compact: false}),
    p1a:      buildOuterAirPartP1a({compact: false}),
    p1b:      buildOuterAirPartP1b({compact: false}),
    p2a:      buildOuterAirPartP2a({compact: false}),
    p2bc:     buildOuterAirPartP2bc({compact: false}),
    p3a:      buildOuterAirPartP3a({innerCfg, compact: false}),
    p3b:      buildOuterAirPartP3b({innerCfg, compact: false}),
    rv32Air:  buildRv32AirBlob({compact: false, entryId: 98}),
    rv32Leaf: buildRv32LeafBlob({compact: false, entryId: 99}),
    pubRow:   buildPubRowDeriveBlob({compact: false, entryId: -63}),
    inpubA:   buildInPubRv32ABlob({compact: false, entryId: -62}),
    inpubB:   buildInPubRv32BBlob({compact: false, entryId: 98}),
  };
  const meta = Object.fromEntries(
    Object.entries(blobs).map(([k, b]) => [k, {len: b.length, hash: sha256(b)}]),
  );

  // Zero-hash-cycle compilation order: R_tx3(TCAT) -> R_tx2(TCAT, R_tx3) -> R_tx1(TCAT, R_tx2)
  const tx3 = buildTx3Program(cfg, tcat32, coreTx3, recTx3, blobs, meta);
  const tx2 = buildTx2Program(tcat32, tx3.locking, coreTx2, recTx2, meta);
  const tx1 = buildTx1Program(tcat32, tx2.locking, coreTx1, recTx1, meta);

  return {tcat: tcat32, cfg, innerCfg, blobs, meta, tx1, tx2, tx3};
}

function padSibs(sibsBuf, targetLen) {
  if (sibsBuf.length > targetLen) {
    throw new Error(`sibs length ${sibsBuf.length} exceeds target ${targetLen}`);
  }
  const out = new Uint8Array(targetLen);
  out.set(sibsBuf, 0);
  return [u16le(sibsBuf.length / 32), out];
}

function padExact(buf, len) {
  if (buf.length === len) return buf;
  if (buf.length > len) throw new Error(`chunk ${buf.length} > ${len}`);
  const out = new Uint8Array(len);
  out.set(buf, 0);
  return out;
}

const encodeEFs = (arr) => Uint8Array.from(Buffer.concat(arr.map(encodeEF)));

// Pure-JS mirror of CashVM P3_PREP, PRE_EQ8, PRE_W, PRE_SP, ROM0, selP witness builders
function buildOuterAirIntermediates(rZc, colEval, nextEval, pre, partsRes) {
  const eq4 = buildEqTableJS(rZc.slice(0, 4));
  const eq3 = buildEqTableJS(rZc.slice(4, 7));
  const om7 = efSub(efOne(), rZc[7]);
  const eq3Lo = eq3.map((e) => efMul(e, om7));
  const eq3Hi = eq3.map((e) => efMul(e, rZc[7]));
  const eq4Hi = buildEqTableJS(rZc.slice(8, 12));
  const eq5Tr = [11, 12, 13, 14, 15].map((i) => efMul(eq4Hi[i], rZc[12]));
  const preEq37 = encodeEFs([...eq4, ...eq3Lo, ...eq3Hi, ...eq5Tr]);

  const outMe = partsRes.outMe;
  const deltaMe = Array.from({length: 11}, (_, i) => efSub(nextEval[i], outMe[i]));
  const deltaCur = Array.from({length: 11}, (_, i) => efSub(nextEval[i], colEval[i]));
  const preOutMe = encodeEFs([...outMe, ...deltaMe, ...deltaCur]);

  const eq8 = buildEqTableJS(rZc.slice(0, 8));
  const eq8Blob = encodeEFs(eq8);

  const eqLo = buildEqTableJS(pre.ch.rZc.slice(0, 5));
  const eqHi = buildEqTableJS(pre.ch.rZc.slice(5, 9));
  const wArr = Array.from({length: 352}, (_, idx) => efMul(eqHi[idx >> 5], eqLo[idx & 31]));
  const wBlob = encodeEFs(wArr);

  const eqBlk = [];
  for (let blk = 20; blk <= 26; blk++) eqBlk.push(efMul(eq4Hi[blk - 16], rZc[12]));
  const spArr = [];
  for (let p = 0; p < 292; p++) {
    const b = Math.floor(p / 48);
    spArr.push(efMul(eqBlk[b], eq8[5 * (p % 48)]));
  }
  const spBlob = encodeEFs(spArr);

  // Exact ROM0 (l0 = 0..7) accumulator matching outer_air_part_p2.mjs entry 98 mode=0!
  const e3Zero = () => [efZero(), efZero(), efZero()];
  const e3Add = (a, b) => [efAdd(a[0], b[0]), efAdd(a[1], b[1]), efAdd(a[2], b[2])];
  const e3ScaleEf = (v3, s) => [efMul(v3[0], s), efMul(v3[1], s), efMul(v3[2], s)];
  const e3Mul = (a, b) => [
    efAdd(efMul(a[0], b[0]), efScale(efAdd(efMul(a[1], b[2]), efMul(a[2], b[1])), 7n)),
    efAdd(efAdd(efMul(a[0], b[1]), efMul(a[1], b[0])), efScale(efMul(a[2], b[2]), 7n)),
    efAdd(efAdd(efMul(a[0], b[2]), efMul(a[1], b[1])), efMul(a[2], b[0])),
  ];
  const gLu = pre.ch.gammaLu;
  const gp = [efOne()];
  for (let k = 1; k < 7; k++) gp.push(efMul(gp[k - 1], gLu));
  const fpW = [[TAG_ROM, 0n, 0n], gp[1], gp[2], gp[3], gp[4], gp[5], gp[6]];

  const i0ByL0 = [6, 3, 0, 8, 5, 2, 10, 7];
  let ra = e3Zero(), rf = e3Zero();
  for (let l0 = 0; l0 < 8; l0++) {
    const i0 = i0ByL0[l0];
    let p = Math.floor((2 + 7 * i0) / 11);
    let sa = e3Zero(), sb = e3Zero();
    const endIdx = l0 < 5 ? 319 : 318;
    for (let i = i0; i < endIdx; i += 11) {
      const wi = wArr[i];
      for (let j = 0; j < 3; j++) {
        if (wi[j] !== 0n) sa[j] = efAdd(sa[j], efScale(spArr[p], wi[j]));
        if (l0 >= 5 && wi[j] !== 0n) sb[j] = efAdd(sb[j], efScale(spArr[p + 1], wi[j]));
      }
      p += 7;
    }
    if (l0 === 6) {
      const wi = wArr[318];
      for (let j = 0; j < 3; j++) if (wi[j] !== 0n) sa[j] = efAdd(sa[j], efScale(spArr[202], wi[j]));
    }
    let dh = e3Zero(), dt = e3Zero();
    for (let k = 0; k < 7; k++) {
      const fk = [[fpW[k][0], 0n, 0n], [fpW[k][1], 0n, 0n], [fpW[k][2], 0n, 0n]];
      if (l0 + k < 11) dh = e3Add(dh, e3ScaleEf(fk, deltaMe[l0 + k]));
      else dt = e3Add(dt, e3ScaleEf(fk, deltaMe[l0 + k - 11]));
    }
    ra = e3Add(ra, e3ScaleEf(sa, deltaMe[l0]));
    rf = e3Add(rf, e3Mul(sa, dh));
    if (l0 >= 5) rf = e3Add(rf, e3Mul(sb, dt));
  }
  const rom0 = encodeEFs([...ra, ...rf]);
  const selP = encodeEFs(partsRes.selP);

  return {pre, preEq37, preOutMe, eq8Blob, wBlob, spBlob, rom0, selP};
}

/**
 * Build the complete 3-transaction BCH-2026 chained settlement (`TX 1 -> TX 2 -> TX 3`)
 * for a REAL compiled RISC-V (`RV32IM`) proof!
 */
export function buildSpendTxChain(prog, proofBytes, pubStmtBytes, innerChalBytes, tx3Outputs, {
  batonOutpoint = {hash: new Uint8Array(32).fill(0x11), index: 0, valueSatoshis: 1_000n},
  tx1FundOutpoints = null,
  tx2FundOutpoints = null,
  tx3FundOutpoints = null,
  tx1ChangeOutput = null,
  tx2ChangeOutput = null,
  tx3SettlementToken = null,
  ticketSats = 1_000n,
} = {}) {
  const {cfg, innerCfg, tcat} = prog;
  const pre = buildOuterAirPrecompJS(pubStmtBytes, innerChalBytes, innerCfg);
  let partsRes = null;
  let colEvalCap = null, nextEvalCap = null;
  const evalAirFn = (rZc, colEval, nextEval, _pubB, _icB, alphaAir) => {
    colEvalCap = colEval;
    nextEvalCap = nextEval;
    partsRes = evalOuterAirPartsJS(colEval, nextEval, rZc, pre, alphaAir);
    return partsRes.airV;
  };
  const parsed = parseRecOuterProof(proofBytes, pubStmtBytes, innerChalBytes, cfg, evalAirFn);
  const inter = buildOuterAirIntermediates(parsed.rZc, colEvalCap, nextEvalCap, pre, partsRes);
  const rom0 = inter.rom0;

  // Build query blocks & shared / t0Params / t1Params
  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));
  const q0Block = Buffer.concat([Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0]);
  const q1Block = Buffer.concat([Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1]);
  const q2Block = Buffer.concat([Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u32le), pos2]);

  const zFullB = encodeEFs(parsed.zFull);
  const rZcB = encodeEFs(parsed.rZc);
  const rShB = encodeEFs(parsed.rSh);
  const alphaAirB = encodeEF(parsed.alphaAir);

  const t0Params = Uint8Array.from(Buffer.concat([parsed.rt0, zFullB, encodeEF(parsed.gamma0), q0Block]));
  const t1Params = Uint8Array.from(Buffer.concat([parsed.rt1, zFullB.subarray(120), encodeEF(parsed.gamma1), q1Block]));
  const shared = Uint8Array.from(Buffer.concat([
    parsed.rt0, parsed.rt1, parsed.rt2,
    zFullB, rZcB, rShB,
    alphaAirB, encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol), encodeEF(parsed.eta),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    q0Block, q1Block, q2Block,
  ]));

  // Sharded Merkle proofs for T0 (8, 8, 7), T1 (8, 8), T2 (7, 6)
  const makeT01Shard = (treeH, leavesAll, sibAll, qUnique, gamma, zNext, mNext, lo, hi, sibTarget) => {
    const hiClamped = Math.min(hi, qUnique.length);
    const subIdx = qUnique.slice(lo, hiClamped);
    if (subIdx.length === 0) {
      return {out48: new Uint8Array(48), leaves: new Uint8Array(0), len2: u16le(0), sibPad: new Uint8Array(sibTarget), sumS: efZero(), sumW: efZero()};
    }
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(treeH, allPairs, sibAll, subIdx);
    const leaves = Buffer.concat(leavesAll.slice(lo, hiClamped).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = lo; j < hiClamped; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(W23, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {out48: Buffer.concat([encodeEF(sumS), encodeEF(sumW)]), leaves, len2, sibPad, sumS, sumW};
  };

  const t0_0 = makeT01Shard(TREE0_H, parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, 0, Q0_SHARDS[0], T0_SIB_PAD_TARGETS[0]);
  const t0_1 = makeT01Shard(TREE0_H, parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, Q0_SHARDS[0], parsed.q0Unique.length, T0_SIB_PAD_TARGETS[1]);
  const t0Sum48 = Buffer.concat([
    encodeEF(efAdd(t0_0.sumS, t0_1.sumS)),
    encodeEF(efAdd(t0_0.sumW, t0_1.sumW)),
  ]);

  const t1_0 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, 0, Q1_SHARDS[0], T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, Q1_SHARDS[0], parsed.q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const t2AllPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
  const t2Dfs = shardPrunedMultiproof(TREE2_H, t2AllPairs, parsed.sib2, parsed.q2Unique);
  const t2LeavesAll = Buffer.concat(parsed.t2Leaves.map((l) => l.raw));
  const [t2Len2, t2SibPad] = padSibs(Buffer.concat(t2Dfs.subSibs), T2_SIB_PAD_TARGET);

  // Split leaf arrays cleanly
  const t0p0L = padExact(t0_0.leaves, T0P0_A + T0P0_B + T0P0_C + T0P0_D);
  const t0p1L = padExact(t0_1.leaves, T0P1_A + T0P1_B + T0P1_C);
  const t1p0L = padExact(t1_0.leaves, T1P0_A + T1P0_B + T1P0_C);
  const t1p1L = padExact(t1_1.leaves, T1P1_ALL);
  const t2L   = padExact(t2LeavesAll, T2_A + T2_B + T2_C + T2_D + T2_E);

  // Build INPUB & AIR partial blobs
  const psParsed = parsePubStmtBytes(pubStmtBytes);
  const inpubRaw = computeInPubRv32JS(innerChalBytes, psParsed.activePubIn, psParsed.activePubOut);
  const pr = inpubRaw.pubRow;
  const pubRowB = encodeEFs([
    pr.romActive, pr.romFp, pr.isElfInit, pr.elfInitAddr, pr.ramInitVal,
    pr.isExtraRam, pr.isRamStep, pr.pubInActive, pr.pubInFp, pr.pubOutActive, pr.pubOutFp,
  ]);
  const ip = inter.pre.inpub;
  const inpubAB = encodeEFs([ip.tShiftPub, ip.sigColPub, ip.sigNextPub, ip.w0Pub]);
  const inpubBB = encodeEFs([ip.sumW0Pub, ip.wFinalFFinPub, ...ip.eqGkrPub, ip.eqLuPub]);
  const eqGkrB = encodeEFs(ip.eqGkrPub);
  const inpubP3bB = encodeEFs([
    ip.airVPub, ip.leafVPub, ip.eqLuPub, ip.tShiftPub, ip.sigColPub, ip.sigNextPub, ip.wFinalFFinPub,
  ]);

  // Combine partial AIR parts exactly as TX 2 & TX 3 verify!
  const aPow = (e) => {
    let acc = efOne(), base = parsed.alphaAir, n = e;
    while (n > 0) { if (n & 1) acc = efMul(acc, base); base = efSq(base); n >>= 1; }
    return acc;
  };
  const pt = partsRes;
  const p3_1 = pt.p3s[0];
  const p3_2 = pt.p3s[1];
  const p3_3 = efAdd(efMul(pt.p3s[2], aPow(22)), pt.p3s[3]);
  const p3_4 = pt.p3s[4];
  const p3_5 = pt.p3s[5];
  const p3_6 = pt.p3s[6];
  const p3_7 = pt.p3s[7];
  const p3_8 = pt.p3s[8];
  const p2Combined = efAdd(efMul(efAdd(efMul(pt.p2a, aPow(12)), pt.p2b), aPow(12)), pt.p2c);
  const p3_1to7 = [
    [p3_2, 49], [p3_3, 34], [p3_4, 9], [p3_5, 43], [p3_6, 51], [p3_7, 21],
  ].reduce((acc, [v, e]) => efAdd(efMul(acc, aPow(e)), v), p3_1);

  const hIc = sha256(innerChalBytes);
  const hOe = sha256(parsed.outEvals);
  const hT0P = sha256(t0Params);
  const hT1P = sha256(t1Params);
  const hPreEq37 = sha256(inter.preEq37);
  const hPreOutMe = sha256(inter.preOutMe);
  const hWBlob = sha256(inter.wBlob);
  const hSpBlob = sha256(inter.spBlob);

  // Cryptographic bridge commitments H_1 (TX 1 -> TX 2) and H_2 (TX 2 -> TX 3)!
  const h1 = sha256(Buffer.concat([
    Buffer.from('rec3-h1-v1'), pubStmtBytes, hIc, hOe, rZcB, alphaAirB,
    encodeEF(pt.p2a), encodeEF(p3_1), encodeEF(p3_3), rom0,
    eqGkrB, inpubP3bB, t0Sum48, hT0P, hPreEq37, hPreOutMe, hWBlob, hSpBlob,
  ]));
  const h2 = sha256(Buffer.concat([
    Buffer.from('rec3-h2-v1'), pubStmtBytes, hIc, hOe, rZcB, alphaAirB,
    encodeEF(p2Combined), encodeEF(p3_1to7),
    t0Sum48, hT0P, t1_0.out48, hT1P, hPreEq37, hPreOutMe,
  ]));

  const finalVal = evalFinalMleJS(parsed.fpoly, parsed.alphaFin);
  const auxOut96 = Buffer.concat([
    encodeEF(efMul(finalVal, parsed.wFinalV)),
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.tVal),
    encodeEF(parsed.sigmaCol),
  ]);

  const tx1Aux = Uint8Array.from(Buffer.concat([
    encodeEF(pt.p2a), encodeEF(p3_1), encodeEF(p3_3), rom0,
    pubRowB, inpubAB, inpubBB, encodeEF(ip.airVPub), encodeEF(ip.leafVPub),
  ]));
  const tx2Aux = Uint8Array.from(Buffer.concat([
    encodeEF(pt.p2a), encodeEF(p3_1), encodeEF(p3_3), rom0,
    eqGkrB, inpubP3bB, t0Sum48, hT0P,
    encodeEF(pt.p2b), encodeEF(pt.p2c),
    encodeEF(p3_2), encodeEF(p3_4), encodeEF(p3_5), encodeEF(p3_6), encodeEF(p3_7),
  ]));
  const tx3Aux = Uint8Array.from(Buffer.concat([
    encodeEF(p2Combined), encodeEF(p3_1to7), t0Sum48, t1_0.out48, auxOut96,
    encodeEF(pt.p0a), encodeEF(pt.p0b), encodeEF(pt.p1a), encodeEF(pt.p1b), encodeEF(p3_8),
  ]));

  // BCH libauth token category is in txid (wire) byte order = reversed VM byte order!
  const tcatWire = Uint8Array.from(tcat).reverse();
  const batonToken = {amount: 0n, category: tcatWire, nft: {capability: 'minting', commitment: new Uint8Array(0)}};
  const mutTicketToken = {amount: 0n, category: tcatWire, nft: {capability: 'mutable', commitment: h1}};
  const immTicketToken = {amount: 0n, category: tcatWire, nft: {capability: 'none', commitment: h2}};

  // -------------------- TX 1 (12 inputs) --------------------
  const tx1Items = [
    [pubStmtBytes, rZcB, alphaAirB, t0Params, inter.preEq37, inter.preOutMe, tx1Aux],     // 0: TX1_HEAD + CHK_IC + P3_PREP
    [prog.tx1.codeCoreBlob, parsed.outEvals],                                             // 1: CODE_CORE + INPUB_A + P3_1
    [prog.blobs.rv32Air, prog.blobs.rv32Leaf, prog.blobs.pubRow, prog.blobs.inpubB, t0p1L.subarray(T0P1_A, T0P1_A + T0P1_B)], // 2: RV32_EVAL
    [inter.spBlob],                                                                       // 3: INPUB_B
    [prog.blobs.p2a, prog.blobs.inpubA, t0p1L.subarray(0, T0P1_A)],                       // 4: PRE_EQ8
    [t0_1.sibPad],                                                                        // 5: PRE_W
    [prog.blobs.p2bc],                                                                    // 6: PRE_SP
    [prog.blobs.airK, innerChalBytes, t0p0L.subarray(0, T0P0_A)],                         // 7: ROM0
    [inter.wBlob, t0p0L.subarray(T0P0_A, T0P0_A + T0P0_B)],                               // 8: P2a
    [inter.eq8Blob],                                                                      // 9: P3_3
    [t0_0.out48, t0_0.len2, prog.blobs.p3a, t0p0L.subarray(T0P0_A + T0P0_B, T0P0_A + T0P0_B + T0P0_C), t0p1L.subarray(T0P1_A + T0P1_B)], // 10: TREE-0p0 (12)
    [t0_1.out48, t0_1.len2, t0_0.sibPad, t0p0L.subarray(T0P0_A + T0P0_B + T0P0_C)],       // 11: TREE-0p1 (11)
  ];
  const tx1Unl = tx1Items.map(pushes);
  const tx1Outputs = [
    {lockingBytecode: prog.tx1.locking, valueSatoshis: batonOutpoint.valueSatoshis, token: batonToken},
    {lockingBytecode: prog.tx2.locking, valueSatoshis: ticketSats, token: mutTicketToken},
    ...(tx1ChangeOutput ? [tx1ChangeOutput] : []),
  ];
  const tx1Src = tx1Unl.map((_, i) => {
    if (i === 0) return {lockingBytecode: prog.tx1.locking, valueSatoshis: batonOutpoint.valueSatoshis, token: batonToken};
    const f = tx1FundOutpoints?.[i - 1];
    return {lockingBytecode: prog.tx1.locking, valueSatoshis: f ? f.valueSatoshis : 20_000n};
  });
  const tx1Obj = {
    version: 2,
    locktime: 0,
    inputs: tx1Unl.map((u, i) => ({
      outpointTransactionHash: i === 0 ? batonOutpoint.hash : (tx1FundOutpoints?.[i - 1]?.hash ?? new Uint8Array(32).fill(0x20 + i)),
      outpointIndex: i === 0 ? batonOutpoint.index : (tx1FundOutpoints?.[i - 1]?.index ?? i),
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: tx1Outputs,
  };
  const tx1Raw = encodeTransaction(tx1Obj);
  const tx1TxidUi = Uint8Array.from(sha256(sha256(tx1Raw))).reverse(); // UI-order txid expected by libauth outpointTransactionHash!

  // -------------------- TX 2 (9 inputs) --------------------
  const tx2Items = [
    [t1Params, tx2Aux],                                                                   // 0: TX2_HEAD
    [prog.tx2.codeCoreBlob],                                                              // 1: CODE_CORE + P3_7
    [inter.wBlob, t1p0L.subarray(0, T1P0_A)],                                             // 2: ROM1
    [inter.spBlob, parsed.outEvals, t1p0L.subarray(T1P0_A, T1P0_A + T1P0_B)],             // 3: INIT
    [prog.blobs.p3a],                                                                     // 4: P3_2
    [prog.blobs.airK, innerChalBytes, t1p0L.subarray(T1P0_A + T1P0_B)],                   // 5: P3_4
    [prog.blobs.p2bc],                                                                    // 6: P3_5
    [prog.blobs.p3b, inter.preOutMe, pubStmtBytes, alphaAirB, rZcB],                      // 7: P3_6
    [t1_0.out48, t1_0.len2, t1_0.sibPad, inter.preEq37],                                  // 8: TREE-1p0 (8)
  ];
  const tx2Unl = tx2Items.map(pushes);
  const tx2Outputs = [
    {lockingBytecode: prog.tx3.locking, valueSatoshis: ticketSats, token: immTicketToken},
    ...(tx2ChangeOutput ? [tx2ChangeOutput] : []),
  ];
  const tx2Src = tx2Unl.map((_, i) => {
    if (i === 0) return {lockingBytecode: prog.tx2.locking, valueSatoshis: ticketSats, token: mutTicketToken};
    const f = tx2FundOutpoints?.[i - 1];
    return {lockingBytecode: prog.tx2.locking, valueSatoshis: f ? f.valueSatoshis : 20_000n};
  });
  const tx2Obj = {
    version: 2,
    locktime: 0,
    inputs: tx2Unl.map((u, i) => ({
      outpointTransactionHash: i === 0 ? tx1TxidUi : (tx2FundOutpoints?.[i - 1]?.hash ?? new Uint8Array(32).fill(0x40 + i)),
      outpointIndex: i === 0 ? 1 : (tx2FundOutpoints?.[i - 1]?.index ?? i),
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: tx2Outputs,
  };
  const tx2Raw = encodeTransaction(tx2Obj);
  const tx2TxidUi = Uint8Array.from(sha256(sha256(tx2Raw))).reverse(); // UI-order txid expected by libauth outpointTransactionHash!

  // -------------------- TX 3 (8 inputs) --------------------
  const tx3Items = [
    [pubStmtBytes, parsed.proofHead, shared, tx3Aux],                                     // 0: TX3_HEAD + HORNER64 + SHIFT_T
    [prog.tx3.codeCoreBlob, inter.selP],                                                  // 1: CODE_CORE + HORNER32 + W0 + P3_8
    [prog.blobs.p0a, prog.blobs.p0b, parsed.outEvals],                                    // 2: P0a
    [prog.blobs.p1a, prog.blobs.p1b, t1p1L, t2L.subarray(0, T2_A), inter.preOutMe],       // 3: P0b
    [prog.blobs.airK, innerChalBytes, t2L.subarray(T2_A, T2_A + T2_B)],                   // 4: P1a
    [prog.blobs.p3b, t2L.subarray(T2_A + T2_B, T2_A + T2_B + T2_C)],                      // 5: P1b
    [t2Len2, t2SibPad, t2L.subarray(T2_A + T2_B + T2_C, T2_A + T2_B + T2_C + T2_D)],      // 6: TREE-2 (ALL 13 leaves!)
    [t1_1.out48, t1_1.len2, t1_1.sibPad, t2L.subarray(T2_A + T2_B + T2_C + T2_D), inter.preEq37], // 7: TREE-1p1 + HORNER64
  ];
  const tx3Unl = tx3Items.map(pushes);
  const tokOut = tx3SettlementToken ?? tx3Outputs.find((o) => o.token)?.token ?? null;
  const tx3Src = tx3Unl.map((_, i) => {
    if (i === 0) return {lockingBytecode: prog.tx3.locking, valueSatoshis: ticketSats, token: immTicketToken};
    const f = tx3FundOutpoints?.[i - 1];
    return {
      lockingBytecode: prog.tx3.locking,
      valueSatoshis: f ? f.valueSatoshis : (i === 1 ? 1_000_000n : 20_000n),
      ...(i === 1 && tokOut ? {token: tokOut} : {}),
    };
  });
  const tx3Obj = {
    version: 2,
    locktime: 0,
    inputs: tx3Unl.map((u, i) => ({
      outpointTransactionHash: i === 0 ? tx2TxidUi : (tx3FundOutpoints?.[i - 1]?.hash ?? new Uint8Array(32).fill(0x60 + i)),
      outpointIndex: i === 0 ? 0 : (tx3FundOutpoints?.[i - 1]?.index ?? i),
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: tx3Outputs,
  };
  const tx3Raw = encodeTransaction(tx3Obj);
  const tx3TxidUi = Uint8Array.from(sha256(sha256(tx3Raw))).reverse();

  return {
    tx1: {transaction: tx1Obj, sourceOutputs: tx1Src, unl: tx1Unl, items: tx1Items, raw: tx1Raw, txBytes: tx1Raw.length, txidUi: tx1TxidUi},
    tx2: {transaction: tx2Obj, sourceOutputs: tx2Src, unl: tx2Unl, items: tx2Items, raw: tx2Raw, txBytes: tx2Raw.length, txidUi: tx2TxidUi},
    tx3: {transaction: tx3Obj, sourceOutputs: tx3Src, unl: tx3Unl, items: tx3Items, raw: tx3Raw, txBytes: tx3Raw.length, txidUi: tx3TxidUi},
    h1, h2, parsed, partsRes, inter, shared, t0Params, t1Params,
  };
}
