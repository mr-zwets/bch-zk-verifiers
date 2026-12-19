// Complete End-to-End 1-Transaction Consensus-Valid Nonstandard BCH-2026 CashVM Verifier
// for Stage 3 (`REC3-RV32IM-v1`):
//   - Proves & settles REAL compiled RISC-V (`RV32IM`) ELF binaries (`rollup_transfer.elf`, `fibonacci.elf`)
//     at full 128.63-bit conservative `[BCIKS20]` Johnson soundness (`8,192 x 64`, `M0=19`, `N_NEXT=32`,
//     `DEG_ZC=9`, `770` outer AIR constraints) in ONE SINGLE consensus-valid BCH-2026 transaction!
//   - ZERO `TCAT` baton, ZERO genesis TX, ZERO `H_1`/`H_2` cross-tx commitments!
//   - ONE single shared 72 B bare-P2S locking bytecode `R_nonstd` (`<= 201 B`) across ALL 26 inputs.
//   - Zero cross-tx duplication: `code_core_nonstd`, `blob_airK`, `blob_whir`, `PubStmtBytes`,
//     `InnerChalRv32`, `outEvals`, `rZc`, `alphaAir`, `preEq37`, `preOutMe`, `wBlob`, `spBlob`,
//     `eqGkr`, `eq8Blob`, `selP`, and all single-role blobs appear EXACTLY ONCE in the transaction
//     and are read across inputs via `OP_INPUTBYTECODE`.
//   - `0 B` dummy padding, `0 B` malleability (`sizeConstant: true`), every single input `<= 10,000 B`,
//     `opCost < (41 + unlock) * 800`, `hashIters <= floor((41 + unlock) / 2)`.
//   - Under today's BCH-2026 consensus (`MAX_TX_SIZE = 1,000,000 B`), this single transaction is
//     100% consensus-valid; only BCHN's non-consensus `100,000 B` default relay cap (`MAX_STANDARD_TX_SIZE`)
//     prevents default mempool relay.
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, INV_16, W28_INV, W27_INV, W26_INV, W23,
} from './lib/kernels.mjs';
import {
  buildRecCoreOpsDefs, buildCheckInnerChalCanonOps, HFN,
} from './lib/rec_ops.mjs';
import {buildOuterAirKernelDefs} from './lib/outer_air_kernels.mjs';
import {buildOuterAirPartP0a, buildOuterAirPartP0b} from './lib/outer_air_part_p0.mjs';
import {buildOuterAirPartP1a, buildOuterAirPartP1b} from './lib/outer_air_part_p1.mjs';
import {buildOuterAirPartP2a, buildOuterAirPartP2bc} from './lib/outer_air_part_p2.mjs';
import {buildOuterAirPartP3a, buildOuterAirPartP3b} from './lib/outer_air_part_p3.mjs';
import {buildRv32AirBlob, buildRv32LeafBlob} from './lib/rv32im_cashvm.mjs';
import {buildInPubRv32ABlob, buildInPubRv32BBlob, buildPubRowDeriveBlob} from './lib/inpub_rv32.mjs';
import {
  evalOuterAirPartsJS, buildOuterAirPrecompJS, parsePubStmtBytes, INNER_PROD_CFG,
} from './lib/outer_air_ref.mjs';
import {IC_OFF, GKR_R_GROUP_OFF, TAG_ROM, computeInPubRv32JS} from './lib/rv32im_ref.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u32le, u16le, encodeEF, efAdd, efSub, efMul, efSq, efScale, efZero, efOne, normPow3,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, parseRecOuterProof, shardPrunedMultiproof, domainHeader,
  buildEqTableJS,
  OUTER_LOG_ROWS, OUTER_DEG_ZC,
  K0, K1, K2, Q0, Q1, Q2, TREE0_H, TREE1_H, TREE2_H, M1, M2, M_FINAL,
  PUB_STMT_BYTES, INNER_CHAL_BYTES, OUT_EVALS_BYTES, FINAL_POLY_BYTES,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const N_INPUTS = 26;

export const INPUT_LABELS = [
  'HEAD+H64',            // 0
  'CC+W0+SH+P3_8',       // 1
  'P0a',                 // 2
  'ROM1',                // 3
  'INIT',                // 4
  'INPUB_A+P3_1',        // 5
  'TREE-1p0(13)',        // 6
  'ROM0',                // 7
  'P1a',                 // 8
  'P3_4',                // 9
  'TREE-0p0(12)',        // 10
  'P3_6',                // 11
  'P1b',                 // 12
  'RV32_EVAL',           // 13
  'TREE-2(13)',          // 14
  'P2a',                 // 15
  'TREE-0p1(11)',        // 16
  'P3_3+P3_PREP',        // 17
  'P0b',                 // 18
  'PRE_EQ8+T1p1(3)',     // 19
  'P3_2',                // 20
  'PRE_W',               // 21
  'INPUB_B',             // 22
  'P3_7+CHK_IC',         // 23
  'P3_5',                // 24
  'PRE_SP+H32',          // 25
];

// Sharding & mathematical upper-bound pruned Merkle sibling byte targets (H = [23, 23, 22]):
//   H=23: 12 leaves -> max 232 sibs (7,424 B); 11 -> max 214 (6,848 B)
//   H=23: 13 leaves -> max 250 sibs (8,000 B);  3 -> max  64 (2,048 B)
//   H=22: 13 leaves -> max 237 sibs (7,584 B)
export const Q0_SHARDS = [12]; // [0..12), [12..nU0)
export const Q1_SHARDS = [13]; // [0..13), [13..nU1)
export const T0_SIB_PAD_TARGETS = [7424, 6848]; // 232, 214 sibs
export const T1_SIB_PAD_TARGETS = [8000, 2048]; // 250,  64 sibs
export const T2_SIB_PAD_TARGET  = 7584;         // 237 sibs

// Fixed witness / auxiliary sizes (each unique object appears ONCE in the entire transaction!)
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
export const SEL_P_BYTES      = 5 * 24;   // 120 B
export const AUX_OUT_BYTES    = 4 * 24;   // 96 B
export const SHARED_PREF_LEN  = 1368;     // exact prefix before q0Block in shared

// Unified AUX (IN 0 push 3, 1,224 B):
export const AUX_BYTES = 1224;
export const AUX_OFF = {
  P0A: 0, P0B: 24, P1A: 48, P1B: 72,
  P2A: 96, P2B: 120, P2C: 144,
  P3_1: 168, P3_2: 192, P3_3: 216, P3_4: 240, P3_5: 264, P3_6: 288, P3_7: 312, P3_8: 336,
  ROM0: 360,
  PUB_ROW: 504,
  INPUB_A: 768,
  INPUB_B: 864,
  EQ_GKR: 864 + 48, // 912 (inside INPUB_B — single copy!)
  AIR_V: 1080,
  LEAF_V: 1104,
  AUX_OUT: 1128,
};

// Exact 1-push-per-slot leaf array chunk splits (ZERO overcounting, 0 B dummy padding, 0 B malleability!):
//   t1p1 ( 3 * 384 = 1,152 B): 256(IN3) + 320(IN4) + 320(IN5) + 256(IN21) = 1,152 B
//   t0p1 (11 * 256 = 2,816 B): 912(IN6) + 848(IN7) + 1056(IN15) = 2,816 B
//   t0p0 (12 * 256 = 3,072 B): 832(IN8) + 1536(IN10) + 704(IN18) = 3,072 B
//   t1p0 (13 * 384 = 4,992 B): 1152(IN9) + 1472(IN11) + 1344(IN12) + 1024(IN16) = 4,992 B
//   t2   (13 * 384 = 4,992 B): 1344(IN13) + 1472(IN14) + 320(IN17) + 768(IN19) + 512(IN20) + 128(IN22) + 256(IN23) + 192(IN25) = 4,992 B
const T1P1_A = 256,  T1P1_B = 320,  T1P1_C = 320,  T1P1_D = 256;
const T0P1_A = 912,  T0P1_B = 848,  T0P1_C = 1056;
const T0P0_A = 832,  T0P0_B = 1536, T0P0_C = 704;
const T1P0_A = 1152, T1P0_B = 1472, T1P0_C = 1344, T1P0_D = 1024;
const T2_A   = 1344, T2_B   = 1472, T2_C   = 320,  T2_D   = 768, T2_E = 512, T2_G = 128, T2_H = 256, T2_F = 192;

// Disjoint OP_DEFINE IDs (never collide with FN 1..57, AFN 70..97, part blobs 95..125, or inpub -60..-63!)
const LOAD_AIRK_ID = -56;
const LOAD_BLOB_A  = -57;
const LOAD_BLOB_B  = -58;
const LOAD_BLOB_C  = -59;

const HFN_MULE_RAW      = 56;
const HFN_CTX           = 58;
const HFN_LOAD_AIRK     = 59;
const HFN_READ_SHARED   = 60;
const HFN_READ_AUX      = 61;
const HFN_READ_OE       = 62;
const HFN_READ_IC       = 63;
const HFN_READ_PREEQ37  = 64;
const HFN_READ_PREOUTME = 65;
const HFN_GET_INPUB_P3B = 66;
const HFN_LOAD_WHIR     = 67;
const HFN_READ_RZC      = 68;
const HFN_READ_ALPHA    = 69;
const HFN_LOAD_P2BC     = 154;
const HFN_LOAD_P3A      = 155;
const HFN_LOAD_P3B      = 156;
const WHIR_HEAD_ID      = 160;
const WHIR_T01_ID       = 161;
const WHIR_TREE2_ID     = 162;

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

// Reads a variable-length OP_PUSHDATA2 (0x4d, 256..65535 B) push at exact `startOff` in IN 0,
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

// Compute alpha^exp in 17B packed form: Stack [a1_pk] -> [a^exp_pk]
function powConstPkOps(exp) {
  if (exp === 1) return [];
  const bits = exp.toString(2);
  const ops = ['DUP'];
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

// Verify leaf array matches `qSlice` count and any trailing zero-padded leaves are zero!
function trimLeavesCheckZero(leafBytes) {
  return [
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', leafBytes, 'MUL',
    'ROT', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    'SWAP',
  ];
}

// Exact outer WHIR proofHead offsets (IN 0)
export function headOffsets(foldPowIn, queryPowIn) {
  const fpArr = normPow3(foldPowIn);
  const qpArr = normPow3(queryPowIn);
  const fp = (i) => (fpArr[i] > 0 ? 8 : 0);
  const qp = (i) => (qpArr[i] > 0 ? 8 : 0);

  const pubHdr = pushPrefix(PUB_STMT_BYTES);
  const pubOff = pubHdr.length;

  const rt0Len = 32;
  const zcLen = OUTER_LOG_ROWS * OUTER_DEG_ZC * 24;
  const shLen = OUTER_LOG_ROWS * 48 + 24;
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);
  const r1Len = K1 * (48 + fp(1)) + 32 + 24 + qp(1);
  const r2PreLen = K2 * (48 + fp(2));
  const fpLen = FINAL_POLY_BYTES;
  const finLen = M_FINAL * 48 + qp(2);
  const pheadLen = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen + fpLen + finLen;
  const phHdr = pushPrefix(pheadLen);
  const phOff = encLen(PUB_STMT_BYTES) + phHdr.length;
  const shStart = phOff + pheadLen;
  const fpOffInHead = rt0Len + zcLen + shLen + r0Len + r1Len + r2PreLen;
  return {
    pubOff, rt0Len, zcLen, shLen, r0Len, r1Len, r2PreLen, fpLen, finLen,
    pheadLen, phHdr, phOff, shStart, fpOffInHead,
  };
}

// Shared bare-P2S locking bytecode `R_nonstd` (72 B <= 201 B) across ALL 26 inputs
function compileLocking(nInputs, codeCoreBlob) {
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
// BUILD UNIFIED 1-TX PROGRAM (`R_nonstd` + `code_core_nonstd`)
// =========================================================================
// Exact 26-input item placement (every unique item ONCE; every multi-role blob copy executed!):
//   IN  0: HEAD+H32+H64         [pubStmt(180), proofHead(6176), shared(~1631), aux(1224)]
//   IN  1: CC+W0+SH+CHK+P3_8    [code_core_nonstd(~8970), selP(120)]
//   IN  2: P0a                  [p0a(3517), p0b(4108), outEvals(2304)]
//   IN  3: ROM1                 [p1a(1531), p1b(1878), p2a(2412), blob_whir(~3631), t1p1_A(256)]
//   IN  4: INIT                 [p3a#1(7556), inpubA(1799), t1p1_B(320)]
//   IN  5: INPUB_A+P3_1         [airK(3200), ic(5069), preEq37(888), t1p1_C(320)]
//   IN  6: TREE-1p0(13)         [p3b#1(7636/7821), preOutMe(912), t0p1_A(896)]
//   IN  7: ROM0                 [p2bc#1(6411), t1_1.out48(48), t1_1.len2(2), t1_1.sib(2048), t0p1_B(832)]
//   IN  8: P1a                  [wBlob(8448), t0p0_A(832)]
//   IN  9: P3_4                 [t1_0.out48(48), t1_0.len2(2), t1_0.sib(8000), t1p0_A(1152)]
//   IN 10: TREE-0p0(12)         [p3b#2(7636/7821), t0p0_B(1536)]
//   IN 11: P3_6                 [p3b#3(7636/7821), t1p0_B(1472)]
//   IN 12: P1b                  [p3b#4(7636/7821), t1p0_C(1344)]
//   IN 13: RV32_EVAL            [t2.len2(2), t2.sib(7584), t2_A(1344)]
//   IN 14: TREE-2(13)           [p3a#2(7556), t2_B(1344)]
//   IN 15: P2a                  [p3a#3(7556), t0p1_C(1088)]
//   IN 16: TREE-0p1(11)         [p3a#4(7556), t1p0_D(1024)]
//   IN 17: P3_7+P3_PREP         [rv32Air(4181), rv32Leaf(2116), pubRow(712), inpubB(520), t2_C(896)]
//   IN 18: P0b                  [t0_0.out48(48), t0_0.len2(2), t0_0.sib(7424), t0p0_C(704)]
//   IN 19: PRE_EQ8+T1p1(3)      [spBlob(7008), t2_D(704)]
//   IN 20: P3_2                 [t0_1.out48(48), t0_1.len2(2), t0_1.sib(6848), t2_E(512)]
//   IN 21: PRE_W                [p2bc#2(6411), t1p1_D(256)]
//   IN 22: INPUB_B              [p2bc#3(6411), t2_F(192)]
//   IN 23: P3_3                 [p2bc#4(6411)]
//   IN 24: P3_5                 [p2bc#5(6411)]
//   IN 25: PRE_SP               [eq8Blob(6144)]
export function buildNonstdProgram(cfg, {innerCfg = INNER_PROD_CFG} = {}) {
  const coreDefs = buildCoreDefs();
  const recCoreDefs = buildRecCoreOpsDefs();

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

  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const foldPow = normPow3(cfg.foldPow);
  const queryPow = normPow3(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));

  // Shared cross-input read helpers (every unique object appears ONCE in the tx!)
  const readShared   = () => [HFN_READ_SHARED, 'INVOKE'];
  const readAux      = () => [HFN_READ_AUX, 'INVOKE'];
  const readOe       = () => [HFN_READ_OE, 'INVOKE'];
  const readIc       = () => [HFN_READ_IC, 'INVOKE'];
  const readPreEq37  = () => [HFN_READ_PREEQ37, 'INVOKE'];
  const readPreOutMe = () => [HFN_READ_PREOUTME, 'INVOKE'];
  const readRzc      = () => [HFN_READ_RZC, 'INVOKE'];
  const readAlpha    = () => [HFN_READ_ALPHA, 'INVOKE'];
  const readPubStmt  = () => readAt(0, 0, PUB_STMT_BYTES);
  const readSelP     = () => readFromEnd(1, SEL_P_BYTES, 0);
  const readWBlob    = () => readAt(8, 0, W_BLOB_BYTES);
  const readSpBlob   = () => readAt(19, 0, SP_BLOB_BYTES);
  const readEq8Blob  = () => readAt(25, 0, EQ8_BLOB_BYTES);
  const readT0p0Out  = () => readAt(18, 0, 48);
  const readT0p1Out  = () => readAt(20, 0, 48);
  const readT1p0Out  = () => readAt(9, 0, 48);
  const readT1p1Out  = () => readAt(7, encLen(meta.p2bc.len), 48);
  const getInpubP3b  = () => [HFN_GET_INPUB_P3B, 'INVOKE'];

  // Helper bodies defined once in code_core_nonstd:
  const loadAirKBody = asm(
    ...readAt(5, 0, meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
  );
  const readSharedBody   = asm(...readVarPush0(off.shStart, encLen(AUX_BYTES)));
  const readAuxBody      = asm(...readFromEnd(0, AUX_BYTES, 0));
  const readOeBody       = asm(...readFromEnd(2, OUT_EVALS_BYTES, 0));
  const readIcBody       = asm(...readAt(5, encLen(meta.airK.len), INNER_CHAL_BYTES));
  const readPreEq37Body  = asm(...readFromEnd(5, PRE_EQ37_BYTES, encLen(T1P1_C)));
  const readPreOutMeBody = asm(...readFromEnd(6, PRE_OUTME_BYTES, encLen(T0P1_A)));
  const readRzcBody      = asm(0, 'INPUTBYTECODE', off.shStart + 3 + 552, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP');
  const readAlphaBody    = asm(0, 'INPUTBYTECODE', off.shStart + 3 + 1176, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
  const getInpubP3bBody  = asm(
    ...readAux(),
    'DUP', ...sliceOps(AUX_OFF.AIR_V, 48),
    1, 'PICK', ...sliceOps(AUX_OFF.INPUB_B + 192, 24), 'CAT',
    1, 'PICK', ...sliceOps(AUX_OFF.INPUB_A, 72), 'CAT',
    'SWAP', ...sliceOps(AUX_OFF.INPUB_B + 24, 24), 'CAT',
  );

  const loadPinnedFromIn0 = (expectedLen, expectedHash, loadId) => {
    const hdr = pushPrefix(expectedLen);
    return asm(
      'INPUTBYTECODE',
      hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
      expectedLen, 'SPLIT', 'DROP',
      'DUP', 'SHA256', expectedHash, 'EQUALVERIFY',
      loadId, 'DEFINE', loadId, 'INVOKE',
    );
  };
  const loadP2bcBody = loadPinnedFromIn0(meta.p2bc.len, meta.p2bc.hash, LOAD_BLOB_A);
  const loadP3aBody  = loadPinnedFromIn0(meta.p3a.len,  meta.p3a.hash,  LOAD_BLOB_B);
  const loadP3bBody  = loadPinnedFromIn0(meta.p3b.len,  meta.p3b.hash,  LOAD_BLOB_A);
  const loadP2bc = (inIdx) => [inIdx, HFN_LOAD_P2BC, 'INVOKE'];
  const loadP3a  = (inIdx) => [inIdx, HFN_LOAD_P3A,  'INVOKE'];
  const loadP3b  = (inIdx) => [inIdx, HFN_LOAD_P3B,  'INVOKE'];

  // Unified Tree-0 / Tree-1 shard verifier (inside blob_whir at WHIR_T01_ID):
  // Entry: [isT1(7), OUT48(6), leaves(5), len2(4), sibPad(3), sibTarget(2), lo(1), hiBytes(0)] -> []
  const t01Exec = asm(
    'TOALTSTACK', 'TOALTSTACK',
    4, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    'DUP', 'TOALTSTACK', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'FROMALTSTACK', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    ...readShared(),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    5, 'PICK', 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    'ENDIF',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK',
    'DUP', 'IF',
      'NIP', 'OVER', 'SIZE', 'NIP', 'OVER', 'GREATERTHAN', 'IF', 'SPLIT', 'DROP', 'ELSE', 'DROP', 'ENDIF',
      0,
    'ELSE',
      'DROP', 'DUP', 2, 'LSHIFTNUM',
      2, 'PICK', 'SIZE', 'NIP', 'OVER', 'GREATERTHAN', 'IF',
        'ROT', 'SWAP', 'SPLIT', 'NIP', 'SWAP',
      'ELSE',
        'DROP', 'NIP', new Uint8Array(0), 'SWAP',
      'ENDIF',
    'ENDIF',
    'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM',
    6, 'PICK', 'IF', 384, 'ELSE', 256, 'ENDIF', 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    'DUP', 'SIZE', 'NIP', 'IF',
      new Uint8Array(0), 4, 'PICK', 2, 'PICK',
      8, 'PICK', 'IF',
        'BEGIN',
          4, 'SPLIT', 'TOALTSTACK', 'SWAP', 384, 'SPLIT', 'TOALTSTACK',
          'SHA256', 'CAT', 'CAT', 'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
      'ELSE',
        'BEGIN',
          4, 'SPLIT', 'TOALTSTACK', 'SWAP', 256, 'SPLIT', 'TOALTSTACK',
          'SHA256', 'CAT', 'CAT', 'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
      'ENDIF',
      'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      6, 'PICK', 'IF',
        2, 'PICK', ...sliceOps(32, 32),
      'ELSE',
        2, 'PICK', 32, 'SPLIT', 'DROP',
      'ENDIF',
      TREE0_H, 'ROT', 5, 'PICK',
      FN.MERKLE_PRUNED, 'INVOKE',
      2, 'ROLL', 'DROP',
      4, 'PICK', 'IF',
        1, 'PICK', 1344, HFN.GET_PK17, 'INVOKE',
      'ELSE',
        1, 'PICK', 1296, HFN.GET_PK17, 'INVOKE',
      'ENDIF',
      'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'IF',
        'BEGIN', 'TOALTSTACK', 'OVER', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
      'ENDIF', 'DROP',
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      6, 'PICK', 'IF', W27_INV, 'ELSE', W28_INV, 'ENDIF',
      6, FN.MK_POW, 'INVOKE',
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
        13, 'PICK', 'NOT', 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
        9, 'NUM2BIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK',
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
      4, 'PICK', 'IF',
        1, 'PICK', ...sliceOps(312, 240),
      'ELSE',
        1, 'PICK', ...sliceOps(216, 336),
      'ENDIF',
      FN.PREP_EQ2, 'INVOKE',
      'BEGIN',
        'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', 'DEPTH', 26, 'NUMEQUAL', 'IF', M2 / 2, 'ELSE', M1 / 2, 'ENDIF', 'SWAP',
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
      'DEPTH', 5, 'SUB', 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', HFN.PK17_TO_24, 'INVOKE', 4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
      'DROP',
      3, 'PICK', 'IF',
        ...sliceOps(216, 96), 'SWAP',
        new Uint8Array(0), 'SWAP',
        'BEGIN', 'SIZE', 384, 'SUB', 'SPLIT', 'FROMALTSTACK', 'ROT', 'SIZE', 'NOT', 'UNTIL',
        'DROP', 'FROMALTSTACK', 'DROP',
        'FROMALTSTACK', 'FROMALTSTACK',
        INV_16, 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
        'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
        'DEPTH', 3, 'SUB', 'ROLL',
        'BEGIN', 24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
        'BEGIN',
          13, 'ROLL', 13, 'ROLL', FN.FOLD_EXT_K4, 'INVOKE', 'DROP',
          FN.CANON17, 'INVOKE',
          'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
          'DUP', 'TOALTSTACK',
          'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
          'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
          12, 'PICK', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
      'ELSE',
        ...sliceOps(96, 120), 'SWAP',
        new Uint8Array(0), 'SWAP',
        'BEGIN', 'SIZE', 256, 'SUB', 'SPLIT', 'FROMALTSTACK', 'ROT', 'SIZE', 'NOT', 'UNTIL',
        'DROP', 'FROMALTSTACK', 'DROP',
        'FROMALTSTACK', 'FROMALTSTACK',
        INV_32, 'MUL', FN.CANON17, 'INVOKE', 'SWAP',
        'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
        'DEPTH', 3, 'SUB', 'ROLL',
        24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
        24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
        'BEGIN', 24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
        'BEGIN',
          12, 'ROLL', 12, 'ROLL', FN.FOLD_T0_BASE_K5, 'INVOKE',
          FN.CANON17, 'INVOKE',
          'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
          'DUP', 'TOALTSTACK',
          'OVER', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
          'ROT', HFN_MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
          11, 'PICK', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
      'ENDIF',
      'FROMALTSTACK', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
      HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
      'BEGIN', 'DROP', 'DEPTH', 2, 'NUMEQUAL', 'UNTIL',
      24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY',
      'DROP',
    'ELSE',
      'FROMALTSTACK', 'DROP', 'DROP', 'DROP',
      'SIZE', 'NIP', 'NOT', 'VERIFY', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      new Uint8Array(48), 'EQUALVERIFY',
      'DROP',
    'ENDIF',
  );

  // =========================================================================
  // ROLE 0: HEAD + HORNER(32) + HORNER(64) (IN 0)
  // Entry stack: [pubStmt(180), proofHead(6176), shared, aux(1224)]
  // =========================================================================
  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', ...sliceOps(offB, lenB), 'EQUALVERIFY',
  ];
  const verifyNextQ = (qCount, treeH) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << treeH, 3, 'ROLL', 3, 'ROLL',
    FN.SQZ_Q_VERIFY, 'INVOKE',
  ];

  const r0HeadBody = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', AUX_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',

    // 1. PubStmt canon + CTX check (zero TCAT!)
    2, 'PICK', ...buildCheckPubStmtCanonOps(),
    148, 'SPLIT', 'NIP', HFN_CTX, 'INVOKE', 'EQUALVERIFY',

    // 2. Outer WHIR FS: INIT_ST -> pubStmt -> SHA256(ic) -> rt0
    INIT_ST, 3, 'PICK', FN.OBS, 'INVOKE',
    ...readIc(), 'SHA256', FN.OBS, 'INVOKE',
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(3, 0, 32),
    FN.OBS, 'INVOKE',
    'ROT', 'DROP',

    // 3. Outer Deg-9 Zerocheck (13 rounds)
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 1176, 24),
    new Uint8Array(0), OUTER_LOG_ROWS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK',
    off.zcLen, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'TOALTSTACK',
    'SWAP', OUTER_LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,
    FN.SC_DEG9, 'INVOKE',
    'DUP', ...chkSh(7, 552, 312),
    5, 'ROLL', 'DROP',
    4, 'ROLL', ...readOe(), FN.OBS, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    FN.EVAL_EQ, 'INVOKE',

    // 4. Combine ALL 770 outer AIR constraints directly from AUX (ZERO H_1/H_2!)
    4, 'PICK', 1176, HFN.GET_PK17, 'INVOKE',
    ...readAux(),
    'DUP', ...sliceOps(AUX_OFF.P0A, 24), ...pk24To17,
    2, 'PICK', ...powConstPkOps(133), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P0B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P1A, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(41), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P1B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(184), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P2A, 24), ...pk24To17,
    3, 'PICK', ...powConstPkOps(12), 'DUP', 'TOALTSTACK', FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P2B, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'FROMALTSTACK', FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P2C, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE',
    2, 'PICK', ...powConstPkOps(297), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P3_1, 24), ...pk24To17,
    3, 'PICK', ...powConstPkOps(49), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_2, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'PICK', ...powConstPkOps(34), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_3, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'PICK', ...powConstPkOps(9), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_4, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'PICK', ...powConstPkOps(43), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_5, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'PICK', ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_6, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'PICK', ...powConstPkOps(21), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_7, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    3, 'ROLL', ...powConstPkOps(33), FN.MULE_PK, 'INVOKE',
    'ROT', ...sliceOps(AUX_OFF.P3_8, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',

    // 5. Outer Deg-2 Shift Sumcheck (13 rounds)
    'FROMALTSTACK', 'FROMALTSTACK',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT, AUX_OUT_BYTES),
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    3, 'ROLL', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK',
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

    // 7. WHIR ROUND 0 (K0=5, Q0=23, H=23)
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
    ...readT0p0Out(), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readT0p1Out(), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 8. WHIR ROUND 1 (K1=4, Q1=16, H=23)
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
    ...readT1p0Out(), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readT1p1Out(), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 9. WHIR ROUND 2 (K2=4, Q2=13, H=22) + a_final(1536) + Final 6-rd SC + Terminal Check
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

    // 10. SIGMA_COL (HORNER(64)) right here on IN 0! (SIGMA_NEXT runs on IN 25!)
    // Stack currently: [shared]
    ...readOe(), 1536, 'SPLIT', 'DROP',
    'SWAP', ...sliceOps(1224, 24), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 72, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  const r0Head = asm(HFN_LOAD_WHIR, 'INVOKE', WHIR_HEAD_ID, 'INVOKE');

  // =========================================================================
  // ROLE 1: CODE_CORE + W0/EQ/FINAL_MLE + SHIFT_T + P3_8 (IN 1)
  // Entry stack: [code_core_nonstd, selP(120)]
  // =========================================================================
  const r1CodeCore = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', SEL_P_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DROP',
    ...readShared(),
    // (a) T_VAL (EVAL_SHIFT_T_13)
    'DUP', ...sliceOps(552, 312),
    1, 'PICK', ...sliceOps(864, 312),
    FN.EVAL_SHIFT_T_13, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 48, 24), 'EQUALVERIFY',
    // (b) wFinalV * finalVal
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
    2, 'PICK', 1296, HFN.GET_PK17, 'INVOKE', FN.MULE_PK, 'INVOKE', 'ADD',
    ...readT0p0Out(), 24, 'SPLIT', 'NIP', ...pk24To17, 'ADD',
    ...readT0p1Out(), 24, 'SPLIT', 'NIP', ...pk24To17, 'ADD',
    'OVER', ...sliceOps(1320, 24),
    2, 'PICK', ...sliceOps(312, 240),
    HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17,
    2, 'PICK', 1344, HFN.GET_PK17, 'INVOKE', FN.MULE_PK, 'INVOKE', 'ADD',
    ...readT1p0Out(), 24, 'SPLIT', 'NIP', ...pk24To17, 'ADD',
    ...readT1p1Out(), 24, 'SPLIT', 'NIP', ...pk24To17, 'ADD',
    FN.CANON17, 'INVOKE',
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', FINAL_POLY_BYTES, 'SPLIT', 'DROP',
    2, 'PICK', ...sliceOps(408, 144),
    FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17,
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT, 24), 'EQUALVERIFY',
    'DROP',
    // (c) P3_8 (entry 125 in blob_p3b#1 on IN 6)
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3b(6),
    ...readOe(), ...readPreEq37(), ...readIc(), ...readAlpha(),
    125, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_8, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 2: P0a (IN 2)
  // Entry stack: [blob_p0a(3517), blob_p0b(4108), outEvals(2304)]
  // =========================================================================
  const r2P0a = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'SIZE', meta.p0b.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.p0a.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',
    'FROMALTSTACK', ...readRzc(), ...readAlpha(),
    98, 'INVOKE',
    120, 'SPLIT',
    ...readAux(), ...sliceOps(AUX_OFF.P0A, 24), 'EQUALVERIFY',
    ...readSelP(), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 3: ROM1 (IN 3)
  // Entry stack: [blob_p1a(1531), blob_p1b(1878), blob_p2a(2412), blob_whir(~3631), t1p1_A(256)]
  // =========================================================================
  const r3Rom1 = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T1P1_A, 'NUMEQUALVERIFY', 'DROP',
    'DROP', // blob_whir length checked when hashed in HFN_LOAD_WHIR (size checked below!)
    'SIZE', meta.p2a.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1b.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP2bc(7),
    ...readOe(), ...readPreOutMe(), ...readIc(),
    ...readWBlob(), ...readSpBlob(), ...readAlpha(),
    ...readAux(), ...sliceOps(AUX_OFF.ROM0, ROM0_BYTES), 1,
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P2B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 4: INIT (IN 4)
  // Entry stack: [blob_p3a#1(7556), blob_inpubA(1799), t1p1_B(320)]
  // =========================================================================
  const r4Init = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T1P1_B, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubA.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP2bc(7),
    ...readOe(), ...readPreOutMe(), ...readWBlob(), ...readSpBlob(), ...readAlpha(),
    99, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P2C, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 5: INPUB_A + P3_1 (IN 5)
  // Entry stack: [blob_airK(3200), innerChal(5069), preEq37(888), t1p1_C(320)]
  // =========================================================================
  const r5InpubAP3_1 = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T1P1_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', PRE_EQ37_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
    ...loadPinnedBlob(readAt(4, encLen(meta.p3a.len), meta.inpubA.len), meta.inpubA.hash, LOAD_BLOB_A),
    'FROMALTSTACK',
    -62, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.INPUB_A, INPUB_A_BYTES), 'EQUALVERIFY',
    ...loadP3a(4),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readAlpha(),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_1, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 6: TREE-1p0 (13 leaves, IN 6)
  // Entry stack: [blob_p3b#1(7636/7821), preOutMe(912), t0p1_A(896)]
  // =========================================================================
  const r6Tree1p0 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0P1_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', PRE_OUTME_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_WHIR, 'INVOKE',
    1,
    ...readAt(9, 0, 48),
    ...readFromEnd(9, T1P0_A, 0),
    ...readFromEnd(11, T1P0_B, 0), 'CAT',
    ...readFromEnd(12, T1P0_C, 0), 'CAT',
    ...readFromEnd(16, T1P0_D, 0), 'CAT',
    ...readAt(9, encLen(48), 2),
    ...readAt(9, encLen(48) + encLen(2), T1_SIB_PAD_TARGETS[0]),
    T1_SIB_PAD_TARGETS[0], 0, Q1_SHARDS[0] * 4,
    WHIR_T01_ID, 'INVOKE',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 7: ROM0 (IN 7)
  // Entry stack: [blob_p2bc#1(6411), t1_1.out48(48), t1_1.len2(2), t1_1.sibPad(2048), t0p1_B(832)]
  // =========================================================================
  const r7Rom0 = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T0P1_B, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T1_SIB_PAD_TARGETS[1], 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 48, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP2bc(23),
    ...readOe(), ...readPreOutMe(), ...readIc(), ...readWBlob(), ...readSpBlob(),
    ...readAlpha(), new Uint8Array(0), 0,
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.ROM0, ROM0_BYTES), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 8: P1a (IN 8)
  // Entry stack: [wBlob(8448), t0p0_A(832)]
  // =========================================================================
  const r8P1a = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T0P0_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', W_BLOB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(3, 0, meta.p1a.len), meta.p1a.hash),
    ...readOe(), ...readPreOutMe(), ...readRzc(), ...readIc(), ...readAlpha(),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P1A, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 9: P3_4 (IN 9)
  // Entry stack: [t1_0.out48(48), t1_0.len2(2), t1_0.sibPad(8000), t1p0_A(1152)]
  // =========================================================================
  const r9P3_4 = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T1P0_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T1_SIB_PAD_TARGETS[0], 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 48, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3a(16),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(), ...readAlpha(),
    121, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_4, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 10: TREE-0p0 (12 leaves, IN 10)
  // Entry stack: [blob_p3b#2(7636/7821), t0p0_B(1536)]
  // =========================================================================
  const r10Tree0p0 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', T0P0_B, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'SIZE', meta.p3b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_WHIR, 'INVOKE',
    0,
    ...readAt(18, 0, 48),
    ...readFromEnd(8, T0P0_A, 0),
    'FROMALTSTACK', 'CAT',
    ...readFromEnd(18, T0P0_C, 0), 'CAT',
    ...readAt(18, encLen(48), 2),
    ...readAt(18, encLen(48) + encLen(2), T0_SIB_PAD_TARGETS[0]),
    T0_SIB_PAD_TARGETS[0], 0, Q0_SHARDS[0] * 4,
    WHIR_T01_ID, 'INVOKE',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 11: P3_6 (IN 11)
  // Entry stack: [blob_p3b#3(7636/7821), t1p0_B(1472)]
  // =========================================================================
  const r11P3_6 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T1P0_B, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3b(11),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(),
    ...getInpubP3b(), ...readAlpha(),
    123, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_6, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 12: P1b (IN 12)
  // Entry stack: [blob_p3b#4(7636/7821), t1p0_C(1344)]
  // =========================================================================
  const r12P1b = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T1P0_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3b.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(3, encLen(meta.p1a.len), meta.p1b.len), meta.p1b.hash),
    ...readOe(), ...readPreOutMe(), ...readRzc(), ...readIc(), ...readAlpha(),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P1B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 13: RV32_EVAL (IN 13)
  // Entry stack: [t2.len2(2), t2.sibPad(7584), t2_A(1344)]
  // Reads rv32Air, rv32Leaf, pubRow from IN 17!
  // =========================================================================
  const r13Rv32Eval = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T2_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T2_SIB_PAD_TARGET, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    ...loadPinnedBlob(readAt(17, encLen(meta.rv32Air.len) + encLen(meta.rv32Leaf.len), meta.pubRow.len), meta.pubRow.hash, LOAD_BLOB_C),
    ...readIc(), 'DUP', 'TOALTSTACK',
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216), 'SWAP',
    'DUP', ...sliceOps(IC_OFF.GAMMA_LU, 24), 'SWAP',
    ...sliceOps(IC_OFF.PUB_ELF, 144),
    ...readPubStmt(),
    -63, 'INVOKE',
    'DUP', ...readAux(), ...sliceOps(AUX_OFF.PUB_ROW, PUB_ROW_BYTES), 'EQUALVERIFY',
    'TOALTSTACK',
    ...loadPinnedBlob(readAt(17, 0, meta.rv32Air.len), meta.rv32Air.hash, LOAD_BLOB_A),
    ...loadPinnedBlob(readAt(17, encLen(meta.rv32Air.len), meta.rv32Leaf.len), meta.rv32Leaf.hash, LOAD_BLOB_B),
    'FROMALTSTACK', 'FROMALTSTACK',
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'PICK',
    ...readPubStmt(), 40, 'SPLIT', 'NIP', 4, 'SPLIT', 4, 'SPLIT', 'DROP',
    'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    6, 'PICK', ...sliceOps(IC_OFF.ALPHA_AIR, 24),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AIR_V, 24), 'EQUALVERIFY',
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'ROLL',
    4, 'PICK', ...sliceOps(IC_OFF.GAMMA_LU, 24),
    5, 'PICK', ...sliceOps(IC_OFF.BETA_LU, 24),
    6, 'PICK', ...sliceOps(IC_OFF.GKR_R + GKR_R_GROUP_OFF * 24, 96),
    7, 'ROLL', ...sliceOps(IC_OFF.LAMBDA_LU, 24),
    99, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.LEAF_V, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 14: TREE-2 (13 leaves, 1 single shard, IN 14)
  // Entry stack: [blob_p3a#2(7556), t2_B(1344)]
  // =========================================================================
  const r14Tree2Body = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', T2_B, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'SIZE', meta.p3a.len, 'NUMEQUALVERIFY', 'DROP',
    ...readAt(13, 0, 2),
    ...readAt(13, encLen(2), T2_SIB_PAD_TARGET),
    ...unpackSibsPadded([T2_SIB_PAD_TARGET]),
    ...readFromEnd(13, T2_A, 0),
    'FROMALTSTACK', 'CAT',
    ...readFromEnd(17, T2_C, 0), 'CAT',
    ...readFromEnd(19, T2_D, 0), 'CAT',
    ...readFromEnd(20, T2_E, 0), 'CAT',
    ...readFromEnd(22, T2_G, 0), 'CAT',
    ...readFromEnd(23, T2_H, 0), 'CAT',
    ...readFromEnd(25, T2_F, 0), 'CAT',
    ...readShared(), 'DUP', 'TOALTSTACK',
    SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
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
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK',
    64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    TREE2_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    'FROMALTSTACK', 312, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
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
    'DROP', 'NIP',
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
  const r14Tree2 = asm(HFN_LOAD_WHIR, 'INVOKE', WHIR_TREE2_ID, 'INVOKE');

  // =========================================================================
  // ROLE 15: P2a (IN 15)
  // Entry stack: [blob_p3a#3(7556), t0p1_C(1088)]
  // =========================================================================
  const r15P2a = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T0P1_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(3, encLen(meta.p1a.len) + encLen(meta.p1b.len), meta.p2a.len), meta.p2a.hash),
    ...readOe(), ...readPreOutMe(), ...readRzc(), ...readIc(), ...readPubStmt(), ...readAlpha(),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P2A, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 16: TREE-0p1 (11 leaves, IN 16)
  // Entry stack: [blob_p3a#4(7556), t1p0_D(1024)]
  // =========================================================================
  const r16Tree0p1 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T1P0_D, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p3a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_WHIR, 'INVOKE',
    0,
    ...readAt(20, 0, 48),
    ...readFromEnd(6, T0P1_A, 0),
    ...readFromEnd(7, T0P1_B, 0), 'CAT',
    ...readFromEnd(15, T0P1_C, 0), 'CAT',
    ...readAt(20, encLen(48), 2),
    ...readAt(20, encLen(48) + encLen(2), T0_SIB_PAD_TARGETS[1]),
    T0_SIB_PAD_TARGETS[1], Q0_SHARDS[0], 0,
    WHIR_T01_ID, 'INVOKE',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 17: P3_3 + P3_PREP (both in blob_p3a#3 on IN 15 — ZERO ID collision!) (IN 17)
  // Entry stack: [rv32Air(4181), rv32Leaf(2116), pubRow(712), inpubB(520), t2_C(1024)]
  // =========================================================================
  const r17P3_3Prep = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T2_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubB.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.pubRow.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.rv32Leaf.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.rv32Air.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3a(15),
    // (a) P3_PREP (entry 120): verifies preEq37 (IN 5) & preOutMe (IN 6) and keeps them on stack!
    ...readOe(), 'DUP', 'TOALTSTACK',
    ...readRzc(),
    120, 'INVOKE',
    'DUP', ...readPreOutMe(), 'EQUALVERIFY', 'TOALTSTACK',     // alt: [oe, preOutMe]
    'DUP', ...readPreEq37(), 'EQUALVERIFY', 'TOALTSTACK',      // alt: [oe, preOutMe, preEq37]
    // (b) P3_3 (entry 100 in the EXACT SAME blob_p3a!)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',            // [preEq37(2), preOutMe(1), oe(0)]
    'ROT', 'ROT',                                              // [oe(2), preEq37(1), preOutMe(0)]
    ...readIc(), ...readAlpha(),
    100, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_3, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 18: P0b (IN 18)
  // Entry stack: [t0_0.out48(48), t0_0.len2(2), t0_0.sibPad(7424), t0p0_C(704)]
  // =========================================================================
  const r18P0b = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0P0_C, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0_SIB_PAD_TARGETS[0], 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 48, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(2, encLen(meta.p0a.len), meta.p0b.len), meta.p0b.hash),
    ...readOe(), ...readPreOutMe(), ...readSelP(), ...readAlpha(),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P0B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 19: PRE_EQ8 + TREE-1p1(3) (IN 19)
  // Entry stack: [spBlob(7008), t2_D(704)]
  // =========================================================================
  const r19PreEq8T1p1 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T2_D, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', SP_BLOB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    ...loadP2bc(22),
    HFN_LOAD_AIRK, 'INVOKE',
    ...readRzc(), ...readEq8Blob(),
    102, 'INVOKE', 'VERIFY',
    HFN_LOAD_WHIR, 'INVOKE',
    1,
    ...readAt(7, encLen(meta.p2bc.len), 48),
    ...readFromEnd(3, T1P1_A, 0),
    ...readFromEnd(4, T1P1_B, 0), 'CAT',
    ...readFromEnd(5, T1P1_C, 0), 'CAT',
    ...readFromEnd(21, T1P1_D, 0), 'CAT',
    ...readAt(7, encLen(meta.p2bc.len) + encLen(48), 2),
    ...readAt(7, encLen(meta.p2bc.len) + encLen(48) + encLen(2), T1_SIB_PAD_TARGETS[1]),
    T1_SIB_PAD_TARGETS[1], Q1_SHARDS[0], 0,
    WHIR_T01_ID, 'INVOKE',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 20: P3_2 (IN 20)
  // Entry stack: [t0_1.out48(48), t0_1.len2(2), t0_1.sibPad(6848), t2_E(512)]
  // =========================================================================
  const r20P3_2 = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T2_E, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0_SIB_PAD_TARGETS[1], 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 48, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3a(14),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(), ...readPubStmt(), ...readAlpha(),
    99, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_2, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 21: PRE_W (IN 21)
  // Entry stack: [blob_p2bc#2(6411), t1p1_D(256)]
  // =========================================================================
  const r21PreW = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T1P1_D, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    ...loadP2bc(21),
    HFN_LOAD_AIRK, 'INVOKE',
    ...readIc(), ...readWBlob(),
    100, 'INVOKE', 'VERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 22: INPUB_B (IN 22)
  // Entry stack: [blob_p2bc#3(6411), t2_G(128)]
  // =========================================================================
  const r22InpubB = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T2_G, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    ...loadPinnedBlob(readFromEnd(17, meta.inpubB.len, encLen(T2_C)), meta.inpubB.hash),
    ...readIc(),
    ...readAux(), ...sliceOps(AUX_OFF.INPUB_A + 72, 24),
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.INPUB_B, INPUB_B_BYTES), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 23: P3_7 + CHK_IC (IN 23)
  // Entry stack: [blob_p2bc#4(6411), t2_H(128)]
  // =========================================================================
  const r23P3_7ChkIc = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T2_H, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3b(12),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(),
    ...readIc(), ...buildCheckInnerChalCanonOps(),
    ...getInpubP3b(), ...readAlpha(),
    124, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_7, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 24: P3_5 (IN 24)
  // Entry stack: [blob_p2bc#5(6411)]
  // =========================================================================
  const r24P3_5 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'SIZE', meta.p2bc.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP3b(10),
    ...readOe(), ...readPreEq37(), ...readPreOutMe(), ...readIc(),
    ...readAux(), ...sliceOps(AUX_OFF.EQ_GKR, EQ_GKR_BYTES),
    ...readAlpha(),
    122, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_5, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 25: PRE_SP + SIGMA_NEXT (HORNER(32)) (IN 25)
  // Entry stack: [eq8Blob(6144), t2_F(192)]
  // =========================================================================
  const r25PreSpH32 = asm(
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'SIZE', T2_F, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', EQ8_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP2bc(24),
    ...readRzc(), 'FROMALTSTACK', ...readSpBlob(),
    101, 'INVOKE', 'VERIFY',
    // SIGMA_NEXT (HORNER(32))
    ...readOe(), 1536, 'SPLIT', 'NIP',
    0, 'INPUTBYTECODE', off.shStart + 3 + 1200, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 24, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // Assemble pinned `blob_whir` (1 single copy on IN 3, SHA-256 pinned in code_core_nonstd!)
  const blobWhir = Uint8Array.from([
    ...asm(r0HeadBody, WHIR_HEAD_ID, 'DEFINE'),
    ...asm(t01Exec, WHIR_T01_ID, 'DEFINE'),
    ...asm(r14Tree2Body, WHIR_TREE2_ID, 'DEFINE'),
  ]);
  blobs.whir = blobWhir;
  meta.whir = {len: blobWhir.length, hash: sha256(blobWhir)};

  const loadWhirBody = asm(
    ...readFromEnd(3, meta.whir.len, encLen(T1P1_A)),
    'DUP', 'SHA256', meta.whir.hash, 'EQUALVERIFY',
    LOAD_BLOB_C, 'DEFINE', LOAD_BLOB_C, 'INVOKE',
  );

  // Patch r3Rom1 to strictly verify exact blob_whir length too (0 B malleability!)
  const r3Rom1Strict = asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T1P1_A, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.whir.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p2a.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1b.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.p1a.len, 'NUMEQUALVERIFY', 'DROP',
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadP2bc(7),
    ...readOe(), ...readPreOutMe(), ...readIc(),
    ...readWBlob(), ...readSpBlob(), ...readAlpha(),
    ...readAux(), ...sliceOps(AUX_OFF.ROM0, ROM0_BYTES), 1,
    98, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P2B, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  const roleBodies = [
    r0Head, r1CodeCore, r2P0a, r3Rom1Strict, r4Init, r5InpubAP3_1, r6Tree1p0, r7Rom0,
    r8P1a, r9P3_4, r10Tree0p0, r11P3_6, r12P1b, r13Rv32Eval, r14Tree2, r15P2a,
    r16Tree0p1, r17P3_3Prep, r18P0b, r19PreEq8T1p1, r20P3_2, r21PreW, r22InpubB, r23P3_7ChkIc,
    r24P3_5, r25PreSpH32,
  ];
  if (roleBodies.length !== N_INPUTS) throw new Error(`role count mismatch`);

  const dispatch = asm('INPUTINDEX', 128, 'ADD', 'INVOKE');

  const rawCodeCore = Uint8Array.from([
    ...coreDefs,
    ...recCoreDefs,
    ...asm(ctxCode(), HFN_CTX, 'DEFINE'),
    ...asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    ...asm(readSharedBody, HFN_READ_SHARED, 'DEFINE'),
    ...asm(readAuxBody, HFN_READ_AUX, 'DEFINE'),
    ...asm(readOeBody, HFN_READ_OE, 'DEFINE'),
    ...asm(readIcBody, HFN_READ_IC, 'DEFINE'),
    ...asm(readPreEq37Body, HFN_READ_PREEQ37, 'DEFINE'),
    ...asm(readPreOutMeBody, HFN_READ_PREOUTME, 'DEFINE'),
    ...asm(getInpubP3bBody, HFN_GET_INPUB_P3B, 'DEFINE'),
    ...asm(loadWhirBody, HFN_LOAD_WHIR, 'DEFINE'),
    ...asm(readRzcBody, HFN_READ_RZC, 'DEFINE'),
    ...asm(readAlphaBody, HFN_READ_ALPHA, 'DEFINE'),
    ...asm(loadP2bcBody, HFN_LOAD_P2BC, 'DEFINE'),
    ...asm(loadP3aBody, HFN_LOAD_P3A, 'DEFINE'),
    ...asm(loadP3bBody, HFN_LOAD_P3B, 'DEFINE'),
    ...roleBodies.flatMap((body, i) => [...asm(body, 128 + i, 'DEFINE')]),
    ...dispatch,
  ]);

  let codeCoreBlob = rawCodeCore;
  if (rawCodeCore.length > 9450) {
    const pinnedIds = new Set([
      ...Array.from({length: 165}, (_, i) => i),
      -1,
      ...Array.from({length: 72}, (_, i) => -56 - i),
    ]);
    const frozenOrigIds = new Set([
      FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_F, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
      FN.COLSK, FN.PAIRK, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG9,
      FN.SQZ_Q_VERIFY, FN.P_PK, FN.POW6, FN.FOLD_T0_BASE_K5, FN.FOLD_EXT_K4, FN.PREP_EQ2, FN.EQ2_STEP,
      FN.EVAL_EQ_POW_BASE, FN.PACK_FP, FN.FINAL_EVAL, FN.QUAD_STEP,
      HFN.UNPF_FAST, HFN.PK17_TO_24, HFN_MULE_RAW, HFN.SUB_PK, HFN.ADD_PK, HFN.ONE_M_PK, HFN.GET_PK17,
      HFN.UNP_PK_CANON, HFN.UNP_FWD_PK, HFN.HORNER_BLOB_CANON,
    ]);
    codeCoreBlob = compactProgram(rawCodeCore, {pinnedIds, frozenOrigIds, maxOutlines: 24, minSave: 6, skipLoops: true}).bytecode;
  }
  if (codeCoreBlob.length > 9500) {
    throw new Error(`code_core_nonstd (${codeCoreBlob.length} B) exceeds 9,500 B budget!`);
  }
  const {locking, h0} = compileLocking(N_INPUTS, codeCoreBlob);
  return {
    cfg, innerCfg, blobs, meta, locking, codeCoreBlob, rawCodeCoreLen: rawCodeCore.length, h0, off, nInputs: N_INPUTS,
  };
}

// =========================================================================
// WITNESS HELPERS & SINGLE-TX BUILDER
// =========================================================================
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
 * Build the complete 1-transaction consensus-valid nonstandard BCH-2026 settlement
 * for a REAL compiled RISC-V (`RV32IM`) proof!
 */
export function buildNonstdSpendTx(prog, proofBytes, pubStmtBytes, innerChalBytes, outputs, {
  fundOutpoints = null,
  settlementToken = null,
} = {}) {
  const {cfg, innerCfg} = prog;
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

  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));
  const q0Block = Buffer.concat([Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0]);
  const q1Block = Buffer.concat([Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1]);
  const q2Block = Buffer.concat([Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u32le), pos2]);

  const shared = Uint8Array.from(Buffer.concat([
    parsed.rt0, parsed.rt1, parsed.rt2,
    encodeEFs(parsed.zFull), encodeEFs(parsed.rZc), encodeEFs(parsed.rSh),
    encodeEF(parsed.alphaAir), encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol), encodeEF(parsed.eta),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    q0Block, q1Block, q2Block,
  ]));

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
  const t1_0 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, 0, Q1_SHARDS[0], T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, Q1_SHARDS[0], parsed.q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const t2AllPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
  const t2Dfs = shardPrunedMultiproof(TREE2_H, t2AllPairs, parsed.sib2, parsed.q2Unique);
  const t2LeavesAll = Buffer.concat(parsed.t2Leaves.map((l) => l.raw));
  const [t2Len2, t2SibPad] = padSibs(Buffer.concat(t2Dfs.subSibs), T2_SIB_PAD_TARGET);

  const t0p0L = padExact(t0_0.leaves, T0P0_A + T0P0_B + T0P0_C);
  const t0p1L = padExact(t0_1.leaves, T0P1_A + T0P1_B + T0P1_C);
  const t1p0L = padExact(t1_0.leaves, T1P0_A + T1P0_B + T1P0_C + T1P0_D);
  const t1p1L = padExact(t1_1.leaves, T1P1_A + T1P1_B + T1P1_C + T1P1_D);
  const t2L   = padExact(t2LeavesAll, T2_A + T2_B + T2_C + T2_D + T2_E + T2_G + T2_H + T2_F);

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

  const finalVal = evalFinalMleJS(parsed.fpoly, parsed.alphaFin);
  const auxOut96 = Buffer.concat([
    encodeEF(efMul(finalVal, parsed.wFinalV)),
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.tVal),
    encodeEF(parsed.sigmaCol),
  ]);

  const aux = Uint8Array.from(Buffer.concat([
    encodeEF(pt.p0a), encodeEF(pt.p0b), encodeEF(pt.p1a), encodeEF(pt.p1b),
    encodeEF(pt.p2a), encodeEF(pt.p2b), encodeEF(pt.p2c),
    encodeEF(p3_1), encodeEF(p3_2), encodeEF(p3_3), encodeEF(p3_4),
    encodeEF(p3_5), encodeEF(p3_6), encodeEF(p3_7), encodeEF(p3_8),
    inter.rom0, pubRowB, inpubAB, inpubBB,
    encodeEF(ip.airVPub), encodeEF(ip.leafVPub), auxOut96,
  ]));
  if (aux.length !== AUX_BYTES) throw new Error(`AUX length ${aux.length} !== ${AUX_BYTES}`);

  const s = (buf, offB, lenB) => buf.subarray(offB, offB + lenB);
  const items = [
    [pubStmtBytes, parsed.proofHead, shared, aux],                                                                // 0: HEAD+H32+H64
    [prog.codeCoreBlob, inter.selP],                                                                              // 1: CC+W0+SH+CHK+P3_8
    [prog.blobs.p0a, prog.blobs.p0b, parsed.outEvals],                                                            // 2: P0a
    [prog.blobs.p1a, prog.blobs.p1b, prog.blobs.p2a, prog.blobs.whir, s(t1p1L, 0, T1P1_A)],                       // 3: ROM1
    [prog.blobs.p3a, prog.blobs.inpubA, s(t1p1L, T1P1_A, T1P1_B)],                                                // 4: INIT
    [prog.blobs.airK, innerChalBytes, inter.preEq37, s(t1p1L, T1P1_A + T1P1_B, T1P1_C)],                          // 5: INPUB_A+P3_1
    [prog.blobs.p3b, inter.preOutMe, s(t0p1L, 0, T0P1_A)],                                                        // 6: TREE-1p0(13)
    [prog.blobs.p2bc, t1_1.out48, t1_1.len2, t1_1.sibPad, s(t0p1L, T0P1_A, T0P1_B)],                              // 7: ROM0
    [inter.wBlob, s(t0p0L, 0, T0P0_A)],                                                                           // 8: P1a
    [t1_0.out48, t1_0.len2, t1_0.sibPad, s(t1p0L, 0, T1P0_A)],                                                    // 9: P3_4
    [prog.blobs.p3b, s(t0p0L, T0P0_A, T0P0_B)],                                                                   // 10: TREE-0p0(12)
    [prog.blobs.p3b, s(t1p0L, T1P0_A, T1P0_B)],                                                                   // 11: P3_6
    [prog.blobs.p3b, s(t1p0L, T1P0_A + T1P0_B, T1P0_C)],                                                          // 12: P1b
    [t2Len2, t2SibPad, s(t2L, 0, T2_A)],                                                                          // 13: RV32_EVAL
    [prog.blobs.p3a, s(t2L, T2_A, T2_B)],                                                                         // 14: TREE-2(13)
    [prog.blobs.p3a, s(t0p1L, T0P1_A + T0P1_B, T0P1_C)],                                                          // 15: P2a
    [prog.blobs.p3a, s(t1p0L, T1P0_A + T1P0_B + T1P0_C, T1P0_D)],                                                 // 16: TREE-0p1(11)
    [prog.blobs.rv32Air, prog.blobs.rv32Leaf, prog.blobs.pubRow, prog.blobs.inpubB, s(t2L, T2_A + T2_B, T2_C)],   // 17: P3_7+P3_PREP
    [t0_0.out48, t0_0.len2, t0_0.sibPad, s(t0p0L, T0P0_A + T0P0_B, T0P0_C)],                                      // 18: P0b
    [inter.spBlob, s(t2L, T2_A + T2_B + T2_C, T2_D)],                                                             // 19: PRE_EQ8+T1p1(3)
    [t0_1.out48, t0_1.len2, t0_1.sibPad, s(t2L, T2_A + T2_B + T2_C + T2_D, T2_E)],                                // 20: P3_2
    [prog.blobs.p2bc, s(t1p1L, T1P1_A + T1P1_B + T1P1_C, T1P1_D)],                                                // 21: PRE_W
    [prog.blobs.p2bc, s(t2L, T2_A + T2_B + T2_C + T2_D + T2_E, T2_G)],                                            // 22: INPUB_B
    [prog.blobs.p2bc, s(t2L, T2_A + T2_B + T2_C + T2_D + T2_E + T2_G, T2_H)],                                     // 23: P3_7+CHK_IC
    [prog.blobs.p2bc],                                                                                            // 24: P3_5
    [inter.eq8Blob, s(t2L, T2_A + T2_B + T2_C + T2_D + T2_E + T2_G + T2_H, T2_F)],                                // 25: PRE_SP+H32
  ];
  const unl = items.map(pushes);
  const tokOut = settlementToken ?? outputs.find((o) => o.token)?.token ?? null;
  const sourceOutputs = unl.map((_, i) => {
    const f = fundOutpoints?.[i];
    return {
      lockingBytecode: prog.locking,
      valueSatoshis: f ? f.valueSatoshis : (i === 0 ? 1_000_000n : 20_000n),
      ...(i === 0 && tokOut ? {token: tokOut} : {}),
    };
  });
  const transaction = {
    version: 2,
    locktime: 0,
    inputs: unl.map((u, i) => ({
      outpointTransactionHash: fundOutpoints?.[i]?.hash ?? new Uint8Array(32).fill(0x20 + i),
      outpointIndex: fundOutpoints?.[i]?.index ?? i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs,
  };
  const raw = encodeTransaction(transaction);
  const txidUi = Uint8Array.from(sha256(sha256(raw))).reverse();

  return {
    transaction, sourceOutputs, unl, items, raw, txBytes: raw.length, txidUi,
    parsed, partsRes, inter, shared, aux,
  };
}
