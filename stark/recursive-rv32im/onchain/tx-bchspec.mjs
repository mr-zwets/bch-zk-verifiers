// Complete End-to-End 1-Transaction `bch-spec` (`100 KB` Per-Input Script Limit) CashVM Verifier
// for Stage 3 (`REC3-RV32IM-v1`):
//   - Proves & settles REAL compiled RISC-V (`RV32IM`) ELF binaries natively on Bitcoin Cash (`bch-spec`)
//     in ONE SINGLE TRANSACTION (no `TCAT` baton, no cross-tx handoffs, no hash cycle):
//       - ONE shared `70 B` bare-P2S locking bytecode `R_bchspec` (`<= 201 B`) across all inputs
//       - `N_INPUTS = 7` inputs, EACH unlocking script `<= 40 KB << 100,000 B`, total tx `~146 KB << 1 MB`
//       - Every code blob, proof section, and intermediate table appears EXACTLY ONCE (zero duplication!)
//       - Unsharded `TREE-0` (23 leaves), `TREE-1` (16 leaves), `TREE-2` (13 leaves)
//       - `0 B` dummy padding, `0 B` malleability (`sizeConstant: true`)
//       - CashTokens NFT+FT `CTX` output binding (`ctxOf(outputs) == PubStmtBytes[148..180]`)
//   - Frozen 128.63-bit conservative `[BCIKS20]` Johnson prover (`8,192 x 64`, `M0=19`, `N_NEXT=32`, `DEG_ZC=9`, `770` outer AIR constraints)
import {bigIntToVmNumber, encodeDataPush, encodeTransaction} from '@bitauth/libauth';
import {OP, asm, pushPrefix, pushes} from './lib/asm.mjs';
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
import {IC_OFF, GKR_R_GROUP_OFF} from './lib/rv32im_ref.mjs';
import {parseProgramDefs} from './lib/compact.mjs';
import {
  P, sha256, u32le, u16le, encodeEF, efAdd, efSub, efMul, efSq, efZero, efOne, normPow3,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, parseRecOuterProof, shardPrunedMultiproof, domainHeader,
  buildEqTableJS,
  OUTER_LOG_ROWS, OUTER_DEG_ZC,
  K0, K1, K2, Q0, Q1, Q2, TREE0_H, TREE1_H, TREE2_H, M1, M2, M_FINAL,
  PUB_STMT_BYTES, INNER_CHAL_BYTES, OUT_EVALS_BYTES, FINAL_POLY_BYTES,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

export const BCHSPEC_N_INPUTS = 7;

// Mathematical upper bounds on unsharded pruned Merkle siblings:
//   maxSibs(k, H) = sum_{d=0}^{H-1} min(2^d, k) - (k - 1)
//   H=23, k=23 -> 423 sibs (13,536 B)
//   H=23, k=16 -> 304 sibs ( 9,728 B)
//   H=22, k=13 -> 237 sibs ( 7,584 B)
export const T0_SIB_PAD_TARGET = 423 * 32; // 13,536 B
export const T1_SIB_PAD_TARGET = 304 * 32; //  9,728 B
export const T2_SIB_PAD_TARGET = 237 * 32; //  7,584 B

export const T0_LEAVES_BYTES = Q0 * 256; // 5,888 B
export const T1_LEAVES_BYTES = Q1 * 384; // 6,144 B
export const T2_LEAVES_BYTES = Q2 * 384; // 4,992 B

// Fixed witness / auxiliary sizes
export const PRE_EQ37_BYTES   = 37 * 24;  //   888 B
export const PRE_OUTME_BYTES  = 38 * 24;  //   912 B
export const EQ8_BLOB_BYTES   = 256 * 24; // 6,144 B
export const W_BLOB_BYTES     = 352 * 24; // 8,448 B
export const SP_BLOB_BYTES    = 292 * 24; // 7,008 B
export const EQ_GKR_BYTES     = 6 * 24;   //   144 B
export const INPUB_P3B_BYTES  = 7 * 24;   //   168 B
export const AUX_OUT_BYTES    = 4 * 24;   //    96 B
export const SHARED_PREF_LEN  = 1368;     // exact prefix before q0Block in `shared`

// Unified 1-tx AUX (IN 0, 600 B):
//   eqGkr(144) || inpubP3b(168) || p012a(24) || p2bc(24) || p3_34(24) || p3_5to8(24)
//   || t0Out48(48) || t1Out48(48) || auxOut96(96) = 600 B
export const AUX_BYTES = EQ_GKR_BYTES + INPUB_P3B_BYTES + 4 * 24 + 48 + 48 + AUX_OUT_BYTES; // 600 B
export const AUX_OFF = {
  EQ_GKR: 0,
  INPUB_P3B: 144,
  P012A: 312,
  P2BC: 336,
  P3_34: 360,
  P3_5TO8: 384,
  T0_OUT: 408,
  T1_OUT: 456,
  AUX_OUT: 504,
};

// Disjoint OP_DEFINE IDs:
//   1..57: coreDefs + recCoreDefs (HFN_CTX=52, HFN_MULE_RAW=56)
//   58..68: tx-bchspec helpers & role dispatch (62..68)
//   70..97: airK (or rv32Air/rv32Leaf on IN 1 where airK is not loaded!)
//   98..125: p2bc / p3a / p3b / rv32Air / rv32Leaf
//   -1: R_bchspec outer wrapper
//   -2..-19: transient blob loader IDs
//   -21..-40: globally remapped IDs for p0a, p0b, p1a, p1b, p2a, inpubA, inpubB
const HFN_CTX        = 52;
const HFN_MULE_RAW   = 56;
const HFN_LOAD_AIRK  = 58;
const HFN_READ_VAR0  = 60;

const LOAD_AIRK_ID   = -2;
const LOAD_BLOB_A    = -3;
const LOAD_BLOB_B    = -4;
const LOAD_BLOB_C    = -5;
const LOAD_BLOB_D    = -6;
const LOAD_BLOB_E    = -7;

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

// Remap all OP_DEFINE IDs inside a self-contained blob (nestedDef=0, dynInvoke=0, tail=0)
// to fresh negative 1-byte VM IDs so multiple blobs can coexist in the same input with ZERO byte growth!
function vmBytesToInt(b) {
  if (b.length === 0) return 0;
  const neg = (b[b.length - 1] & 0x80) !== 0;
  let v = 0;
  for (let i = b.length - 1; i >= 0; i--) {
    v = v * 256 + (i === b.length - 1 ? (b[i] & 0x7f) : b[i]);
  }
  return neg ? -v : v;
}

function remapBlobIds(blobBytes, nextIdRef) {
  const {defs, tail} = parseProgramDefs(blobBytes);
  if (tail.length !== 0) throw new Error('remapBlobIds: unexpected tail tokens');
  const idMap = new Map();
  for (const d of defs) {
    idMap.set(d.id, nextIdRef.val--);
  }
  const idPush = (id) => Uint8Array.from(encodeDataPush(bigIntToVmNumber(BigInt(id))));
  const out = [];
  for (const d of defs) {
    const newBody = [];
    for (let i = 0; i < d.body.length; i++) {
      const t = d.body[i];
      if (i + 1 < d.body.length && t.pushVal !== null && d.body[i + 1].op === OP.INVOKE) {
        const target = vmBytesToInt(t.pushVal);
        if (idMap.has(target)) {
          newBody.push(...idPush(idMap.get(target)));
          continue;
        }
      }
      newBody.push(...t.bytes);
    }
    out.push(...asm(Uint8Array.from(newBody), idMap.get(d.id), 'DEFINE'));
  }
  return {blob: Uint8Array.from(out), map: idMap};
}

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
function unpackSibsPadded(targetLen) {
  return [
    'DUP', 'SIZE', 'NIP', targetLen, 'DUP', 'TOALTSTACK', 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'FROMALTSTACK', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  ];
}

// Verify leaf array matches `qSlice` count and any trailing zero-padded leaves are zero!
// Stack in: [leaves, qSlice] -> [leaves_trimmed, qSlice]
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
  const zcLen = OUTER_LOG_ROWS * OUTER_DEG_ZC * 24; // 2,808 B
  const shLen = OUTER_LOG_ROWS * 48 + 24;           //   648 B
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);
  const r1Len = K1 * (48 + fp(1)) + 32 + 24 + qp(1);
  const r2PreLen = K2 * (48 + fp(2));
  const fpLen = FINAL_POLY_BYTES;                   // 1,536 B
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
// PUBLIC API: buildBchSpecProgram()
// =========================================================================
// 7-input single-tx layout (zero duplication, zero dummy padding, zero malleability):
//   IN 0 (HEAD + CHK_IC + W0*FINAL_MLE + P3_PREP + P3_1 + P3_2):
//        [pubStmt(180), proofHead(6176), shared(~1656), aux(600), outEvals(2304), innerChal(5069)]
//   IN 1 (CODE_CORE + RV32_EVAL + INPUB_A + INPUB_B + T_VAL + HORNER64 + HORNER32):
//        [codeCore(~13101)]
//   IN 2 (P2bc: PRE_EQ8 + PRE_W + PRE_SP + ROM0 + ROM1 + INIT):
//        [blob_p2bc(6411), eq8Blob(6144), wBlob(8448), spBlob(7008), blob_inpubA(1799), blob_inpubB(520), t2Leaves(4992)]
//   IN 3 (P0a + P0b + P1a + P1b + P2a):
//        [blob_p0a(3517), blob_p0b(4108), blob_p1a(1531), blob_p2a(2412), t0SibPad(13536), t1SibPad(9728)]
//   IN 4 (P3b: P3_5 + P3_6 + P3_7 + P3_8):
//        [blob_p3b(7636), blob_airK(3200), blob_rv32Air(4181)]
//   IN 5 (P3_3 + P3_4 + TREE-2(13)):
//        [blob_p3a(7556), t2Len2(2), t2SibPad(7584)]
//   IN 6 (TREE-0(23) + TREE-1(16)):
//        [t0Len2(2), t1Len2(2), t0Leaves(5888), t1Leaves(6144), preEq37(888), preOutMe(912), blob_pubRow(712), blob_rv32Leaf(2116), blob_p1b(1878)]
export function buildBchSpecProgram(cfg, {innerCfg = INNER_PROD_CFG} = {}) {
  const coreDefs = buildCoreDefs();
  const recCoreDefs = buildRecCoreOpsDefs();
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const foldPow = normPow3(cfg.foldPow);
  const queryPow = normPow3(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));

  // Build all 14 uncompacted blobs; remap blobs that coexist in the same input (IN 1 & IN 3)
  const nextId = {val: -21};
  const rP0a    = remapBlobIds(buildOuterAirPartP0a({compact: false}), nextId);
  const rP0b    = remapBlobIds(buildOuterAirPartP0b({compact: false}), nextId);
  const rP1a    = remapBlobIds(buildOuterAirPartP1a({compact: false}), nextId);
  const rP1b    = remapBlobIds(buildOuterAirPartP1b({compact: false}), nextId);
  const rP2a    = remapBlobIds(buildOuterAirPartP2a({compact: false}), nextId);
  const rInpubA = remapBlobIds(buildInPubRv32ABlob({compact: false, entryId: -62}), nextId);
  const rInpubB = remapBlobIds(buildInPubRv32BBlob({compact: false, entryId: 98}), nextId);

  const blobs = {
    airK:     buildOuterAirKernelDefs({compact: false}),
    p0a:      rP0a.blob,
    p0b:      rP0b.blob,
    p1a:      rP1a.blob,
    p1b:      rP1b.blob,
    p2a:      rP2a.blob,
    p2bc:     buildOuterAirPartP2bc({compact: false}),
    p3a:      buildOuterAirPartP3a({innerCfg, compact: false}),
    p3b:      buildOuterAirPartP3b({innerCfg, compact: false}),
    rv32Air:  buildRv32AirBlob({compact: false, entryId: 98}),
    rv32Leaf: buildRv32LeafBlob({compact: false, entryId: 99}),
    pubRow:   buildPubRowDeriveBlob({compact: false, entryId: -63}),
    inpubA:   rInpubA.blob,
    inpubB:   rInpubB.blob,
  };
  const entry = {
    p0a: rP0a.map.get(98),
    p0b: rP0b.map.get(98),
    p1a: rP1a.map.get(98),
    p1b: rP1b.map.get(98),
    p2a: rP2a.map.get(98),
    inpubA: rInpubA.map.get(-62),
    inpubB: rInpubB.map.get(98),
  };
  const meta = Object.fromEntries(
    Object.entries(blobs).map(([k, b]) => [k, {len: b.length, hash: sha256(b)}]),
  );

  const IN6_AFTER_RV32LEAF = encLen(meta.p1b.len);
  const IN6_AFTER_PUBROW   = IN6_AFTER_RV32LEAF + encLen(meta.rv32Leaf.len);
  const IN6_AFTER_PREOUTME = IN6_AFTER_PUBROW + encLen(meta.pubRow.len);
  const IN6_AFTER_PREEQ37  = IN6_AFTER_PREOUTME + encLen(PRE_OUTME_BYTES);
  const IN6_AFTER_T1LEAVES = IN6_AFTER_PREEQ37 + encLen(PRE_EQ37_BYTES);
  const IN6_AFTER_T0LEAVES = IN6_AFTER_T1LEAVES + encLen(T1_LEAVES_BYTES);

  // Exact sibling-input readers
  const IN0_TAIL = encLen(AUX_BYTES) + encLen(OUT_EVALS_BYTES) + encLen(INNER_CHAL_BYTES);
  const readPubStmt  = () => readAt(0, 0, PUB_STMT_BYTES);
  const readShared   = () => [HFN_READ_VAR0, 'INVOKE'];
  const readAux      = () => readFromEnd(0, AUX_BYTES, encLen(OUT_EVALS_BYTES) + encLen(INNER_CHAL_BYTES));
  const readOutEvals = () => readFromEnd(0, OUT_EVALS_BYTES, encLen(INNER_CHAL_BYTES));
  const readIc       = () => readFromEnd(0, INNER_CHAL_BYTES, 0);
  const readPreEq37  = () => readFromEnd(6, PRE_EQ37_BYTES, IN6_AFTER_PREEQ37);
  const readPreOutMe = () => readFromEnd(6, PRE_OUTME_BYTES, IN6_AFTER_PREOUTME);

  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', ...sliceOps(offB, lenB), 'EQUALVERIFY',
  ];

  // =========================================================================
  // ROLE 62 (IN 0): HEAD + SHIFT_T + HORNER64 + HORNER32 + W0 + CHK_IC + P3_PREP + P3_1 + P3_2
  // Entry stack: [pubStmt(180), proofHead(6176), shared, aux(600), outEvals(2304), innerChal(5069)]
  // =========================================================================
  const verifyNextQ = (qCount, treeH) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << treeH, 3, 'ROLL', 3, 'ROLL',
    FN.SQZ_Q_VERIFY, 'INVOKE',
  ];

  const rIn0 = asm(
    'DEPTH', 6, 'NUMEQUALVERIFY',
    // 0. Check sizes + canonical InnerChal (5,069 B) + canonical PubStmt (180 B) + CTX binding!
    'DUP', 'SIZE', 'NIP', INNER_CHAL_BYTES, 'NUMEQUALVERIFY',
    ...buildCheckInnerChalCanonOps(), 'SHA256', 'TOALTSTACK',            // alt: [hIc]
    'DUP', 'SIZE', 'NIP', OUT_EVALS_BYTES, 'NUMEQUALVERIFY', 'DROP',     // [pubStmt, phead, shared, aux]
    'DUP', 'SIZE', 'NIP', AUX_BYTES, 'NUMEQUALVERIFY', 'DROP',           // [pubStmt, phead, shared]
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    2, 'PICK', ...buildCheckPubStmtCanonOps(),
    148, 'SPLIT', 'NIP', HFN_CTX, 'INVOKE', 'EQUALVERIFY',

    // 1. Load airK + p3a, run P3_PREP (verifies preEq37 & preOutMe) + P3_1 + P3_2 -> p3_12(24 B) on altstack!
    //    Stack: [pubStmt(2), phead(1), shared(0)] | alt: [hIc]
    HFN_LOAD_AIRK, 'INVOKE',
    ...loadPinnedBlob(readAt(5, 0, meta.p3a.len), meta.p3a.hash, LOAD_BLOB_A),
    ...readOutEvals(), 'DUP', 'TOALTSTACK',                              // alt: [hIc, oe]
    1, 'PICK', ...sliceOps(552, 312),                                    // rZc
    120, 'INVOKE',                                                       // [..., preEq37_got, preOutMe_got]
    'DUP', ...readPreOutMe(), 'EQUALVERIFY', 'TOALTSTACK',               // alt: [hIc, oe, preOutMe]
    'DUP', ...readPreEq37(), 'EQUALVERIFY', 'TOALTSTACK',                // alt: [hIc, oe, preOutMe, preEq37]
    // P3_1: [oe, preEq37, preOutMe, alpha] -> p3_1(24)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',                      // [..., preEq37(2), preOutMe(1), oe(0)]
    'DUP', 3, 'PICK', 3, 'PICK',                                         // [..., preEq37, preOutMe, oe, oe, preEq37, preOutMe]
    6, 'PICK', ...sliceOps(1176, 24),                                    // alpha
    98, 'INVOKE', 'TOALTSTACK',                                          // alt: [hIc, p3_1]
    // P3_2: [oe, preEq37, preOutMe, ic, pubStmt, alpha] -> p3_2(24)
    // Stack: [pubStmt(5), phead(4), shared(3), preEq37(2), preOutMe(1), oe(0)]
    'ROT', 'ROT',                                                        // [..., oe, preEq37, preOutMe]
    ...readIc(), 6, 'PICK', 5, 'PICK', ...sliceOps(1176, 24),
    99, 'INVOKE',                                                        // [pubStmt(3), phead(2), shared(1), p3_2(0)]
    // Combine p3_12 = p3_1 * alpha^49 + p3_2 (24 B) -> altstack!
    ...pk24To17,
    'FROMALTSTACK', ...pk24To17,
    2, 'PICK', 1176, HFN.GET_PK17, 'INVOKE', ...powConstPkOps(49), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                                // alt: [p3_12] | [pubStmt, phead, shared, hIc]

    // 2. Outer WHIR FS: INIT_ST -> pubStmt -> hIc -> rt0
    INIT_ST, 4, 'ROLL', FN.OBS, 'INVOKE',                                // [phead(2), shared(1), hIc(0), st1]
    'SWAP', FN.OBS, 'INVOKE',                                            // [phead(2), shared(1), st2(0)]
    2, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',                                // alt: [p3_12, remPhead]
    'DUP', ...chkSh(3, 0, 32),
    FN.OBS, 'INVOKE',                                                    // [shared(1), st3(0)]

    // 3. Outer Deg-9 Zerocheck (13 rounds)
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', ...chkSh(2, 1176, 24),
    new Uint8Array(0), OUTER_LOG_ROWS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                                       // alt: [p3_12, remPhead, tau]
    'FROMALTSTACK', 'FROMALTSTACK',                                      // [shared(3), st(2), tau(1), remPhead(0)]
    off.zcLen, 'SPLIT', 'TOALTSTACK',                                    // alt: [p3_12, postZcPhead]
    'SWAP', 'TOALTSTACK',                                                // alt: [p3_12, postZcPhead, tau]
    'SWAP', OUTER_LOG_ROWS, 'ROT', 'ROT', 0, 0, 0,
    FN.SC_DEG9, 'INVOKE',                                                // [shared(6), empty(5), st'(4), zc0..2, rZc(0)]
    'DUP', ...chkSh(7, 552, 312),
    5, 'ROLL', 'DROP',                                                   // [shared(5), st'(4), zc0..2, rZc(0)]
    4, 'ROLL', ...readOutEvals(), FN.OBS, 'INVOKE',                      // [shared(5), zc0..2, rZc(1), st''(0)]
    'FROMALTSTACK', 'SWAP', 'TOALTSTACK',                                // alt: [p3_12, postZcPhead, st''] | [..., rZc, tau]
    FN.EVAL_EQ, 'INVOKE',                                                // [shared(4), zc0..2, eq_pk(0)]

    // 4. Combine all 770 outer AIR constraints:
    //    p012 = p012a * a^24 + p2bc
    //    p3   = (p3_12 * a^43 + p3_34) * a^148 + p3_5to8
    //    airV = p012 * a^297 + p3
    //    Verify eq(tau, rZc) * airV == zc_claim!
    //    Stack: [shared(4), zc0..2, eq_pk(0)] | alt: [p3_12, postZcPhead, st'']
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',                      // [..., eq_pk(3), st''(2), postZcPhead(1), p3_12(0)]
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',                           // alt: [st'', postZcPhead] | [shared(5), zc0..2, eq_pk(1), p3_12(0)]
    5, 'PICK', 1176, HFN.GET_PK17, 'INVOKE',                             // [..., eq_pk(2), p3_12(1), a1(0)]
    ...readAux(),                                                        // [..., eq_pk(3), p3_12(2), a1(1), aux(0)]
    // p012 = aux.P012A * a^24 + aux.P2BC
    'DUP', ...sliceOps(AUX_OFF.P012A, 24), ...pk24To17,
    2, 'PICK', ...powConstPkOps(24), FN.MULE_PK, 'INVOKE',
    'OVER', ...sliceOps(AUX_OFF.P2BC, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    // p012 * a^297
    2, 'PICK', ...powConstPkOps(297), FN.MULE_PK, 'INVOKE',              // [..., eq_pk(4), p3_12(3), a1(2), aux(1), p012_hi(0)]
    // p3_1to4 = p3_12 * a^43 + aux.P3_34
    3, 'ROLL', ...pk24To17,
    3, 'PICK', ...powConstPkOps(43), FN.MULE_PK, 'INVOKE',
    2, 'PICK', ...sliceOps(AUX_OFF.P3_34, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    // p3 = p3_1to4 * a^148 + aux.P3_5TO8
    3, 'ROLL', ...powConstPkOps(148), FN.MULE_PK, 'INVOKE',
    2, 'ROLL', ...sliceOps(AUX_OFF.P3_5TO8, 24), ...pk24To17, 'ADD', FN.CANON17, 'INVOKE',
    // airV = p012_hi + p3
    'ADD', FN.CANON17, 'INVOKE',
    // eq_pk * airV == zc_claim
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [shared(0)] | alt: [st'', postZcPhead]

    // 5. Outer Deg-2 Shift Sumcheck (13 rounds)
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',                              // [shared(2), st''(1), postZcPhead(0)]
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT, AUX_OUT_BYTES),
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    3, 'ROLL', 'TOALTSTACK',                                             // alt: [AUX24_W]
    'TOALTSTACK', 'TOALTSTACK',                                          // alt: [AUX24_W, SIGMA_COL, T_VAL]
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

    // 7. WHIR ROUND 0 (K0=5, Q0=23, H=23; sumS_T0 from AUX[T0_OUT..+24])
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
    ...readAux(), ...sliceOps(AUX_OFF.T0_OUT, 24), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 8. WHIR ROUND 1 (K1=4, Q1=16, H=23; sumS_T1 from AUX[T1_OUT..+24])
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
    ...readAux(), ...sliceOps(AUX_OFF.T1_OUT, 24), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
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

    // 10. Verify wFinalV * finalVal here on IN 0 (T_VAL + SIGMA_COL + SIGMA_NEXT run on IN 1!)
    //     Stack currently: [shared]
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
    ...readAux(), ...sliceOps(AUX_OFF.T0_OUT + 24, 24), ...pk24To17, 'ADD',
    'OVER', ...sliceOps(1320, 24),
    2, 'PICK', ...sliceOps(312, 240),
    HFN.EVAL_EQ_POW_EF, 'INVOKE', ...pk17,
    2, 'PICK', 1344, HFN.GET_PK17, 'INVOKE', FN.MULE_PK, 'INVOKE',
    'ADD',
    ...readAux(), ...sliceOps(AUX_OFF.T1_OUT + 24, 24), ...pk24To17, 'ADD',
    FN.CANON17, 'INVOKE',
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', FINAL_POLY_BYTES, 'SPLIT', 'DROP',
    2, 'PICK', ...sliceOps(408, 144),
    FN.EVAL_FINAL_MLE, 'INVOKE', ...pk17,
    FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT, 24), 'EQUALVERIFY',
    'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 63 (IN 1): CODE_CORE + RV32_EVAL + INPUB_A + INPUB_B + HORNER64 + W0*FINAL_MLE (NO airK!)
  // Entry stack: [codeCoreBlob]
  // =========================================================================
  const IN2_AFTER_INPUBA = encLen(meta.inpubB.len) + encLen(T2_LEAVES_BYTES);
  const IN2_AFTER_INPUBB = encLen(T2_LEAVES_BYTES);

  const rIn1 = asm(
    'DEPTH', 1, 'NUMEQUALVERIFY',
    'DROP',
    // Load pubRow(-63), rv32Air(98), rv32Leaf(99), inpubA(entry.inpubA), inpubB(entry.inpubB)
    ...loadPinnedBlob(readFromEnd(6, meta.pubRow.len, IN6_AFTER_PUBROW), meta.pubRow.hash, LOAD_BLOB_A),
    ...loadPinnedBlob(readFromEnd(4, meta.rv32Air.len, 0), meta.rv32Air.hash, LOAD_BLOB_B),
    ...loadPinnedBlob(readFromEnd(6, meta.rv32Leaf.len, IN6_AFTER_RV32LEAF), meta.rv32Leaf.hash, LOAD_BLOB_C),
    ...loadPinnedBlob(readFromEnd(2, meta.inpubA.len, IN2_AFTER_INPUBA), meta.inpubA.hash, LOAD_BLOB_D),
    ...loadPinnedBlob(readFromEnd(2, meta.inpubB.len, IN2_AFTER_INPUBB), meta.inpubB.hash, LOAD_BLOB_E),

    // 1. Derive pubRow(264 B) on stack!
    ...readIc(), 'DUP', 'TOALTSTACK',                                    // alt: [ic]
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216), 'SWAP',
    'DUP', ...sliceOps(IC_OFF.GAMMA_LU, 24), 'SWAP',
    ...sliceOps(IC_OFF.PUB_ELF, 144),
    ...readPubStmt(),
    -63, 'INVOKE', 'TOALTSTACK',                                         // alt: [ic, pubRow]

    // 2. Run rv32Air -> airV(24 B)
    'FROMALTSTACK', 'FROMALTSTACK',                                      // [pubRow, ic]
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'PICK',                                                           // pubRow
    ...readPubStmt(), 40, 'SPLIT', 'NIP', 4, 'SPLIT', 4, 'SPLIT', 'DROP',
    'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    6, 'PICK', ...sliceOps(IC_OFF.ALPHA_AIR, 24),
    98, 'INVOKE', 'TOALTSTACK',                                          // alt: [airV] | [pubRow, ic]

    // 3. Run rv32Leaf -> leafV(24 B)
    'DUP', ...sliceOps(IC_OFF.R_ZC, 216),
    1, 'PICK', ...sliceOps(IC_OFF.COL_EVAL, 1536),
    2, 'PICK', ...sliceOps(IC_OFF.NEXT_EVAL, 96),
    4, 'ROLL',                                                           // pubRow consumed!
    4, 'PICK', ...sliceOps(IC_OFF.GAMMA_LU, 24),
    5, 'PICK', ...sliceOps(IC_OFF.BETA_LU, 24),
    6, 'PICK', ...sliceOps(IC_OFF.GKR_R + GKR_R_GROUP_OFF * 24, 96),
    7, 'PICK', ...sliceOps(IC_OFF.LAMBDA_LU, 24),
    99, 'INVOKE', 'TOALTSTACK',                                          // alt: [airV, leafV] | [ic]

    // 4. Run INPUB_A -> tShift(24) || sigCol(24) || sigNext(24) || w0(24) = 96 B
    'DUP', entry.inpubA, 'INVOKE',                                       // [ic, inpubA(96)]
    72, 'SPLIT',                                                         // [ic, tShift||sigCol||sigNext(72), w0(24)]
    'SWAP', 'TOALTSTACK',                                                // alt: [airV, leafV, tShift..sigNext(72)] | [ic, w0]

    // 5. Run INPUB_B -> sumW0(24) || clExp(24) || eqGkr(144) || eqLu(24) = 216 B
    entry.inpubB, 'INVOKE',                                              // [inpubB(216)]
    24, 'SPLIT', 'NIP',                                                  // [clExp(24) || eqGkr(144) || eqLu(24)]
    24, 'SPLIT',                                                         // [clExp(24), eqGkr(144) || eqLu(24)]
    144, 'SPLIT',                                                        // [clExp(24), eqGkr(144), eqLu(24)]
    // Verify eqGkr == AUX[EQ_GKR..+144]
    'SWAP', ...readAux(), 'DUP', 'TOALTSTACK',                           // alt: [airV, leafV, tShift..sigNext, aux]
    ...sliceOps(AUX_OFF.EQ_GKR, EQ_GKR_BYTES), 'EQUALVERIFY',            // [clExp(24), eqLu(24)]
    // Assemble inpubP3b = airV || leafV || eqLu || tShift || sigCol || sigNext || clExp and verify == AUX[INPUB_P3B..+168]!
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',      // [clExp(5), eqLu(4), aux(3), tSS(2), leafV(1), airV(0)]
    'SWAP', 'CAT',                                                       // airV || leafV
    3, 'ROLL', 'CAT',                                                    // ... || eqLu
    'SWAP', 'CAT',                                                       // ... || tShift || sigCol || sigNext
    2, 'ROLL', 'CAT',                                                    // ... || clExp
    'SWAP', ...sliceOps(AUX_OFF.INPUB_P3B, INPUB_P3B_BYTES), 'EQUALVERIFY',

    // 6. T_VAL + SIGMA_COL (HORNER64) + SIGMA_NEXT (HORNER32) (balanced with IN 0!)
    ...readShared(),
    // (a) T_VAL
    'DUP', ...sliceOps(552, 312),
    1, 'PICK', ...sliceOps(864, 312),
    FN.EVAL_SHIFT_T_13, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 48, 24), 'EQUALVERIFY',
    // (b) SIGMA_COL (HORNER64)
    ...readOutEvals(), 1536, 'SPLIT', 'TOALTSTACK',
    1, 'PICK', ...sliceOps(1224, 24), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 72, 24), 'EQUALVERIFY',
    // (c) SIGMA_NEXT (HORNER32)
    'FROMALTSTACK',
    'SWAP', ...sliceOps(1200, 24), FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_BLOB_CANON, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.AUX_OUT + 24, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 64 (IN 2): P2bc ALL-IN-ONE (PRE_EQ8 + PRE_W + PRE_SP + ROM0 + ROM1 + INIT)
  // Entry stack: [blob_p2bc(6411), eq8Blob(6144), wBlob(8448), spBlob(7008),
  //               blob_inpubA(1799), blob_inpubB(520), t2Leaves(4992)]
  // =========================================================================
  const rIn2 = asm(
    'DEPTH', 7, 'NUMEQUALVERIFY',
    'SIZE', T2_LEAVES_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubB.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.inpubA.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', SP_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',  // alt: [spBlob]
    'DUP', 'SIZE', 'NIP', W_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',   // alt: [spBlob, wBlob]
    'DUP', 'SIZE', 'NIP', EQ8_BLOB_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [spBlob, wBlob, eq8Blob]
    'DUP', 'SHA256', meta.p2bc.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',

    // Load shared slices: rZc(312), alpha(24)
    ...readShared(),
    'DUP', ...sliceOps(552, 312), 'SWAP', ...sliceOps(1176, 24),          // [rZc(1), alpha(0)]
    'SWAP',                                                               // [alpha, rZc]

    // 1. PRE_EQ8 (entry 102): [rZc, eq8Blob] -> 1
    'FROMALTSTACK', '2DUP',                                               // [alpha, rZc, eq8Blob, rZc, eq8Blob]
    102, 'INVOKE', 'VERIFY',                                              // [alpha, rZc, eq8Blob]

    // 2. PRE_SP (entry 101): [rZc, eq8Blob, spBlob] -> 1
    'FROMALTSTACK', 'FROMALTSTACK',                                       // [alpha, rZc, eq8Blob, wBlob, spBlob]
    'SWAP', 'TOALTSTACK',                                                 // alt: [wBlob] | [alpha, rZc, eq8Blob, spBlob]
    'DUP', 'TOALTSTACK',                                                  // alt: [wBlob, spBlob]
    101, 'INVOKE', 'VERIFY',                                              // [alpha]

    // 3. PRE_W (entry 100): [ic, wBlob] -> 1
    ...readIc(), 'DUP', 'TOALTSTACK',                                     // alt: [wBlob, spBlob, ic]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',                       // [alpha, ic, ic, spBlob, wBlob]
    'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',                            // alt: [wBlob, spBlob] | [alpha, ic, ic, wBlob]
    'SWAP', 'DROP',                                                       // [alpha, ic, wBlob]
    '2DUP', 100, 'INVOKE', 'VERIFY',                                      // [alpha, ic, wBlob]
    'DROP',                                                               // [alpha, ic]

    // Prepare oe & preOutMe on stack for ROM0, ROM1, INIT!
    // Stack: [alpha(3), ic(2), oe(1), preOutMe(0)] | alt: [wBlob, spBlob]
    ...readOutEvals(), ...readPreOutMe(),
    'FROMALTSTACK', 'FROMALTSTACK',                                       // [alpha(5), ic(4), oe(3), preOutMe(2), spBlob(1), wBlob(0)]

    // 4. ROM0 (entry 98, mode=0): [oe, preOutMe, ic, wBlob, spBlob, alpha, empty, 0] -> rom0(144 B)
    3, 'PICK', 3, 'PICK', 6, 'PICK', 3, 'PICK', 5, 'PICK', 10, 'PICK',
    new Uint8Array(0), 0, 98, 'INVOKE',                                   // [alpha(6), ic(5), oe(4), preOutMe(3), spBlob(2), wBlob(1), rom0(0)]

    // 5. ROM1 (entry 98, mode=1): [oe, preOutMe, ic, wBlob, spBlob, alpha, rom0, 1] -> p2b(24 B)
    4, 'PICK', 4, 'PICK', 7, 'ROLL', 4, 'PICK', 6, 'PICK', 10, 'PICK',
    6, 'ROLL', 1, 98, 'INVOKE', 'TOALTSTACK',                             // alt: [p2b] | [alpha(4), oe(3), preOutMe(2), spBlob(1), wBlob(0)]

    // 6. INIT (entry 99): [oe, preOutMe, wBlob, spBlob, alpha] -> p2c(24 B)
    3, 'ROLL', 3, 'ROLL', 2, 'ROLL', 3, 'ROLL', 4, 'PICK',
    99, 'INVOKE',                                                         // [alpha(1), p2c(0)]

    // 7. Combine p2bc = p2b * alpha^12 + p2c and verify == AUX[P2BC..+24]!
    ...pk24To17,
    'FROMALTSTACK', ...pk24To17,
    2, 'ROLL', ...pk24To17, ...powConstPkOps(12), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P2BC, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 65 (IN 3): P0a + P0b + P1a + P1b + P2a ALL-IN-ONE!
  // Entry stack: [blob_p0a(3517), blob_p0b(4108), blob_p1a(1531),
  //               blob_p2a(2412), t0SibPad(13536), t1SibPad(9728)]
  // =========================================================================
  const rIn3 = asm(
    'DEPTH', 6, 'NUMEQUALVERIFY',
    'SIZE', T1_SIB_PAD_TARGET, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0_SIB_PAD_TARGET, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.p2a.hash, 'EQUALVERIFY', LOAD_BLOB_E, 'DEFINE', LOAD_BLOB_E, 'INVOKE',
    'DUP', 'SHA256', meta.p1a.hash, 'EQUALVERIFY', LOAD_BLOB_C, 'DEFINE', LOAD_BLOB_C, 'INVOKE',
    'DUP', 'SHA256', meta.p0b.hash, 'EQUALVERIFY', LOAD_BLOB_B, 'DEFINE', LOAD_BLOB_B, 'INVOKE',
    'DUP', 'SHA256', meta.p0a.hash, 'EQUALVERIFY', LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    ...loadPinnedBlob(readFromEnd(6, meta.p1b.len, 0), meta.p1b.hash, LOAD_BLOB_D),
    HFN_LOAD_AIRK, 'INVOKE',

    // Load shared inputs ONCE: [oe(4), preOutMe(3), rZc(2), ic(1), alpha(0)]
    ...readOutEvals(),
    ...readPreOutMe(),
    ...readShared(), 'DUP', ...sliceOps(552, 312), 'SWAP', ...sliceOps(1176, 24),
    ...readIc(), 'SWAP',

    // 1. P0a: [oe, rZc, alpha] -> selP(120) || p0a(24)
    4, 'PICK', 3, 'PICK', 2, 'PICK', entry.p0a, 'INVOKE',
    120, 'SPLIT',                                                         // [..., selP(1), p0a(0)]
    ...pk24To17, 'TOALTSTACK',                                            // alt: [acc=p0a_pk] | [oe, preOutMe, rZc, ic, alpha, selP]

    // 2. P0b: [oe, preOutMe, selP, alpha] -> p0b(24)
    5, 'PICK', 5, 'PICK', 2, 'ROLL', 3, 'PICK', entry.p0b, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'PICK', ...pk24To17, ...powConstPkOps(133), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',                            // alt: [p0a*a^133 + p0b]

    // 3. P1a: [oe, preOutMe, rZc, ic, alpha] -> p1a(24)
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', entry.p1a, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'PICK', ...pk24To17, ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',

    // 4. P1b: [oe, preOutMe, rZc, ic, alpha] -> p1b(24)
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', entry.p1b, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'PICK', ...pk24To17, ...powConstPkOps(41), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',                            // alt: [p01]

    // 5. P2a: [oe, preOutMe, rZc, ic, pubStmt, alpha] -> p2a(24)
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL', ...readPubStmt(), 5, 'PICK', entry.p2a, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'ROLL', ...pk24To17, ...powConstPkOps(160), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P012A, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 66 (IN 4): P3b ALL-IN-ONE (P3_5 + P3_6 + P3_7 + P3_8)
  // Entry stack: [blob_p3b(7636), blob_airK(3200), blob_rv32Air(4181)]
  // =========================================================================
  const rIn4 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', meta.rv32Air.len, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY', LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
    'DUP', 'SHA256', meta.p3b.hash, 'EQUALVERIFY', LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',

    // Load common inputs ONCE: [oe(4), preEq37(3), preOutMe(2), ic(1), alpha(0)]
    ...readOutEvals(),
    ...readPreEq37(),
    ...readPreOutMe(),
    ...readIc(),
    ...readShared(), ...sliceOps(1176, 24),

    // 1. P3_5 (entry 122): [oe, preEq37, preOutMe, ic, eqGkr, alpha] -> p3_5(24)
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK',
    ...readAux(), ...sliceOps(AUX_OFF.EQ_GKR, EQ_GKR_BYTES),
    5, 'PICK', 122, 'INVOKE',
    ...pk24To17, 'TOALTSTACK',                                            // alt: [p3_5_pk]

    // 2. P3_6 (entry 123): [oe, preEq37, preOutMe, ic, inpubP3b, alpha] -> p3_6(24)
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK',
    ...readAux(), ...sliceOps(AUX_OFF.INPUB_P3B, INPUB_P3B_BYTES),
    5, 'PICK', 123, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'PICK', ...pk24To17, ...powConstPkOps(51), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',

    // 3. P3_7 (entry 124): [oe, preEq37, preOutMe, ic, inpubP3b, alpha] -> p3_7(24)
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK',
    ...readAux(), ...sliceOps(AUX_OFF.INPUB_P3B, INPUB_P3B_BYTES),
    5, 'PICK', 124, 'INVOKE',
    ...pk24To17,
    'FROMALTSTACK', 2, 'PICK', ...pk24To17, ...powConstPkOps(21), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK',

    // 4. P3_8 (entry 125): [oe, preEq37, ic, alpha] -> p3_8(24)
    // Stack: [oe(4), preEq37(3), preOutMe(2), ic(1), alpha(0)]
    2, 'ROLL', 'DROP',                                                    // [oe(3), preEq37(2), ic(1), alpha(0)]
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', 3, 'PICK', 125, 'INVOKE',           // [alpha(1), p3_8(0)]
    ...pk24To17,
    'FROMALTSTACK', 2, 'ROLL', ...pk24To17, ...powConstPkOps(33), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_5TO8, 24), 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // =========================================================================
  // ROLE 67 (IN 5): P3_3 + P3_4 + TREE-2 (ALL 13 leaves!)
  // Entry stack: [blob_p3a(7556), t2Len2(2), t2SibPad(7584)]
  // =========================================================================
  const rIn5 = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    ...unpackSibsPadded(T2_SIB_PAD_TARGET),                               // [blob_p3a, t2Sibs]
    'TOALTSTACK',                                                         // alt: [t2Sibs]
    'DUP', 'SHA256', meta.p3a.hash, 'EQUALVERIFY',
    LOAD_BLOB_A, 'DEFINE', LOAD_BLOB_A, 'INVOKE',
    HFN_LOAD_AIRK, 'INVOKE',

    // 1. P3_3 (entry 100) + P3_4 (entry 121) -> p3_34 = p3_3 * alpha^9 + p3_4
    ...readOutEvals(), ...readPreEq37(), ...readPreOutMe(), ...readIc(),
    ...readShared(), ...sliceOps(1176, 24),
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'PICK', 100, 'INVOKE',
    ...pk24To17, 'TOALTSTACK',                                            // alt: [t2Sibs, p3_3_pk]
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL', 4, 'ROLL', 4, 'PICK', 121, 'INVOKE', // [alpha(1), p3_4(0)]
    ...pk24To17,
    'FROMALTSTACK', 2, 'ROLL', ...pk24To17, ...powConstPkOps(9), FN.MULE_PK, 'INVOKE',
    'ADD', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
    ...readAux(), ...sliceOps(AUX_OFF.P3_34, 24), 'EQUALVERIFY',

    // 2. TREE-2 (ALL 13 leaves in 1 single shard!)
    //    Stack: [] | alt: [t2Sibs]
    'FROMALTSTACK',
    ...readFromEnd(2, T2_LEAVES_BYTES, 0),                                // [sibs, leaves(4992)]
    ...readShared(), 'DUP', 'TOALTSTACK',                                 // alt: [shared]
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
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK',
    64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',                              // rt2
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
    'DROP', 'NIP',                                                        // [leaves]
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

  // =========================================================================
  // ROLE 68 (IN 6): UNSHARDED TREE-0 (ALL 23 leaves!) + UNSHARDED TREE-1 (ALL 16 leaves!)
  // Entry stack: [t0Len2(2), t1Len2(2), t0Leaves(5888), t1Leaves(6144), preEq37(888), preOutMe(912),
  //               blob_pubRow(712), blob_rv32Leaf(2116), blob_p1b(1878)]
  // =========================================================================
  const rIn6 = asm(
    'DEPTH', 9, 'NUMEQUALVERIFY',
    'SIZE', meta.p1b.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.rv32Leaf.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', meta.pubRow.len, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', PRE_OUTME_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', PRE_EQ37_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T1_LEAVES_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', T0_LEAVES_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', 2, 'NUMEQUALVERIFY', 'DROP',

    // ---- PART A: UNSHARDED TREE-0 (ALL <=23 leaves, lo=0!) ----
    ...readAux(), ...sliceOps(AUX_OFF.T0_OUT, 48),                        // [OUT48]
    ...readFromEnd(6, T0_LEAVES_BYTES, IN6_AFTER_T0LEAVES),
    ...readAt(6, 0, 2),                                                   // t0Len2
    ...readFromEnd(3, T0_SIB_PAD_TARGET, encLen(T1_SIB_PAD_TARGET)),      // t0SibPad
    ...unpackSibsPadded(T0_SIB_PAD_TARGET),                               // [OUT48(2), leaves(1), sibs(0)]
    ...readShared(),                                                      // [OUT48(3), leaves(2), sibs(1), shared(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP', // q0Slice
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 256, 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                                      // [OUT48(4), leaves(3), sibs(2), shared(1), qSlice(0)]
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 256, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 32, 'SPLIT', 'DROP',                                       // rt0
    TREE0_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',                                                    // [OUT48(3), leaves(2), shared(1), qSlice(0)]
    // gamma0 & gp = gamma0^2 (lo = 0!)
    1, 'PICK', 1296, HFN.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN.MULE_PK, 'INVOKE',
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
    1, 'PICK', ...sliceOps(216, 336),                                     // z1(336B)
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
    ...sliceOps(96, 120), 'SWAP',                                         // alphas0(120B)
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
    24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY',

    // ---- PART B: UNSHARDED TREE-1 (ALL <=16 leaves, lo=0!) ----
    ...readAux(), ...sliceOps(AUX_OFF.T1_OUT, 48),                        // [OUT48]
    ...readFromEnd(6, T1_LEAVES_BYTES, IN6_AFTER_T1LEAVES),
    ...readAt(6, encLen(2), 2),                                           // t1Len2
    ...readFromEnd(3, T1_SIB_PAD_TARGET, 0),                              // t1SibPad
    ...unpackSibsPadded(T1_SIB_PAD_TARGET),                               // [OUT48(2), leaves(1), sibs(0)]
    ...readShared(),                                                      // [OUT48(3), leaves(2), sibs(1), shared(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP', // q1Slice
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 384, 'MUL',
    4, 'ROLL', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',                                      // [OUT48(4), leaves(3), sibs(2), shared(1), qSlice(0)]
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 384, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', ...sliceOps(32, 32),                                       // rt1
    TREE1_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',                                                    // [OUT48(3), leaves(2), shared(1), qSlice(0)]
    // gamma1 & gp = gamma1^2 (lo = 0!)
    1, 'PICK', 1344, HFN.GET_PK17, 'INVOKE',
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
    // sumW against OUT48[24..48]
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK', ...sliceOps(312, 240),                                     // z2(240B)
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
    ...sliceOps(216, 96), 'SWAP',                                         // alphas1(96B)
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
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  const loadAirKBody = asm(
    ...readAt(4, encLen(meta.p3b.len), meta.airK.len),
    'DUP', 'SHA256', meta.airK.hash, 'EQUALVERIFY',
    LOAD_AIRK_ID, 'DEFINE', LOAD_AIRK_ID, 'INVOKE',
  );
  const dispatch = asm('INPUTINDEX', 62, 'ADD', 'INVOKE');

  const codeCoreBlob = Uint8Array.from([
    ...coreDefs, ...recCoreDefs,
    ...asm(ctxCode(), HFN_CTX, 'DEFINE'),
    ...asm(loadAirKBody, HFN_LOAD_AIRK, 'DEFINE'),
    ...asm(asm(...readVarPush0(off.shStart, IN0_TAIL)), HFN_READ_VAR0, 'DEFINE'),
    ...asm(rIn0, 62, 'DEFINE'),
    ...asm(rIn1, 63, 'DEFINE'),
    ...asm(rIn2, 64, 'DEFINE'),
    ...asm(rIn3, 65, 'DEFINE'),
    ...asm(rIn4, 66, 'DEFINE'),
    ...asm(rIn5, 67, 'DEFINE'),
    ...asm(rIn6, 68, 'DEFINE'),
    ...dispatch,
  ]);
  const {locking, h0} = compileLocking(BCHSPEC_N_INPUTS, codeCoreBlob);

  return {
    cfg, innerCfg, blobs, meta, entry,
    locking, codeCoreBlob, h0, off, nInputs: BCHSPEC_N_INPUTS,
  };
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

  return {pre, preEq37, preOutMe, eq8Blob, wBlob, spBlob};
}

/**
 * Build the complete 1-transaction `bch-spec` (`100 KB` per-input script limit) settlement
 * for a REAL compiled RISC-V (`RV32IM`) proof!
 */
export function buildBchSpecSpendTx(prog, proofBytes, pubStmtBytes, innerChalBytes, outputs, {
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

  // Unsharded Merkle multiproofs (1 shard per tree!)
  const makeUnshardedT01 = (treeH, leavesAll, sibAll, qUnique, gamma, zNext, mNext, sibTarget, leafTarget) => {
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(treeH, allPairs, sibAll, qUnique);
    const leaves = padExact(Buffer.concat(leavesAll.map((l) => l.raw)), leafTarget);
    const sibs = Buffer.concat(s.subSibs);
    let gp = efSq(gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = 0; j < qUnique.length; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(W23, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {out48: Buffer.concat([encodeEF(sumS), encodeEF(sumW)]), leaves, len2, sibPad, sumS, sumW};
  };

  const t0 = makeUnshardedT01(TREE0_H, parsed.t0Leaves, parsed.sib0, parsed.q0Unique, parsed.gamma0, parsed.z1, M1, T0_SIB_PAD_TARGET, T0_LEAVES_BYTES);
  const t1 = makeUnshardedT01(TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, M2, T1_SIB_PAD_TARGET, T1_LEAVES_BYTES);

  const t2AllPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
  const t2Dfs = shardPrunedMultiproof(TREE2_H, t2AllPairs, parsed.sib2, parsed.q2Unique);
  const t2Leaves = padExact(Buffer.concat(parsed.t2Leaves.map((l) => l.raw)), T2_LEAVES_BYTES);
  const [t2Len2, t2SibPad] = padSibs(Buffer.concat(t2Dfs.subSibs), T2_SIB_PAD_TARGET);

  // Combined partial AIR values matching IN 0..IN 5
  const aPow = (e) => {
    let acc = efOne(), base = parsed.alphaAir, n = e;
    while (n > 0) { if (n & 1) acc = efMul(acc, base); base = efSq(base); n >>= 1; }
    return acc;
  };
  const pt = partsRes;
  const p01 = [
    [pt.p0b, 133], [pt.p1a, 51], [pt.p1b, 41],
  ].reduce((acc, [v, e]) => efAdd(efMul(acc, aPow(e)), v), pt.p0a);
  const p012a = efAdd(efMul(p01, aPow(160)), pt.p2a);
  const p2bc  = efAdd(efMul(pt.p2b, aPow(12)), pt.p2c);

  const p3_3 = efAdd(efMul(pt.p3s[2], aPow(22)), pt.p3s[3]);
  const p3_4 = pt.p3s[4];
  const p3_34 = efAdd(efMul(p3_3, aPow(9)), p3_4);
  const p3_5to8 = [
    [pt.p3s[6], 51], [pt.p3s[7], 21], [pt.p3s[8], 33],
  ].reduce((acc, [v, e]) => efAdd(efMul(acc, aPow(e)), v), pt.p3s[5]);

  const ip = inter.pre.inpub;
  const eqGkrB = encodeEFs(ip.eqGkrPub);
  const inpubP3bB = encodeEFs([
    ip.airVPub, ip.leafVPub, ip.eqLuPub, ip.tShiftPub, ip.sigColPub, ip.sigNextPub, ip.wFinalFFinPub,
  ]);

  const finalVal = evalFinalMleJS(parsed.fpoly, parsed.alphaFin);
  const auxOut96 = Buffer.concat([
    encodeEF(efMul(finalVal, parsed.wFinalV)),
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.tVal),
    encodeEF(parsed.sigmaCol),
  ]);

  const aux = Uint8Array.from(Buffer.concat([
    eqGkrB, inpubP3bB,
    encodeEF(p012a), encodeEF(p2bc), encodeEF(p3_34), encodeEF(p3_5to8),
    t0.out48, t1.out48, auxOut96,
  ]));
  if (aux.length !== AUX_BYTES) throw new Error(`aux length ${aux.length} !== ${AUX_BYTES}`);

  const items = [
    [pubStmtBytes, parsed.proofHead, shared, aux, parsed.outEvals, innerChalBytes],                                          // IN 0
    [prog.codeCoreBlob],                                                                                                     // IN 1
    [prog.blobs.p2bc, inter.eq8Blob, inter.wBlob, inter.spBlob, prog.blobs.inpubA, prog.blobs.inpubB, t2Leaves],             // IN 2
    [prog.blobs.p0a, prog.blobs.p0b, prog.blobs.p1a, prog.blobs.p2a, t0.sibPad, t1.sibPad],                                  // IN 3
    [prog.blobs.p3b, prog.blobs.airK, prog.blobs.rv32Air],                                                                   // IN 4
    [prog.blobs.p3a, t2Len2, t2SibPad],                                                                                      // IN 5
    [t0.len2, t1.len2, t0.leaves, t1.leaves, inter.preEq37, inter.preOutMe, prog.blobs.pubRow, prog.blobs.rv32Leaf, prog.blobs.p1b], // IN 6
  ];
  const unl = items.map(pushes);
  const tokOut = settlementToken ?? outputs.find((o) => o.token)?.token ?? null;
  const sourceOutputs = unl.map((_, i) => {
    const f = fundOutpoints?.[i];
    return {
      lockingBytecode: prog.locking,
      valueSatoshis: f ? f.valueSatoshis : (i === 0 ? 1_000_000n : 50_000n),
      ...(i === 0 && tokOut ? {token: tokOut} : {}),
    };
  });
  const transaction = {
    version: 2,
    locktime: 0,
    inputs: unl.map((u, i) => ({
      outpointTransactionHash: fundOutpoints?.[i]?.hash ?? new Uint8Array(32).fill(0x80 + i),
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
