// Shared CashVM Verifier Primitives, Role Builders, Reachability Tree-Shaker,
// Compactor, and Witness Assembly Helpers for BOTH:
//   - `onchain/tx.mjs`     (`L1_PLONK_32K`, 1-TX, 10 inputs, `94,266 B`)
//   - `onchain/tx-ivc.mjs` (`L1_PLONK_64K`, 2-TX atomic IVC, 9 + 4 inputs, `~112 KB`)
import {OP, asm, pushPrefix} from '../../../recursive-rv32im/onchain/lib/asm.mjs';
import {
  P, u16le, encodeEF, efAdd, efMul, efSq, efZero,
  fPow, evalEqJS, powVecBase, shardPrunedMultiproof,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {SHL} from '../../../recursive-rv32im/onchain/lib/kernels.mjs';
import {FN_M21, HFN_M21} from './outer_kernels_m21.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  tokenize, vmBytesToInt, parseProgramDefs, remapExternalCalls, compactProgramV2,
} from './compact_v2.mjs';
import {GFN} from './gkr4_cashvm.mjs';
import {L1P_DEG_ZC, PLONK_OUT_EVALS_BYTES} from './l1_plonk_air_cashvm.mjs';

export const B0 = Uint8Array.of(0);
export const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
export const pk24To17 = [HFN_M21.UNP_PK_CANON, 'INVOKE'];
export const u24le = (n) => Uint8Array.of(n & 0xff, (n >>> 8) & 0xff, (n >>> 16) & 0xff);
export const encLen = (n) => pushPrefix(n).length + n;

export const PROG_HASH_BYTES = 40;
export const PUB96_BYTES = 96;
export const AIR_OUT_BYTES = 48;
export const SUB_BLOB_LOAD_ID = -2;
export const AIR_ENTRY_ID = 98;

// Optional Pattern A (`+13 B`) stateful Vault CashToken NFT commitment binding:
// Binds `0 UTXOTOKENCOMMITMENT` (40 B) directly to `io_hash_gl16` at `pub96[56..96]`
// (which sits at byte offset `2 + 56 = 58` of `0 INPUTBYTECODE` after `0x4c 0x60` push prefix!).
export const NFT_COMMITMENT_BIND_OPS = Object.freeze([
  0, 'INPUTBYTECODE', 58, 'SPLIT', 'NIP', 40, 'SPLIT', 'DROP', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
]);

// Core imports used by `blob_air` (`buildL1PlonkAirBlob`)
export const AIR_CORE_IMPORTS = Object.freeze([
  FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
  HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNP_EF, FN_M21.COLSK,
  FN_M21.EVAL_EQ, HFN_M21.ONE_M_PK,
]);

// Shared pre-mapping IDs for extra helpers & roles inside `CODE_CORE` blobs.
// Tier 0 = `0..9`, Tier 1 (`10..16`) & `58..127` stay 100% free for sub-blobs (`gkr4`, `air`).
export const EXTRA = Object.freeze({
  FOLD_T0_BASE_K3:  55,
  SC_WHIR_FOLD:     -4,
  HFN_CTX:          -5,
  HFN_READ_SH:      -6,
  HFN_UNPACK_SIBS2: -7,
  ROLE_HEAD:        -8,
  ROLE_CODE_CORE:   -9,
  ROLE_GKR4:        -10,
  ROLE_AIR:         -11,
  ROLE_T01:         -12,
  ROLE_T2:          -13,
  HFN_TPRE_FOLD:    -14,
  HFN_SLICE_LEAVES: -15,
  HFN_MERKLE_VERIFY:-16,
  HFN_READ_END:     -17,
  HFN_READ_FIRST:   -18,
  HFN_ADD_SHARD:    -19,
  HFN_VERIFY_Q:     -20,
  HFN_PUSH_YBI:     -21,
  HFN_READ_RT:      -22,
  HFN_WHIR_OOD_Q:   -23,
  HFN_PAIR_LEAVES:  -24,
  HFN_UNPACK_COLSK: -25,
  HFN_ADD_OOD_SH:   -26,
});

// Clean semantic aliases for TX 1 roles (reusing negative Tier-2 slots without misleading names)
export const TX1_ROLE = Object.freeze({
  HUB:  EXTRA.ROLE_HEAD,
  T01:  EXTRA.ROLE_T01,
  T2:   EXTRA.ROLE_T2,
  DATA: EXTRA.ROLE_AIR,
});

// =========================================================================
// Proof-Head Offsets & Strict Push-Reader Macros
// =========================================================================

export function buildHeadOffsets(cfg, {logRows, kW, k1, k2, mFinal}) {
  const fp = (i) => (cfg.foldPow[i] > 0 ? 8 : 0);
  const qp = (i) => (cfg.queryPow[i] > 0 ? 8 : 0);

  const pubHdr = pushPrefix(PUB96_BYTES);
  const pubOff = pubHdr.length;
  const rtWLen = 32;
  const zcLen = logRows * L1P_DEG_ZC * 24;
  const shLen = logRows * 48 + 48;
  const r0Len = kW * 48 + fp(0) + 32 + 24 + qp(0);
  const r1Len = k1 * 48 + fp(1) + 32 + 24 + qp(1);
  const r2PreLen = k2 * 48 + fp(2);
  const finLen = mFinal * 48 + qp(2);
  const pheadLen = rtWLen + zcLen + shLen + r0Len + r1Len + r2PreLen + finLen;
  const phHdr = pushPrefix(pheadLen);
  const phOff = pubOff + PUB96_BYTES + phHdr.length;
  const shStart = phOff + pheadLen;
  const rtWIn0Off = phOff;
  const rt1In0Off = phOff + rtWLen + zcLen + shLen + kW * 48 + fp(0);
  const rt2In0Off = phOff + rtWLen + zcLen + shLen + r0Len + k1 * 48 + fp(1);
  return {
    pubOff, rtWLen, zcLen, shLen, r0Len, r1Len, r2PreLen, finLen, pheadLen, phHdr, phOff, shStart,
    rtWIn0Off, rt1In0Off, rt2In0Off,
  };
}

export const readFirstPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr, len, EXTRA.HFN_READ_FIRST, 'INVOKE'];
};
export const readLastPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr.length + len, hdr, len, EXTRA.HFN_READ_END, 'INVOKE'];
};
export const readFromEnd = (inIdx, len, afterEncodedBytes) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr.length + len + afterEncodedBytes, hdr, len, EXTRA.HFN_READ_END, 'INVOKE'];
};
export const readProofRoot = (offIn0) => [offIn0, EXTRA.HFN_READ_RT, 'INVOKE'];
export const slice24 = (offB) => [offB, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP'];
export const sliceExactLeaves = (leafBytes, stride) => [leafBytes, stride, EXTRA.HFN_SLICE_LEAVES, 'INVOKE'];

export const assertAllZero = [
  'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
];

// =========================================================================
// Shared CashVM Helper Bodies (100% Bit-Exact Across `tx.mjs` & `tx-ivc.mjs`)
// =========================================================================

// `[offIn0(0)] -> [rt32(0)]`
export function buildReadRtBody() {
  return [0, 'INPUTBYTECODE', 'SWAP', 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP'];
}

// `[inIdx(2), hdr(1), len(0)] -> [payload(0)]`
export function buildReadFirstBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'INPUTBYTECODE',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}

// `[inIdx(3), tail(2), hdr(1), len(0)] -> [payload(0)]`
export function buildReadEndBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'SWAP', 'INPUTBYTECODE', 'SIZE', 'ROT', 'SUB', 'SPLIT', 'NIP',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}

// `[acc0, acc1, acc2, inIdx, isW] -> [acc0', acc1', acc2']` (reads OUT48[0..24] if isW==0 else OUT48[24..48])
export function buildAddShardFromInputsBody() {
  return [
    'TOALTSTACK',
    pushPrefix(48), 48, EXTRA.HFN_READ_FIRST, 'INVOKE',
    24, 'SPLIT', 'FROMALTSTACK', 'IF', 'NIP', 'ELSE', 'DROP', 'ENDIF',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
  ];
}

// `[SH(7), w0(6), w1(5), w2(4), zOodOff(3), zOff(2), inA(1), inB(0)] -> [SH(3), w0', w1', w2']`
export function buildAddOodShFromInputsBody(zFullBytes) {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'OVER', 'TOALTSTACK',
    5, 'PICK', 'ROT', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    5, 'PICK', zFullBytes, 'SPLIT', 'DROP', 'ROT', 'SPLIT', 'NIP',
    HFN_M21.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 'FROMALTSTACK', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN_M21.UNP_EF, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 1, EXTRA.HFN_ADD_SHARD, 'INVOKE',
    'FROMALTSTACK', 1, EXTRA.HFN_ADD_SHARD, 'INVOKE',
  ];
}

// Stride-aware SQZ_Q_VERIFY: `[st(5), Q(4), domN(3), stride(2), qUnique(1), map_QB(0)] -> [st'(0)]`
export function buildSqzQVerifyStrideBody() {
  return [
    'SIZE', 5, 'PICK', 'NUMEQUALVERIFY',
    'TOALTSTACK',
    'SIZE', 'DUP', 3, 'PICK', 'MOD', 'NOT', 'VERIFY',
    2, 'PICK', 'DIV', 'DUP', 0, 'GREATERTHAN', 'VERIFY',
    'DUP', 5, 'PICK', 'LESSTHANOREQUAL', 'VERIFY',
    -1, 2, 'PICK',
    'BEGIN',
      4, 'PICK', 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      'DUP', 3, 'ROLL', 'GREATERTHAN', 'VERIFY',
      'SWAP', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 4, 'PICK', 'LESSTHAN', 'VERIFY',
    4, 'ROLL', 'DROP',
    Uint8Array.of(0, 0, 0, 0), 0, new Uint8Array(0),
    'BEGIN',
      'DROP',
      6, 'PICK', Uint8Array.of(2), 'CAT', 'OVER', 1, 'NUM2BIN', 'CAT', 'SHA256', 'DUP', 'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'IF',
          1, 'SPLIT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
          B0, 'CAT', 'BIN2NUM',
          'DUP', 5, 'PICK', 'LESSTHAN', 'VERIFY',
          'SWAP', 4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 8, 'PICK', 'MOD',
          6, 'PICK', 3, 'PICK', 9, 'PICK', 'MUL',
          'SPLIT', 'NIP', 8, 'PICK', 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
          'NUMEQUALVERIFY',
          'SWAP', 1, 'SWAP', 'LSHIFTNUM', 4, 'NUM2BIN',
          3, 'ROLL', 'OR', 'ROT', 'ROT',
        'ELSE',
          'TOALTSTACK', 'TOALTSTACK', 'DROP', new Uint8Array(0),
        'ENDIF',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', '1ADD', 'FROMALTSTACK',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'TOALTSTACK', 'DROP',
    B0, 'CAT', 'BIN2NUM',
    1, 'ROT', 'LSHIFTNUM', '1SUB', 'NUMEQUALVERIFY',
    '2DROP', '2DROP', 'FROMALTSTACK',
  ];
}

// `[st(3), qCount(2), domN(1), stride(0)]` (pops `qStream` from altstack) -> `[st'(0)]`
export function buildVerifyQBody() {
  return [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'PICK', 'MUL', 'SPLIT',
    4, 'PICK', 'SPLIT', 'TOALTSTACK',
    FN_M21.SQZ_Q_VERIFY, 'INVOKE',
  ];
}

// `[qSlice(2), wInv(1), stride(0)] -> [qSlice(0)]` (pushes `[-1, ybi_0..ybi_{k-1}]` on altstack)
export function buildPushYbiBody() {
  return [
    'SWAP', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    8, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW_DOM, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',
  ];
}

// `[len2(4), sibPadA(3), TA(2), sibPadB(1), TB(0)] -> [sibsA(1), sibsB(0)]`
export function buildUnpackSibs2Body() {
  return [
    'OVER', 'SIZE', 'NIP', 'OVER', 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', 3, 'PICK', 'NUMEQUALVERIFY',
    'ROT', 'DUP', 'TOALTSTACK', 'ADD',
    3, 'ROLL', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'ROT', 'LESSTHANOREQUAL', 'VERIFY',
    'FROMALTSTACK',
    '2DUP', 'GREATERTHANOREQUAL', 'IF',
      'SUB', 'SPLIT', ...assertAllZero,
    'ELSE',
      'DROP', 'SWAP', ...assertAllZero,
      'SPLIT', ...assertAllZero,
      new Uint8Array(0),
    'ENDIF',
  ];
}

// `[leaves(3), qSlice(2), leafBytes(1), stride(0)] -> [leavesExact(1), qSlice(0)]`
export function buildSliceLeavesBody() {
  return [
    2, 'PICK', 'SIZE', 'NIP', 'SWAP', 'DIV', 'MUL',
    'ROT', 'SWAP', 'SPLIT',
    ...assertAllZero,
    'SWAP',
  ];
}

// `[sibsA(7), sibsB(6), rt32(5), treeH(4), leavesAll(3), qAll(2), leafBytes(1), stride(0)] -> []`
export function buildMerkleVerifyBody() {
  return [
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',
    EXTRA.HFN_SLICE_LEAVES, 'INVOKE',
    new Uint8Array(0), 'ROT', 'ROT',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK',
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 4, 'SPLIT', 'DROP', 'TOALTSTACK',
      'SPLIT', 'TOALTSTACK',
      'SHA256', 'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', 'CAT', 'ROT', 'SWAP', 'CAT',
      'SWAP', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', '2DROP',
    4, 'ROLL', 4, 'ROLL',
    FN_M21.MERKLE_PRUNED, 'INVOKE',
  ];
}

// `[leaves(1), leafBytes(0)]` -> `["", lv_{k-1}, ybi_{k-1}, ..., lv_0, ybi_0]`
export function buildPairLeavesBody() {
  return [
    'TOALTSTACK', new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SUB', 'SPLIT',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
  ];
}

// `[alphasBlob(0)] -> [R_0, R_1, R_2, ...]`
export function buildUnpackColskBody() {
  return [
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  ];
}

// `[remPhead(6), st(5), cl0(4), cl1(3), cl2(2), th(1), K(0)] -> [remPhead'(5), st'(4), cl0'..cl2', alphas(0)]`
export function buildScWhirFoldBody() {
  return [
    '1SUB', 'TOALTSTACK',
    1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    0, 'SWAP', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
  ];
}

// `[OUT24(1), SH(0)] -> []`: folds all `Q0` Tree_pre K=3 base leaves and verifies `== OUT24`.
export function buildTpreFoldBody({readT0pAll, sharedPrefLen, gamma0Off, wPreInv, inv8, leafPreBytes}) {
  return [
    ...readT0pAll(), 'SWAP',
    'DUP', sharedPrefLen, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'SWAP', ...sliceExactLeaves(leafPreBytes, 4),
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    1, 'PICK', gamma0Off, HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    inv8, 'MUL', FN_M21.CANON17, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK',
    wPreInv, 4, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    'DROP',
    72, 'SPLIT', 'DROP', 'SWAP',
    leafPreBytes, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    0, 'TOALTSTACK',
    'DEPTH', 2, 'SUB', 'ROLL',
    24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    'BEGIN',
      6, 'ROLL', 6, 'ROLL',
      EXTRA.FOLD_T0_BASE_K3, 'INVOKE',
      FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      '2DUP', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',
      'ROT', FN_M21.MULE_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      5, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN_M21.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    'FROMALTSTACK', 'EQUALVERIFY',
  ];
}

// Shared `ROLE_GKR4` builder (parameterized by tail item check & `gkrOutBytes`)
export function buildRoleGkr4({initStPre, rtWIn0Off, gkrMeta, gkrOutBytes, readPub96, tailCheckOps, depth}) {
  return asm(
    'DEPTH', depth, 'NUMEQUALVERIFY',
    ...tailCheckOps,
    'DUP', 'SIZE', 'NIP', gkrOutBytes, 'NUMEQUALVERIFY',
    'TOALTSTACK',
    'SWAP', 'DUP', 'SHA256', gkrMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',
    initStPre, ...readProofRoot(rtWIn0Off), FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    'ROT',
    GFN.GKR4_VERIFY, 'INVOKE',
    'CAT', 'CAT', 'CAT',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// Shared `ROLE_AIR` builder (parameterized by tail item checks & `zFullBytes`/`rZcBytes`/`alphaAirOff`)
export function buildRoleAir({
  initStPre, rtWIn0Off, airMeta, readPub96, readHeadShared, readGkrOut,
  zFullBytes, rZcBytes, alphaAirOff, tailCheckOps, depth,
}) {
  return asm(
    'DEPTH', depth, 'NUMEQUALVERIFY',
    ...tailCheckOps,
    'DUP', 'SIZE', 'NIP', AIR_OUT_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', PLONK_OUT_EVALS_BYTES, 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SHA256', airMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',
    ...readHeadShared(),
    'DUP', zFullBytes, 'SPLIT', 'NIP', rZcBytes, 'SPLIT', 'DROP',
    ...readGkrOut(), 32, 'SPLIT', 'NIP', rZcBytes, 'SPLIT',
    24, 'SPLIT', 'NIP',
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'TOALTSTACK',
    initStPre, ...readProofRoot(rtWIn0Off), FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',
    ...pk17,
    FN_M21.P_PK, 'INVOKE', '1SUB', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'SWAP', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    'NIP', 'SWAP',
    4, 'ROLL', ...slice24(alphaAirOff),
    'ROT', 'CAT', 'SWAP', 'CAT', 'FROMALTSTACK', 'CAT',
    3, 'ROLL', 'SWAP',
    AIR_ENTRY_ID, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// =========================================================================
// BFS Reachability Tree-Shaker, Compactor, & Witness-Assembly Helpers
// =========================================================================

/**
 * BFS reachability tree-shaker over CashVM `OP_DEFINE` + `OP_INVOKE` edges.
 * Starts from every static `INVOKE` target in `dispatchBytes`, explicit `roots`, and `extraBlobs`,
 * traverses `INVOKE` edges across all defined bodies, and keeps ONLY reachable defs in original order.
 */
export function treeShakeDefs(rawDefsBytes, dispatchBytes = new Uint8Array(0), {roots = [], extraBlobs = []} = {}) {
  const {defs} = parseProgramDefs(rawDefsBytes);
  const defMap = new Map(defs.map((d) => [d.id, d.body]));
  const scanInvokes = (toks, out) => {
    for (let i = 1; i < toks.length; i++) {
      if (toks[i].op === OP.INVOKE && toks[i - 1].pushVal !== null) {
        const id = vmBytesToInt(toks[i - 1].pushVal);
        if (id !== null && defMap.has(id)) out.add(id);
      }
    }
  };
  const visited = new Set();
  for (const r of roots) if (defMap.has(r)) visited.add(r);
  scanInvokes(tokenize(dispatchBytes), visited);
  for (const blob of extraBlobs) {
    const parsed = parseProgramDefs(blob);
    for (const d of parsed.defs) scanInvokes(d.body, visited);
    scanInvokes(parsed.tail, visited);
  }
  const queue = [...visited];
  while (queue.length > 0) {
    const cur = queue.pop();
    const body = defMap.get(cur);
    if (!body) continue;
    const nexts = new Set();
    scanInvokes(body, nexts);
    for (const n of nexts) {
      if (!visited.has(n)) {
        visited.add(n);
        queue.push(n);
      }
    }
  }
  const kept = defs.filter((d) => visited.has(d.id));
  const keptIds = kept.map((d) => d.id);
  const keptBytes = Uint8Array.from(
    kept.flatMap((d) => [...asm(Uint8Array.from(d.body.flatMap((t) => [...t.bytes])), d.id, 'DEFINE')]),
  );
  return {kept, keptIds, keptBytes, droppedCount: defs.length - kept.length};
}

export function compactCoreBlob(mappedFull, coreIdMap, hotFreezeOrig, maxCodeLen, label) {
  const pinnedIds = new Set([...coreIdMap.values(), ...LOCAL_ONE_BYTE_POOL, -1, -2, -3]);
  const frozenOrigIds = new Set(hotFreezeOrig.map((id) => coreIdMap.get(id)).filter((x) => x !== undefined));
  const res = compactProgramV2(mappedFull, {
    pinnedIds,
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool: [],
    frozenOrigIds,
    mode: 'size',
    minSave: 2,
    maxOutlines: 220,
    skipLoops: false,
  });
  const parsedCmp = parseProgramDefs(res.bytecode);
  const origMappedSet = new Set(coreIdMap.values());
  const fixMap = new Map();
  let negId = -27;
  const usedAfter = new Set([...origMappedSet, ...LOCAL_ONE_BYTE_POOL, -1, -2, -3]);
  for (const d of parsedCmp.defs) {
    if (!origMappedSet.has(d.id)) {
      while (usedAfter.has(negId)) negId--;
      fixMap.set(d.id, negId);
      usedAfter.add(negId);
      negId--;
    }
  }
  const blob = fixMap.size > 0 ? remapExternalCalls(res.bytecode, fixMap) : res.bytecode;
  if (blob.length > maxCodeLen) {
    throw new Error(`${label} blob ${blob.length} B > ${maxCodeLen} B (raw ${mappedFull.length} B)`);
  }
  return {
    blob,
    rawBytes: mappedFull.length,
    compactedBytes: blob.length,
    savedBytes: mappedFull.length - blob.length,
    outlinesAdded: res.outlinesAdded,
  };
}

export function parseProgHash(progHash, callerLabel = 'buildProgram') {
  if (!progHash) {
    throw new Error(
      `${callerLabel}: \`progHash\` (40-byte PROG_HASH_GL16 or 80-char hex) is REQUIRED to pin the allowed RISC-V ELF!`,
    );
  }
  const bytes = typeof progHash === 'string'
    ? Uint8Array.from(Buffer.from(progHash.replace(/^0x/i, ''), 'hex'))
    : Uint8Array.from(progHash);
  if (bytes.length !== PROG_HASH_BYTES) {
    throw new Error(`${callerLabel}: progHash must be ${PROG_HASH_BYTES} bytes (got ${bytes.length})`);
  }
  return bytes;
}

export function splitPadSibs2(sibsBuf, targetA, targetB) {
  const maxTot = targetA + targetB;
  if (sibsBuf.length > maxTot) {
    throw new Error(`sibs length ${sibsBuf.length} exceeds targetA+targetB=${maxTot}`);
  }
  const full = new Uint8Array(maxTot);
  full.set(sibsBuf, 0);
  return {
    len2: u16le(sibsBuf.length / 32),
    sibPadA: full.subarray(0, targetA),
    sibPadB: full.subarray(targetA, maxTot),
  };
}

export function padExact(buf, len) {
  if (buf.length === len) return buf;
  if (buf.length > len) throw new Error(`leaf chunk ${buf.length} > ${len}`);
  const out = new Uint8Array(len);
  out.set(buf, 0);
  return out;
}

export function unshardedDfsSibs(treeH, leavesAll, sibAll, qUnique) {
  const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
  const s = shardPrunedMultiproof(treeH, allPairs, sibAll, qUnique);
  return Uint8Array.from(Buffer.concat(s.subSibs));
}

export function computeOut48(wGen, leavesAll, qUnique, gamma, zNext, mNext, lo, hi) {
  let gp = efSq(gamma);
  for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
  let sumS = efZero(), sumW = efZero();
  for (let j = lo; j < hi; j++) {
    sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
    const eqV = evalEqJS(powVecBase(fPow(wGen, qUnique[j]), mNext), zNext);
    sumW = efAdd(sumW, efMul(gp, eqV));
    gp = efMul(gp, gamma);
  }
  return Uint8Array.from(Buffer.concat([encodeEF(sumS), encodeEF(sumW)]));
}

export function computeOut24Pre(leavesAll, gamma) {
  let gp = efSq(gamma), sumS = efZero();
  for (let j = 0; j < leavesAll.length; j++) {
    sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
    gp = efMul(gp, gamma);
  }
  return encodeEF(sumS);
}

export function concatLeaves(leavesAll, lo, hi) {
  return Uint8Array.from(Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw)));
}
