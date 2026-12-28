// Complete End-to-End 1-Transaction, 10-Input `~94.2 KB` Standard BCH-2026 CashVM Verifier
// for 1-Hop `L0a/L0b (RV32IM) -> On-Chain L1_PLONK (32,768 x 32w + 8p)` (`128.21 b` conservative [BCIKS20] Johnson!):
//   - Outer 2-Tree Batched SHA256-WHIR (`M_w = 20`, `M_pre = 18`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//     `ds = [2, 1]`, `H = [25, 24, 23]`, `Q = [21, 16, 13]`, `M_FINAL = 7` = `128 EFs = 3,072 B`, `pow <= 28`)
//   - Zero-duplication unsharded pruned Merkle multiproofs across ALL 4 trees (`-2,272 B` vs 2-shard!)
//   - Reuses 100% bit-exact Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, `7,344 B` proof)
//   - Full 160-constraint `L1_PLONK` AIR + 4-frac GKR-LogUp leaf (`l1_plonk_air_cashvm.mjs`, on-chain `RC_AT(idx)`)
//   - Immutable universal `RT_PRE` + 100% universal `blob1` (`CODE_CORE`) shared by ALL `L0a`/`L0b` guest ELFs
//   - On-chain `PROG_HASH_GL16` (`40 B`) pinned directly in bare-P2S `R` (`120 B <= 201 B`; `133 B` w/ `{bindNftCommitment: true}`)
//     + `exit_code == 0` enforced in `ROLE_HEAD` + CashToken NFT+FT `CTX` bound into `PubStmtBytes[96..128]`
//   - `0 B` dummy padding, `0 B` malleability, `sizeConstant: true` (worst-case unsharded `maxSibs` layout!)
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {ctxCode} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, INV_2, sha256, u32le, encodeEF, efMul,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN_M21, HFN_M21, HOT_GLOBAL_ORDER, GKR4_CORE_IMPORTS, INV_32, INV_16,
  maxSibs, buildCoreDefsM21, buildRecCoreOpsDefsM21, adaptGkr4BlobForCore,
} from './lib/outer_kernels_m21.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls,
} from './lib/compact_v2.mjs';
import {gkr4Geometry} from './lib/gkr4_cashvm.mjs';
import {
  L1P_LOG_ROWS, L1P_N_COLS_W, L1P_N_COLS_P,
  PLONK_K_W, PLONK_K1, PLONK_K2, PLONK_M1, PLONK_M2, PLONK_M_FINAL,
  PLONK_FINAL_POLY_BYTES, PLONK_TREE0_H, PLONK_TREE1_H, PLONK_TREE2_H,
  PLONK_LEAF_W_BYTES, PLONK_LEAF_PRE_BYTES, PLONK_LEAF1_BYTES, PLONK_LEAF2_BYTES,
  PLONK_Q0, PLONK_Q1, PLONK_Q2, PLONK_OUT_EVALS_BYTES,
  INV_8, W30_INV, W28_INV, W27_INV, W25, W24,
  PLONK_PROD_CFG,
  domainHeaderPlonk, parseOuterPlonkProof,
  buildL1PlonkAirBlob, buildFoldT0BaseK3Ops, buildEvalW0PlonkOps,
  buildPackFp128Ops, buildFinalEval128Ops,
} from './lib/l1_plonk_air_cashvm.mjs';
import {
  B0, pk17, pk24To17, u24le, encLen,
  PROG_HASH_BYTES, PUB96_BYTES, AIR_OUT_BYTES, AIR_ENTRY_ID,
  NFT_COMMITMENT_BIND_OPS, AIR_CORE_IMPORTS, EXTRA,
  buildHeadOffsets, readFirstPush, readLastPush, readFromEnd, readProofRoot, slice24, sliceExactLeaves,
  buildReadRtBody, buildReadFirstBody, buildReadEndBody, buildAddShardFromInputsBody,
  buildAddOodShFromInputsBody, buildSqzQVerifyStrideBody, buildVerifyQBody, buildPushYbiBody,
  buildUnpackSibs2Body, buildSliceLeavesBody, buildMerkleVerifyBody, buildPairLeavesBody,
  buildUnpackColskBody, buildScWhirFoldBody, buildTpreFoldBody, buildRoleGkr4, buildRoleAir,
  treeShakeDefs, compactCoreBlob, parseProgHash, splitPadSibs2, padExact,
  unshardedDfsSibs, computeOut48, computeOut24Pre, concatLeaves,
} from './lib/plonk_tx_shared.mjs';

export {PROG_HASH_BYTES, PUB96_BYTES, AIR_OUT_BYTES};

const INV2_EF24 = encodeEF([INV_2, 0n, 0n]);

// Canonical immutable `RT_PRE` commitments (bit-for-bit identical for `fib`, `rollup`, and ALL `L0a` ELFs!)
export const RT_PRE_PROD_HEX = '0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee';
export const RT_PRE_DEV8_HEX = 'f5bd204bd45e381187440955b1c22e1154c81f4bb7ddd788012ecaa8e1a2b5bc';

// Canonical 40-byte `PROG_HASH_GL16` commitments for compiled RV32IM guest ELFs (pinned in bare-P2S `R`!)
export const PROG_HASH_ROLLUP_HEX = 'b482a5539baf795190d11c10d95aadfd9d4e0c2100bba61581a70a4ab766268f6e2c6778107c8b35';
export const PROG_HASH_FIB_HEX    = 'e51db4ae603b7588373c618f8a619694626d3a3ce924e457df0336483493e544321944692cebe362';

// Stage 3B (8K-cycle RV32IM mode): its own `RT_PRE` and program hashes
export const RT_PRE_3B_PROD_HEX = '0b2dfce01baa2210e0214a6b5bbe0cc42c4b59fe13e52c4452c9e872f74a56d0';
export const RT_PRE_3B_DEV8_HEX = '0419f01f40d2141fb3376ef5ec9a5d53c45bf7950703ed6678780457ec20e4a2';
export const PROG_HASH_3B_HEX = Object.freeze({
  sha256: 'f8b2ad09534ce26204c1cd6600dcac5b0b4e368dd7f808fdb76b12008a51d7cd5e0ced126fdc3bb8',
  rust_sha256: '046596e11fef540587a5706d904301f3228c12ffc00e41ec9c99599dca3f17d74855e9f0f8a81645',
  rust_rollup_compact: '402b0a58b7891d94957dde01612c0b5de976ee72b0b9d7f0b65228dab94d50642c34d374bcd5c4fe',
});

// Stage 3B-P2 (8K-row RV32IM + native `SYSCALL_POSEIDON2_COMPRESS` precompile, 256 calls)
export const RT_PRE_3B_P2_PROD_HEX = 'f5cfa0e06f06185c8ee8254da11035c137857656d9fd0c6876199f54da24a0d8';
export const RT_PRE_3B_P2_DEV8_HEX = 'c2840816b82425fac2b9d5f0528d5bcf9e07944fe856cec0acfaacad0bd872ad';
export const PROG_HASH_3B_P2_HEX = Object.freeze({
  rust_rollup_p2: '29002712c4bc1aa37c46d3dc6b2d7978a18619c5c4b4105697df7134bf8625d9f9b4f3b6066fb7c6',
  rust_rollup_pq_signed: '4477de98ec88fb5df41c67670364ebf726479088d255f60690d364e5aa6476cd1ed9aa2e2f4717fd',
});

export const N_INPUTS = 10;
export const INPUT_LABELS = Object.freeze([
  'HEAD', 'CODE_CORE', 'GKR4(L=15)', 'L1_PLONK_AIR',
  'TREE_W_0(7+M)', 'TREE_W_1(14)',
  'TREE1_0(8+M)', 'TREE1_1(8)+PM',
  'TREE2_0(7+M)', 'TREE2_1(6)+PF',
]);

export const SHARED_PREF_LEN = 1392; // zFull(480) + rZc(360) + rSh(360) + 8 EFs(192)
export const AUX_OUT_BYTES = 120;    // aux24_w(24) || sigma_next(24) || t_val(24) || sigma_col_w(24) || sigma_col_p(24)
export const GKR_OUT_BYTES = 440;    // st_after_gkr(32) || r_leaf(360) || gkr_final_claim(24) || lam_final(24)
export const GKR4_PROOF_BYTES = gkr4Geometry(L1P_LOG_ROWS).proofBytes; // 7,344 B

// Exact leaf folding splits & mathematical worst-case UNSHARDED pruned Merkle sibling targets:
//   Tree_w   (H=25, Q=21): 431 sibs = 13,792 B = 7,552 B (IN 4) + 6,240 B (IN 5)
//   Tree_pre (H=25, Q=21): 431 sibs = 13,792 B = 6,720 B (IN 7) + 7,072 B (IN 9)
//   Tree1    (H=24, Q=16): 320 sibs = 10,240 B = 8,640 B (IN 6) + 1,600 B (IN 8)
//   Tree2    (H=23, Q=13): 250 sibs =  8,000 B (single chunk on IN 8!)
export const Q0_SPLIT = 7;
export const Q1_SPLIT = 8;
export const Q2_SPLIT = 7;

export const T0_SIB_TOT = maxSibs(PLONK_TREE0_H, PLONK_Q0) * 32; // 13,792 B (431 sibs)
export const T1_SIB_TOT = maxSibs(PLONK_TREE1_H, PLONK_Q1) * 32; // 10,240 B (320 sibs)
export const T2_SIB_TOT = maxSibs(PLONK_TREE2_H, PLONK_Q2) * 32; //  8,000 B (250 sibs)

export const T0_W_SIB_A   = 7552;
export const T0_W_SIB_B   = T0_SIB_TOT - T0_W_SIB_A;   // 6,240 B
export const T0_PRE_SIB_A = 6720;
export const T0_PRE_SIB_B = T0_SIB_TOT - T0_PRE_SIB_A; // 7,072 B
export const T1_SIB_A     = 8640;
export const T1_SIB_B     = T1_SIB_TOT - T1_SIB_A;     // 1,600 B

const T0W0_ALL_BYTES = Q0_SPLIT * PLONK_LEAF_W_BYTES;              // 1,792 B on IN 0
const T0W1_ALL_BYTES = (PLONK_Q0 - Q0_SPLIT) * PLONK_LEAF_W_BYTES; // 3,584 B on IN 5
const T0P_ALL_BYTES  = PLONK_Q0 * PLONK_LEAF_PRE_BYTES;            // 1,344 B on IN 1
const T1_0_LA_BYTES  = 3 * PLONK_LEAF1_BYTES;                      // 1,152 B on IN 2
const T1_0_LB_BYTES  = (Q1_SPLIT - 3) * PLONK_LEAF1_BYTES;         // 1,920 B on IN 3
const T1_1_ALL_BYTES = (PLONK_Q1 - Q1_SPLIT) * PLONK_LEAF1_BYTES;  // 3,072 B on IN 7
const T2_0_LA_BYTES  = 5 * PLONK_LEAF2_BYTES;                      // 1,920 B on IN 4
const T2_0_LB_BYTES  = (Q2_SPLIT - 5) * PLONK_LEAF2_BYTES;         //   768 B on IN 6
const T2_1_ALL_BYTES = (PLONK_Q2 - Q2_SPLIT) * PLONK_LEAF2_BYTES;  // 2,304 B on IN 9

// Declarative 10-input slot manifest (single source of truth for cross-input readers!)
export const TX_SLOTS = Object.freeze({
  pub96:    {inIdx: 0, pos: 'first', len: PUB96_BYTES},
  t0w0:     {inIdx: 0, pos: 'last',  len: T0W0_ALL_BYTES},
  auxOut:   {inIdx: 1, pos: 'fromEnd', len: AUX_OUT_BYTES, after: encLen(T0P_ALL_BYTES)},
  t0p:      {inIdx: 1, pos: 'last',  len: T0P_ALL_BYTES},
  gkrOut:   {inIdx: 2, pos: 'fromEnd', len: GKR_OUT_BYTES, after: encLen(T1_0_LA_BYTES)},
  t1_0_La:  {inIdx: 2, pos: 'last',  len: T1_0_LA_BYTES},
  outEvals: {inIdx: 3, pos: 'fromEnd', len: PLONK_OUT_EVALS_BYTES, after: encLen(AIR_OUT_BYTES) + encLen(PLONK_FINAL_POLY_BYTES) + encLen(T1_0_LB_BYTES)},
  airOut:   {inIdx: 3, pos: 'fromEnd', len: AIR_OUT_BYTES, after: encLen(PLONK_FINAL_POLY_BYTES) + encLen(T1_0_LB_BYTES)},
  aFinal:   {inIdx: 3, pos: 'fromEnd', len: PLONK_FINAL_POLY_BYTES, after: encLen(T1_0_LB_BYTES)},
  t1_0_Lb:  {inIdx: 3, pos: 'last',  len: T1_0_LB_BYTES},
  t2_0_La:  {inIdx: 4, pos: 'last',  len: T2_0_LA_BYTES},
  sibsW_B:  {inIdx: 5, pos: 'fromEnd', len: T0_W_SIB_B, after: encLen(T0W1_ALL_BYTES)},
  t0w1:     {inIdx: 5, pos: 'last',  len: T0W1_ALL_BYTES},
  t2_0_Lb:  {inIdx: 6, pos: 'last',  len: T2_0_LB_BYTES},
  t1_1:     {inIdx: 7, pos: 'last',  len: T1_1_ALL_BYTES},
  sibsT1_B: {inIdx: 8, pos: 'last',  len: T1_SIB_B},
  tpOut24:  {inIdx: 9, pos: 'first', len: 24},
  sibsPreB: {inIdx: 9, pos: 'fromEnd', len: T0_PRE_SIB_B, after: encLen(T2_1_ALL_BYTES)},
  t2_1:     {inIdx: 9, pos: 'last',  len: T2_1_ALL_BYTES},
});

const readSlot = (s) => (
  s.pos === 'first' ? readFirstPush(s.inIdx, s.len)
    : s.pos === 'last' ? readLastPush(s.inIdx, s.len)
    : readFromEnd(s.inIdx, s.len, s.after)
);
const readPub96      = () => readSlot(TX_SLOTS.pub96);
const readAuxOut     = () => readSlot(TX_SLOTS.auxOut);
const readT0pAll     = () => readSlot(TX_SLOTS.t0p);
const readGkrOut     = () => readSlot(TX_SLOTS.gkrOut);
const readOutEvals   = () => readSlot(TX_SLOTS.outEvals);
const readAirOut     = () => readSlot(TX_SLOTS.airOut);
const readAFinal     = () => readSlot(TX_SLOTS.aFinal);
const readHeadShared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];
const IN0_TAIL_BYTES = encLen(T0W0_ALL_BYTES);

export function headOffsetsPlonk(cfg) {
  return buildHeadOffsets(cfg, {
    logRows: L1P_LOG_ROWS, kW: PLONK_K_W, k1: PLONK_K1, k2: PLONK_K2, mFinal: PLONK_M_FINAL,
  });
}

// Helper for ROLE_HEAD WHIR Round 0 & Round 1 OOD + Query + Gamma + 2-Shard sumS:
//   Stack in:  [SH(10), rem(9), st(8), c0(7), c1(6), c2(5), offZ(4), qTh(3), qCnt(2), str(1), inA(0)]
//              (alt top: [qStream])
//   Stack out: [SH(3), c0'(2), c1'(1), c2'(0)] (alt top->bot: [rem', st', qStream'])
function buildWhirOodQBody() {
  return [
    9, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    9, 'ROLL', 'SWAP', FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    10, 'PICK', 7, 'PICK', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
    'SWAP', 'OVER', FN_M21.OBS, 'INVOKE',
    5, 'ROLL', 'DUP', 'IF',
      'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', 'SWAP', FN_M21.CHK_POW, 'INVOKE',
    'ELSE', 'DROP', 'ENDIF',
    'FROMALTSTACK', 'SWAP',
    5, 'ROLL',
    1, 6, 'PICK', 21, 'ADD', 'LSHIFTNUM',
    6, 'ROLL',
    EXTRA.HFN_VERIFY_Q, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE',
    12, 'PICK', 9, 'ROLL', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK',
    FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', 0, EXTRA.HFN_ADD_SHARD, 'INVOKE',
    'FROMALTSTACK', '1ADD', 0, EXTRA.HFN_ADD_SHARD, 'INVOKE',
  ];
}

// =========================================================================
// Role Builders (all use raw FN_M21 / HFN_M21 / EXTRA IDs, then remapped via coreIdMap!)
// =========================================================================

// ROLE_HEAD (IN 0): [pub96(3), proofHead(2), SHARED(1), T0w0_All(0)]
function buildRoleHead(cfg, off) {
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const chkSh = (shD, offB, lenB) => (
    lenB === 24
      ? [shD, 'PICK', ...slice24(offB), 'EQUALVERIFY']
      : [shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY']
  );
  const ops = [];

  ops.push(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0W0_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', PUB96_BYTES, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 48, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', new Uint8Array(4), 'EQUALVERIFY',
  );

  // 1. Skip rt_w (32 B), read GKR_OUT (IN 2) -> set st = st_after_gkr
  ops.push(
    'SWAP', 32, 'SPLIT', 'TOALTSTACK', 'DROP',
    ...readGkrOut(),
    32, 'SPLIT', 360, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    'TOALTSTACK',
  );

  // 2. 15-Round Deg-9 Zerocheck (`L1_PLONK` AIR + 4-frac GKR4 Leaf)
  ops.push(
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(2, 1200, 24),
    FN_M21.SQZ_EF, 'INVOKE', ...pk17, 'TOALTSTACK',
    new Uint8Array(0), L1P_LOG_ROWS,
    'BEGIN',
      'ROT', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE',
    'OVER', FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    off.zcLen, 'SPLIT', 'TOALTSTACK',
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    L1P_LOG_ROWS, 'SWAP', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN_M21.SC_DEG9, 'INVOKE',
    'DUP', ...chkSh(7, 480, 360),
    5, 'ROLL', 'DROP',
    4, 'ROLL', ...readOutEvals(), FN_M21.OBS, 'INVOKE', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN_M21.EVAL_EQ, 'INVOKE',
    ...readAirOut(), 24, 'SPLIT',
    ...pk24To17, 'FROMALTSTACK', HFN_M21.MULE_RAW, 'INVOKE',
    'ROT', 'ROT', ...pk24To17, HFN_M21.MULE_RAW, 'INVOKE',
    'ADD', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
  );

  // 3. 15-Round Deg-2 Shift Sumcheck (`w_next[0..16]`)
  ops.push(
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1224, 24),
    ...readAuxOut(),
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    4, 'ROLL', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE',
    0, L1P_LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    ...chkSh(6, 840, 360),
    4, 'ROLL', 48, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'OVER', FN_M21.OBS, 'INVOKE', 'TOALTSTACK',
    24, 'SPLIT', 'TOALTSTACK',
    'DUP', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK', 2, 'ROLL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // 4. Initial 2-Tree Batched WHIR Claim
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1248, 24),
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1272, 24),
    ...pk17, 'TOALTSTACK',
    FN_M21.SQZ_EF, 'INVOKE',
    ...pk17,
    'DUP', 'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    ...pk24To17, 'TOALTSTACK',
    ...pk24To17, 'TOALTSTACK',
    ...pk24To17, 2, 'PICK', HFN_M21.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'ADD', FN_M21.CANON17, 'INVOKE',
    'TOALTSTACK',
    HFN_M21.UNP_PK_CANON, 'INVOKE', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    'ADD', FN_M21.CANON17, 'INVOKE',
    'SWAP', 'TOALTSTACK',
    HFN_M21.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    'ADD', FN_M21.CANON17, 'INVOKE',
    FN_M21.UNPK_SK, 'INVOKE',
    5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK',
  );

  const verifyNextQ = (qCount, treeH, stride) => [qCount, 1 << treeH, stride, EXTRA.HFN_VERIFY_Q, 'INVOKE'];

  // 5. WHIR Round 0 (`K_w = 5`, `Q0 = 21`, `H = 25`; `Tree_w = IN 4,5`, `Tree_pre = IN 9`)
  ops.push(
    th(cfg.foldPow[0]), PLONK_K_W, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 0, 120),
    1296, th(cfg.queryPow[0]), PLONK_Q0, 4, 4, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    4, 'PICK', 72, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    4, 'PICK', 96, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    ...readSlot(TX_SLOTS.tpOut24), ...pk24To17,
    FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 6. WHIR Round 1 (`K1 = 4`, `Q1 = 16`, `H = 24`; `Tree1 = IN 6,7`)
  ops.push(
    th(cfg.foldPow[1]), PLONK_K1, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 120, 96),
    1344, th(cfg.queryPow[1]), PLONK_Q1, 3, 6, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 7. WHIR Round 2 (`K2 = 4`, `Q2 = 13`, `H = 23`) + `a_final (3,072 B from IN 3)` + Final 7-rd SC
  ops.push(
    th(cfg.foldPow[2]), PLONK_K2, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 216, 96),
    3, 'ROLL', ...readAFinal(), FN_M21.OBS, 'INVOKE',
    0, PLONK_M_FINAL, 6, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    ...chkSh(6, 312, 168),
    ...(cfg.queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(cfg.queryPow[2]), FN_M21.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(PLONK_Q2, PLONK_TREE2_H, 3), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    FN_M21.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  return asm(...ops);
}

// ROLE_CODE_CORE (IN 1): [blob1(2), AUX_OUT(120B)(1), T0p_All(1344B)(0)]
function buildRoleCodeCore() {
  const ops = [
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0P_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AUX_OUT_BYTES, 'NUMEQUALVERIFY',
    'NIP',
    ...readOutEvals(),
    ...readHeadShared(),

    // 1. aux24_w = EVAL_FINAL_MLE(a_final, alphas_fin) * W_FINAL_V
    'DUP', 480, 'SPLIT', 'DROP',
    1, 'PICK', 480, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    2, 'PICK', 840, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    3, 'PICK', ...slice24(1248),
    4, 'PICK', ...slice24(1224),
    5, 'PICK', ...slice24(1272),
    FN_M21.EVAL_W0_M21, 'INVOKE',
    1296, 120, 4, 5, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    1344, 216, 6, 7, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    ...readAFinal(),
    4, 'PICK', 312, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN_M21.EVAL_FINAL_MLE, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE', 'TOALTSTACK',

    // 2. sigma_next = HORNER_BLOB_CANON(w_next_eval(384B), COLSK(beta_sh))
    1, 'PICK', (L1P_N_COLS_W + L1P_N_COLS_P) * 24, 'SPLIT', 'NIP',
    1, 'PICK', ...slice24(1224), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 3. t_val = EVAL_SHIFT_T(r_zc, r_sh)
    'DUP', 480, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    1, 'PICK', 840, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    FN_M21.EVAL_SHIFT_T, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 4 & 5. sigma_col_w & sigma_col_p
    'DUP', ...slice24(1248), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    4, 'PICK', L1P_N_COLS_W * 24, 'SPLIT', 'DROP',
    3, 'PICK', 3, 'PICK', 3, 'PICK',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
    4, 'ROLL', L1P_N_COLS_W * 24, 'SPLIT', 'NIP', L1P_N_COLS_P * 24, 'SPLIT', 'DROP',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
    'NIP', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

// ROLE_T01 (IN 4, 5: Tree_w H=25, K=5, M1=15; IN 6, 7: Tree1 H=24, K=4, M2=11; IN 7 also verifies Tree_pre Merkle!)
function buildRoleTreeWAnd1(off, rtPre) {
  const isT0 = ['INPUTINDEX', 6, 'LESSTHAN'];
  const isFirst = ['INPUTINDEX', 2, 'MOD', 'NOT'];
  const ops = [
    ...readHeadShared(),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'ENDIF',
    'TOALTSTACK', 'TOALTSTACK',

    ...isFirst, 'IF',
      'DEPTH', 4, 'NUMEQUALVERIFY',
      3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
      ...isT0, 'IF',
        'SIZE', T2_0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
        T0_W_SIB_A, ...readSlot(TX_SLOTS.sibsW_B), T0_W_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        ...readSlot(TX_SLOTS.t0w0),
        'DUP', ...readSlot(TX_SLOTS.t0w1), 'CAT',
      'ELSE',
        'SIZE', T2_0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
        T1_SIB_A, ...readSlot(TX_SLOTS.sibsT1_B), T1_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        ...readSlot(TX_SLOTS.t1_0_La), ...readSlot(TX_SLOTS.t1_0_Lb), 'CAT',
        'DUP', ...readSlot(TX_SLOTS.t1_1), 'CAT',
      'ENDIF',
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...isT0, 'IF',
        ...readProofRoot(off.rtWIn0Off), PLONK_TREE0_H, 3, 'ROLL', 3, 'ROLL', PLONK_LEAF_W_BYTES, 4,
      'ELSE',
        ...readProofRoot(off.rt1In0Off), PLONK_TREE1_H, 3, 'ROLL', 3, 'ROLL', PLONK_LEAF1_BYTES, 3,
      'ENDIF',
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      ...isT0, 'IF', Q0_SPLIT * 4, 'ELSE', Q1_SPLIT * 3, 'ENDIF', 'SPLIT', 'DROP',
      0, 'TOALTSTACK',
    'ELSE',
      ...isT0, 'IF',
        'DEPTH', 3, 'NUMEQUALVERIFY',
        2, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T0W1_ALL_BYTES, 'NUMEQUALVERIFY',
        'SWAP', 'SIZE', T0_W_SIB_B, 'NUMEQUALVERIFY', 'DROP',
      'ELSE',
        'DEPTH', 4, 'NUMEQUALVERIFY',
        3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T1_1_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T0_PRE_SIB_A, ...readSlot(TX_SLOTS.sibsPreB), T0_PRE_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        rtPre, PLONK_TREE0_H, ...readT0pAll(),
        'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
        SHARED_PREF_LEN, 'SPLIT', 'NIP',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        PLONK_LEAF_PRE_BYTES, 4, EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
        'FROMALTSTACK',
      'ENDIF',
      'FROMALTSTACK', 'FROMALTSTACK',
      ...isT0, 'IF', Q0_SPLIT * 4, 'SPLIT', 'NIP', Q0_SPLIT, 'ELSE', Q1_SPLIT * 3, 'SPLIT', 'NIP', Q1_SPLIT, 'ENDIF',
      'TOALTSTACK',
    'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'SWAP',
    ...isT0, 'IF', ...sliceExactLeaves(PLONK_LEAF_W_BYTES, 4), 'ELSE', ...sliceExactLeaves(PLONK_LEAF1_BYTES, 3), 'ENDIF',
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',

    // Common folding & sumW tail
    1, 'PICK', ...isT0, 'IF', 1320, 'ELSE', 1368, 'ENDIF', HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',

    ...isT0, 'IF', 4, W30_INV, 'ELSE', 3, W28_INV, 'ENDIF', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW_DOM, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    new Uint8Array(0), 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 'IF', 1, 24, ...isT0, 'ADD', 'LSHIFTNUM', 'SWAP', 'SUB', 'ENDIF',
      FN_M21.POW_DOM, 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      ...isT0, 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK',

    // sumW with INV_2 odd-M padding trick (`M1=15 -> 16`, `M2=11 -> 12`) then double ONCE
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK', 480, 'SPLIT', 'DROP', ...isT0, 'IF', 120, 'ELSE', 216, 'ENDIF', 'SPLIT', 'NIP',
    INV2_EF24, 'CAT',
    FN_M21.PREP_EQ2, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', 6, ...isT0, 'DUP', 'ADD', 'ADD', 'SWAP',
      FN_M21.EVAL_EQ_POW_BASE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', FN_M21.MULE_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'DUP', 'ADD', FN_M21.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    24, ...isT0, 3, 'LSHIFTNUM', 'ADD',
    'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', HFN_M21.PK17_TO_24, 'INVOKE',
    4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',

    'DROP',
    ...isT0, 'IF', 120, 'ELSE', 120, 'SPLIT', 'NIP', 96, 'ENDIF', 'SPLIT', 'DROP', 'SWAP',
    384, ...isT0, 7, 'LSHIFTNUM', 'SUB', EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    ...isT0, 'IF', INV_32, 'ELSE', INV_16, 'ENDIF', 'MUL', FN_M21.CANON17, 'INVOKE', 'SWAP',
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',

    'DEPTH', 2, 'SUB', 'ROLL',
    ...isT0, 'IF',
      24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
      24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    'ENDIF',
    EXTRA.HFN_UNPACK_COLSK, 'INVOKE',

    'BEGIN',
      ...isT0, 'IF',
        12, 'ROLL', 12, 'ROLL', FN_M21.FOLD_T0_BASE_K5, 'INVOKE',
      'ELSE',
        13, 'ROLL', 13, 'ROLL', FN_M21.FOLD_EXT_K4, 'INVOKE', 'DROP',
      'ENDIF',
      FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      'ROT', FN_M21.MULE_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      12, ...isT0, 'SUB', 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN_M21.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

// ROLE_T2 (IN 8: Tree2_0 H=23, K2=4, 7 leaves + UNSHARDED 13-leaf Merkle; IN 9: Tree2_1 6 leaves + 21 Tree_pre folds!)
function buildRoleTree2(off) {
  const leafBytes = PLONK_LEAF2_BYTES;
  const isT20 = ['INPUTINDEX', 8, 'NUMEQUAL'];
  const ops = [
    ...readHeadShared(),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', PLONK_Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',

    ...isT20, 'IF',
      'DEPTH', 3, 'NUMEQUALVERIFY',
      'SIZE', T1_SIB_B, 'NUMEQUALVERIFY', 'DROP',
      T2_SIB_TOT, new Uint8Array(0), 0,
      EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
      ...readSlot(TX_SLOTS.t2_0_La), ...readSlot(TX_SLOTS.t2_0_Lb), 'CAT',
      'DUP', ...readSlot(TX_SLOTS.t2_1), 'CAT',
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...readProofRoot(off.rt2In0Off), PLONK_TREE2_H,
      3, 'ROLL', 3, 'ROLL', leafBytes, 3,
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      Q2_SPLIT * 3, 'SPLIT', 'DROP',
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(leafBytes, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    'ELSE',
      'DEPTH', 3, 'NUMEQUALVERIFY',
      2, 'PICK', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
      'DUP', 'SIZE', 'NIP', T2_1_ALL_BYTES, 'NUMEQUALVERIFY',
      'SWAP', 'SIZE', T0_PRE_SIB_B, 'NUMEQUALVERIFY', 'DROP',
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      EXTRA.HFN_TPRE_FOLD, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      Q2_SPLIT * 3, 'SPLIT', 'NIP',
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(leafBytes, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    'ENDIF',

    // Common fold + FINAL_EVAL(128) tail
    1, 'PICK', 216, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
    W27_INV, 3, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    2, 'PICK', leafBytes, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    'FROMALTSTACK',
    EXTRA.HFN_UNPACK_COLSK, 'INVOKE',
    -1, 'TOALTSTACK',
    'BEGIN',
      13, 'ROLL', 13, 'ROLL',
      FN_M21.FOLD_EXT_K4, 'INVOKE',
      'TOALTSTACK', FN_M21.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      12, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL',
    ...readAFinal(),
    FN_M21.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',
      FN_M21.FINAL_EVAL, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      6, 'ROLL', INV_16, 'MUL', P, 'MOD', FN_M21.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    128, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

// =========================================================================
// Complete Program Compiler (`buildProgram`) & Spend Tx Assembler (`buildSpendTx`)
// =========================================================================

/**
 * `pinnedStatement` (optional, 96 B = `PubStmtBytes[0..96]`): also fix the program's public inputs
 * and outputs (their hash), entry point and exit code in `R`.
 * `bindNftCommitment` (optional, default `false`): add `+13 B` Pattern A stateful Vault binding
 * (`0 INPUTBYTECODE 58 SPLIT NIP 40 SPLIT DROP 0 UTXOTOKENCOMMITMENT EQUALVERIFY`, `133 B <= 201 B`)
 * pinning `io_hash_gl16` (`pub96[56..96]`) to the spent Vault UTXO's 40-byte CashToken NFT commitment!
 */
export function buildProgram(cfg = PLONK_PROD_CFG, {
  progHash,
  pinnedStatement = null,
  bindNftCommitment = false,
  rtPre = null,
  finalEvalVariant = 'looped8',
  compact = true,
  maxCodeLen = 9600,
  testStaticCtx = null,
} = {}) {
  const progHashBytes = parseProgHash(progHash, 'buildProgram');
  const isDev8 = cfg.foldPow[0] === 8 && cfg.queryPow[0] === 8;
  const rtPreBytes = rtPre
    ? (typeof rtPre === 'string' ? Uint8Array.from(Buffer.from(rtPre, 'hex')) : Uint8Array.from(rtPre))
    : Uint8Array.from(Buffer.from(isDev8 ? RT_PRE_DEV8_HEX : RT_PRE_PROD_HEX, 'hex'));
  if (rtPreBytes.length !== 32) throw new Error('buildProgram: rtPre must be 32 bytes');

  const off = headOffsetsPlonk(cfg);
  const initStPre = sha256(sha256(domainHeaderPlonk(cfg)), B0, rtPreBytes);

  // 1. Build base WHIR defs natively with `twoBufs: true` + L1_PLONK-specific swaps
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant: 'looped16', twoBufs: true});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));

  const replaceMap = new Map([
    [FN_M21.PACK_FP, asm(...buildPackFp128Ops(FN_M21.PACK_FP_64))],
    [FN_M21.FINAL_EVAL, asm(...buildFinalEval128Ops((x) => x, finalEvalVariant))],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
    [FN_M21.SQZ_Q_VERIFY, asm(...buildSqzQVerifyStrideBody())],
  ]);
  const allBaseDefsArr = parsed0.defs.map((d) => {
    const body = replaceMap.has(d.id)
      ? replaceMap.get(d.id)
      : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    return asm(body, d.id, 'DEFINE');
  });
  allBaseDefsArr.push(asm(asm(...buildFoldT0BaseK3Ops((x) => x)), EXTRA.FOLD_T0_BASE_K3, 'DEFINE'));
  const allBaseRaw = Uint8Array.from(allBaseDefsArr.flatMap((x) => [...x]));
  const allBaseIdSet = new Set(parseProgramDefs(allBaseRaw).defs.map((d) => d.id));

  // Shared helper + role builders (parameterized by meta hashes; placeholders used for BFS tree-shaking)
  const scWhirFoldBody = asm(...buildScWhirFoldBody());
  const readShBody = asm(
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
    'SPLIT', 'SWAP',
    'OVER', 'SIZE', 'NIP', IN0_TAIL_BYTES, 'NUMEQUALVERIFY',
    'NIP',
  );
  const ctxBody = testStaticCtx
    ? (() => {
        const b = Uint8Array.from(testStaticCtx);
        if (b.length !== 32) throw new Error('buildProgram: testStaticCtx must be 32 bytes');
        return asm(b);
      })()
    : ctxCode();
  const tpreFoldBody = buildTpreFoldBody({
    readT0pAll, sharedPrefLen: SHARED_PREF_LEN, gamma0Off: 1320,
    wPreInv: W28_INV, inv8: INV_8, leafPreBytes: PLONK_LEAF_PRE_BYTES,
  });

  const buildRoleDefs = (gkrMeta, airMeta) => [
    asm(scWhirFoldBody, EXTRA.SC_WHIR_FOLD, 'DEFINE'),
    asm(ctxBody, EXTRA.HFN_CTX, 'DEFINE'),
    asm(readShBody, EXTRA.HFN_READ_SH, 'DEFINE'),
    asm(asm(...buildUnpackSibs2Body()), EXTRA.HFN_UNPACK_SIBS2, 'DEFINE'),
    asm(asm(...buildSliceLeavesBody()), EXTRA.HFN_SLICE_LEAVES, 'DEFINE'),
    asm(asm(...buildMerkleVerifyBody()), EXTRA.HFN_MERKLE_VERIFY, 'DEFINE'),
    asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
    asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
    asm(asm(...buildAddShardFromInputsBody()), EXTRA.HFN_ADD_SHARD, 'DEFINE'),
    asm(asm(...buildVerifyQBody()), EXTRA.HFN_VERIFY_Q, 'DEFINE'),
    asm(asm(...buildPushYbiBody()), EXTRA.HFN_PUSH_YBI, 'DEFINE'),
    asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
    asm(asm(...buildWhirOodQBody()), EXTRA.HFN_WHIR_OOD_Q, 'DEFINE'),
    asm(asm(...buildPairLeavesBody()), EXTRA.HFN_PAIR_LEAVES, 'DEFINE'),
    asm(asm(...buildUnpackColskBody()), EXTRA.HFN_UNPACK_COLSK, 'DEFINE'),
    asm(asm(...buildAddOodShFromInputsBody(480)), EXTRA.HFN_ADD_OOD_SH, 'DEFINE'),
    asm(asm(...tpreFoldBody), EXTRA.HFN_TPRE_FOLD, 'DEFINE'),
    asm(buildRoleHead(cfg, off), EXTRA.ROLE_HEAD, 'DEFINE'),
    asm(buildRoleCodeCore(), EXTRA.ROLE_CODE_CORE, 'DEFINE'),
    asm(buildRoleGkr4({
      initStPre, rtWIn0Off: off.rtWIn0Off, gkrMeta, gkrOutBytes: GKR_OUT_BYTES,
      readPub96, depth: 4, tailCheckOps: ['SIZE', T1_0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP'],
    }), EXTRA.ROLE_GKR4, 'DEFINE'),
    asm(buildRoleAir({
      initStPre, rtWIn0Off: off.rtWIn0Off, airMeta, readPub96, readHeadShared, readGkrOut,
      zFullBytes: 480, rZcBytes: 360, alphaAirOff: 1200, depth: 5,
      tailCheckOps: [
        'SIZE', T1_0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SIZE', PLONK_FINAL_POLY_BYTES, 'NUMEQUALVERIFY', 'DROP',
      ],
    }), EXTRA.ROLE_AIR, 'DEFINE'),
    asm(buildRoleTreeWAnd1(off, rtPreBytes), EXTRA.ROLE_T01, 'DEFINE'),
    asm(buildRoleTree2(off), EXTRA.ROLE_T2, 'DEFINE'),
  ];

  // Dispatch (10 inputs):
  //   0 -> ROLE_HEAD (-8), 1 -> ROLE_CODE_CORE (-9), 2 -> ROLE_GKR4 (-10), 3 -> ROLE_AIR (-11),
  //   4..7 -> ROLE_T01 (-12), 8..9 -> ROLE_T2 (-13)
  const dispatchRaw = asm(
    'INPUTINDEX',
    'DUP', 4, 'LESSTHAN', 'IF', -8, 'SWAP', 'SUB',
    'ELSE', 8, 'LESSTHAN', 'IF', EXTRA.ROLE_T01,
    'ELSE', EXTRA.ROLE_T2, 'ENDIF', 'ENDIF',
    'INVOKE',
  );

  // 2. Reachability tree-shaker (replaces manual `unusedBaseIds` denylist!)
  const dummyMeta = {hash: new Uint8Array(32)};
  const preShakeRaw = Uint8Array.from([
    ...allBaseRaw,
    ...buildRoleDefs(dummyMeta, dummyMeta).flatMap((d) => [...d]),
  ]);
  const shook = treeShakeDefs(preShakeRaw, dispatchRaw, {
    roots: [
      EXTRA.ROLE_HEAD, EXTRA.ROLE_CODE_CORE, EXTRA.ROLE_GKR4, EXTRA.ROLE_AIR, EXTRA.ROLE_T01, EXTRA.ROLE_T2,
      ...GKR4_CORE_IMPORTS, ...AIR_CORE_IMPORTS,
    ],
  });
  const baseKeptIds = shook.keptIds.filter((id) => allBaseIdSet.has(id));
  const baseKeptSet = new Set(baseKeptIds);
  const baseRaw = Uint8Array.from(
    parseProgramDefs(allBaseRaw).defs
      .filter((d) => baseKeptSet.has(d.id))
      .flatMap((d) => [...asm(Uint8Array.from(d.body.flatMap((t) => [...t.bytes])), d.id, 'DEFINE')]),
  );

  // 3. Hierarchical ID mapping: Tier 0 (`0..9`) = HOT_GLOBAL_ORDER, Tier 2 (`17..57`) = remaining reachable base defs
  const coreIdMap = new Map();
  for (let i = 0; i < HOT_GLOBAL_ORDER.length; i++) {
    coreIdMap.set(HOT_GLOBAL_ORDER[i], GLOBAL_ONE_BYTE_IDS[i]);
  }
  const used = new Set([...coreIdMap.values(), ...LOCAL_ONE_BYTE_POOL]);
  const freeTier2 = [];
  for (let x = 17; x <= 57; x++) if (!used.has(x)) freeTier2.push(x);
  let ti = 0;
  for (const id of baseKeptIds) {
    if (!coreIdMap.has(id)) {
      if (ti >= freeTier2.length) throw new Error('buildProgram: exhausted Tier-2 IDs 17..57');
      coreIdMap.set(id, freeTier2[ti++]);
    }
  }
  for (const id of Object.values(EXTRA)) {
    if (!coreIdMap.has(id)) coreIdMap.set(id, id);
  }

  const allCoreIds = new Set(coreIdMap.values());
  const coreStub = {
    hierarchical: true,
    coreIdMap,
    allDefinedIds: allCoreIds,
    id: (orig) => {
      const v = coreIdMap.get(orig);
      if (v === undefined) throw new Error(`unknown coreId ${orig}`);
      return v;
    },
  };

  // 4. Build `blob_gkr4` (`logLeaves = 15`) and `blob_air` (`L1_PLONK` 160-constraint AIR + 4-frac leaf)
  const gkrInfo = adaptGkr4BlobForCore(coreStub, {logLeaves: L1P_LOG_ROWS, maxOpDeltaPerByte: 250});
  const airInfo = buildL1PlonkAirBlob({
    coreIdMap,
    entryId: AIR_ENTRY_ID,
    compact,
    pinnedIds: allCoreIds,
  });

  const blobs = {gkr4: gkrInfo.blob, air: airInfo.blob};
  const meta = {
    gkr4: {len: gkrInfo.blob.length, hash: sha256(gkrInfo.blob), rawBytes: gkrInfo.rawBytes},
    air:  {len: airInfo.blob.length, hash: sha256(airInfo.blob), rawBytes: airInfo.rawBytes},
  };

  const fullRaw = Uint8Array.from([
    ...baseRaw,
    ...buildRoleDefs(meta.gkr4, meta.air).flatMap((d) => [...d]),
    ...dispatchRaw,
  ]);
  const mappedFull = remapExternalCalls(fullRaw, coreIdMap);

  let codeCoreBlob = mappedFull;
  let compactStats = null;
  if (compact) {
    const hotFreezeOrig = [
      FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
      HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
      FN_M21.UNP_F, FN_M21.OBS, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
      FN_M21.MERKLE_PRUNED, FN_M21.POW_DOM, FN_M21.MK_POW,
    ];
    const cmp = compactCoreBlob(mappedFull, coreIdMap, hotFreezeOrig, maxCodeLen, 'CODE_CORE');
    codeCoreBlob = cmp.blob;
    compactStats = {
      rawBytes: cmp.rawBytes,
      compactedBytes: cmp.compactedBytes,
      savedBytes: cmp.savedBytes,
      outlinesAdded: cmp.outlinesAdded,
    };
  } else if (codeCoreBlob.length > maxCodeLen) {
    throw new Error(`CODE_CORE blob ${codeCoreBlob.length} B > ${maxCodeLen} B`);
  }

  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);
  const pinned = pinnedStatement === null ? progHashBytes : Uint8Array.from(pinnedStatement);
  if (pinnedStatement !== null) {
    if (pinned.length !== PUB96_BYTES) throw new Error(`buildProgram: pinnedStatement must be ${PUB96_BYTES} bytes (got ${pinned.length})`);
    if (Buffer.compare(pinned.subarray(0, PROG_HASH_BYTES), progHashBytes) !== 0) throw new Error('buildProgram: pinnedStatement is for a different program than progHash');
  }
  const progPrefix = Uint8Array.from([...pushPrefix(PUB96_BYTES), ...pinned]);

  // Bare-P2S locking bytecode R shared by ALL 10 inputs (`120 B` default; `133 B` w/ `{bindNftCommitment: true}`, <= 201 B)
  const locking = asm(
    'TXINPUTCOUNT', N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    0, 'INPUTBYTECODE', progPrefix.length, 'SPLIT', 'DROP', progPrefix, 'EQUALVERIFY',
    ...(bindNftCommitment ? NFT_COMMITMENT_BIND_OPS : []),
    1, 'INPUTBYTECODE', p0.length, 'SPLIT', 'SWAP', p0, 'EQUALVERIFY',
    codeCoreBlob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h0, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );
  if (locking.length > 201) {
    throw new Error(`P2S locking bytecode ${locking.length} B > 201 B!`);
  }

  return {
    locking,
    codeCoreBlob,
    blobs,
    meta,
    progHash: progHashBytes,
    progHashHex: Buffer.from(progHashBytes).toString('hex'),
    rtPre: rtPreBytes,
    rtPreHex: Buffer.from(rtPreBytes).toString('hex'),
    cfg,
    bindNftCommitment,
    rawCoreLen: mappedFull.length,
    compactStats,
    off,
    h0,
    coreIdMap,
  };
}

/**
 * Build the complete 10-input `<= 96 KB` standard BCH-2026 spending transaction
 * for a REAL exported Rust `L1_PLONK` proof (`outer_proof.bin` + `pub_stmt.bin`)!
 */
export function buildSpendTx(prog, proofBytes, pubStmtBytes, outputs, {
  allowProgHashMismatch = false,
  vaultNftCommitment = null,
} = {}) {
  if (pubStmtBytes.length !== 128) throw new Error(`buildSpendTx: pubStmtBytes must be 128 B (got ${pubStmtBytes.length})`);
  const proofProgHash = pubStmtBytes.subarray(0, PROG_HASH_BYTES);
  if (!allowProgHashMismatch && Buffer.compare(proofProgHash, prog.progHash) !== 0) {
    throw new Error(
      `buildSpendTx: proof PROG_HASH_GL16 (${Buffer.from(proofProgHash).toString('hex')}) does not match locking script R's pinned progHash (${prog.progHashHex})!`,
    );
  }
  const parsed = parseOuterPlonkProof(proofBytes, prog.rtPre, pubStmtBytes, prog.cfg);
  const pub96 = Uint8Array.from(pubStmtBytes.subarray(0, PUB96_BYTES));

  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));

  const shared = Uint8Array.from(Buffer.concat([
    ...parsed.zFull.map(encodeEF),
    ...parsed.rZc.map(encodeEF),
    ...parsed.rSh.map(encodeEF),
    encodeEF(parsed.alphaAir), encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol),
    encodeEF(parsed.eta),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0,
    Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u24le), pos1,
    Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u24le), pos2,
  ]));

  const auxOut = Uint8Array.from(Buffer.concat([
    encodeEF(efMul(parsed.fFinal, parsed.wFinal)),
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.tVal),
    encodeEF(parsed.sigmaColW),
    encodeEF(parsed.sigmaColP),
  ]));

  const gkrOut = Uint8Array.from(Buffer.concat([
    parsed.gkrV.stFinal,
    parsed.gkrV.rLeafBytes,
    parsed.gkrV.finalClaimBytes,
    parsed.gkrV.lamFinalBytes,
  ]));

  const airOut = Uint8Array.from(Buffer.concat([
    encodeEF(parsed.airEval),
    encodeEF(parsed.leafEqComb),
  ]));

  const sibsW   = splitPadSibs2(unshardedDfsSibs(PLONK_TREE0_H, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique), T0_W_SIB_A, T0_W_SIB_B);
  const sibsPre = splitPadSibs2(unshardedDfsSibs(PLONK_TREE0_H, parsed.t0PLeaves, parsed.sibP, parsed.q0Unique), T0_PRE_SIB_A, T0_PRE_SIB_B);
  const sibsT1  = splitPadSibs2(unshardedDfsSibs(PLONK_TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique), T1_SIB_A, T1_SIB_B);
  const sibsT2  = splitPadSibs2(unshardedDfsSibs(PLONK_TREE2_H, parsed.t2Leaves, parsed.sib2, parsed.q2Unique), T2_SIB_TOT, 0);

  const tw0Out48 = computeOut48(W25, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, 0, Q0_SPLIT);
  const tw1Out48 = computeOut48(W25, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, Q0_SPLIT, parsed.q0Unique.length);
  const tpOut24  = computeOut24Pre(parsed.t0PLeaves, parsed.gamma0);
  const t10Out48 = computeOut48(W24, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, 0, Q1_SPLIT);
  const t11Out48 = computeOut48(W24, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, Q1_SPLIT, parsed.q1Unique.length);

  const t0w0L = padExact(concatLeaves(parsed.t0WLeaves, 0, Q0_SPLIT), T0W0_ALL_BYTES);
  const t0w1L = padExact(concatLeaves(parsed.t0WLeaves, Q0_SPLIT, parsed.q0Unique.length), T0W1_ALL_BYTES);
  const t0pL  = padExact(concatLeaves(parsed.t0PLeaves, 0, parsed.q0Unique.length), T0P_ALL_BYTES);
  const t1_0L = padExact(concatLeaves(parsed.t1Leaves, 0, Q1_SPLIT), T1_0_LA_BYTES + T1_0_LB_BYTES);
  const t1_1L = padExact(concatLeaves(parsed.t1Leaves, Q1_SPLIT, parsed.q1Unique.length), T1_1_ALL_BYTES);
  const t2_0L = padExact(concatLeaves(parsed.t2Leaves, 0, Q2_SPLIT), T2_0_LA_BYTES + T2_0_LB_BYTES);
  const t2_1L = padExact(concatLeaves(parsed.t2Leaves, Q2_SPLIT, parsed.q2Unique.length), T2_1_ALL_BYTES);

  const items = [
    [pub96, parsed.proofHead, shared, t0w0L],                                      // 0: HEAD
    [prog.codeCoreBlob, auxOut, t0pL],                                             // 1: CODE_CORE
    [prog.blobs.gkr4, parsed.gkr4Bytes, gkrOut, t1_0L.subarray(0, T1_0_LA_BYTES)], // 2: GKR4(L=15)
    [prog.blobs.air, parsed.outEvals, airOut, parsed.aFinalBytes, t1_0L.subarray(T1_0_LA_BYTES)], // 3: L1_PLONK_AIR
    [tw0Out48, sibsW.len2, sibsW.sibPadA, t2_0L.subarray(0, T2_0_LA_BYTES)],       // 4: TREE_W_0 (7+M)
    [tw1Out48, sibsW.sibPadB, t0w1L],                                              // 5: TREE_W_1 (14)
    [t10Out48, sibsT1.len2, sibsT1.sibPadA, t2_0L.subarray(T2_0_LA_BYTES)],        // 6: TREE1_0 (8+M)
    [t11Out48, sibsPre.len2, sibsPre.sibPadA, t1_1L],                              // 7: TREE1_1 (8) + Tree_pre Merkle
    [sibsT2.len2, sibsT2.sibPadA, sibsT1.sibPadB],                                 // 8: TREE2_0 (7+M)
    [tpOut24, sibsPre.sibPadB, t2_1L],                                             // 9: TREE2_1 (6) + Tree_pre 21 folds
  ];

  const unl = items.map((its) => pushes(its));
  const tokOut = outputs.find((o) => o.token);
  const vaultToken = tokOut
    ? (vaultNftCommitment
        ? {...tokOut.token, nft: {capability: tokOut.token.nft?.capability ?? 'mutable', commitment: Uint8Array.from(vaultNftCommitment)}}
        : tokOut.token)
    : (vaultNftCommitment
        ? {amount: 0n, category: new Uint8Array(32).fill(0x5a), nft: {capability: 'mutable', commitment: Uint8Array.from(vaultNftCommitment)}}
        : undefined);
  const sourceOutputs = unl.map((_, i) => ({
    lockingBytecode: prog.locking,
    valueSatoshis: i === 0 ? 1_000_000n : 2_000n,
    ...(i === 0 && vaultToken ? {token: vaultToken} : {}),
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
    shared,
  };
}
