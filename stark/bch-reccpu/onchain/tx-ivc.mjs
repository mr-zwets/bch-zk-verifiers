// Complete End-to-End 2-Transaction Atomic BCH-2026 CashVM Verifier for
// Multi-Chunk Binary-Tree IVC (`L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K`):
//   - Outer 2-Tree Batched SHA256-WHIR (`M_w = 21`, `M_pre = 19`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//     `ds = [2, 2]`, `H = [26, 25, 23]`, `Q = [21, 16, 14]`, `M_FINAL = 8` = `256 EFs = 6,144 B`,
//     `pow <= 28` -> `128.3298 b` outer SHA-256 WHIR -> **`128.3113 b` E2E at `K = 64` chunks!**)
//   - Zero-duplication unsharded pruned Merkle multiproofs across ALL 4 trees
//   - Wave B Zero-Ballast Architecture (`~112 KB` total, `0 B` duplicate `a_final` ballast!):
//       * `TX 1 IN 0 (TX1_HUB)` computes `aux24_w = EVAL_FINAL_MLE(256) * W_final` and
//         `t_val = EVAL_SHIFT_T(r_zc, r_sh)` directly and commits `outs168` (`7 x 24 B`) into `commit1`!
//       * `TX 2` carries ONE single `6,144 B` copy of `a_final` split disjointly across its 4 inputs
//         (`1408 + 256 + 192 + 4288 = 6,144 B`), concatenated once by `HEAD` for `commit1` & `OBS`!
//   - Hardened Atomic CashToken + BCH Custody across 2 standard BCH transactions (`TX 1 ~81 KB` +
//     `TX 2 ~31 KB`, both << 100 KB, both relay at 0-conf and mine in the SAME block on unmodified BCHN `v29.2.0`!):
//       * `R_VAULT` (61 B bare-P2S, strictly `INPUTINDEX == 0`) + `R_HELPER` (62 B bare-P2S, strictly `INPUTINDEX > 0`,
//         tokenless, bound to `R_VAULT` on `IN 0`): prevents input-reordering Vault theft or CashToken burn!
//       * `R_STAGE2(commit1, R_VAULT)` (`35 B` standard P2SH32 locking script):
//           - Primary branch (`selector = 1`, 4-input atomic TX 2 settlement at 0-conf): verifies `commit1`,
//             `PROG_HASH_GL16`, optional `{bindNftCommitment: true}` (`+13 B` Pattern A binding `io_hash_gl16`
//             to `0 UTXOTOKENCOMMITMENT`), `exit_code == 0`, `GKR4(L=16)`, `L1_PLONK_AIR`, `ZC(16)`, `Shift(16)`,
//             `WHIR(R0/R1/R2/Fin)`, and live CashToken `CTX`!
//           - Permissionless CSV Revert branch (`selector = 0`, `OP_CHECKSEQUENCEVERIFY >= 6` blocks, `IN 0` only,
//             `<= 2` inputs): returns exact Vault satoshis + CashToken NFT/FT back to `R_VAULT` with 0 sat loss!
import {encodeTransaction, hashTransactionUiOrder} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {ctxCode} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, sha256, u32le, encodeEF, efMul,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN_M21, HFN_M21, HOT_GLOBAL_ORDER, INV_32, INV_16,
  maxSibs, buildCoreDefsM21, buildRecCoreOpsDefsM21, adaptGkr4BlobForCore,
} from './lib/outer_kernels_m21.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls,
} from './lib/compact_v2.mjs';
import {gkr4Geometry} from './lib/gkr4_cashvm.mjs';
import {
  L1P64_LOG_ROWS, L1P_N_COLS_W, L1P_N_COLS_P,
  PLONK64_K_W, PLONK64_K1, PLONK64_K2, PLONK64_M1, PLONK64_M2, PLONK64_M_FINAL,
  PLONK64_FINAL_POLY_BYTES, PLONK64_TREE0_H, PLONK64_TREE1_H, PLONK64_TREE2_H,
  PLONK64_LEAF_W_BYTES, PLONK64_LEAF_PRE_BYTES, PLONK64_LEAF1_BYTES, PLONK64_LEAF2_BYTES,
  PLONK64_Q0, PLONK64_Q1, PLONK64_Q2, PLONK_OUT_EVALS_BYTES,
  INV_8, W31_INV, W29_INV, W27_INV, W26, W25,
  PLONK64_PROD_CFG,
  domainHeaderPlonk64, parseOuterPlonk64KProof, buildPow26Ops,
  buildL1PlonkAirBlob, buildFoldT0BaseK3Ops, buildEvalW0PlonkOps,
} from './lib/l1_plonk_air_cashvm.mjs';
import {
  B0, pk17, pk24To17, u24le, encLen,
  PROG_HASH_BYTES, PUB96_BYTES, AIR_OUT_BYTES, AIR_ENTRY_ID,
  NFT_COMMITMENT_BIND_OPS, EXTRA, TX1_ROLE,
  buildHeadOffsets, readFirstPush, readLastPush, readFromEnd, readProofRoot, slice24, sliceExactLeaves,
  buildReadRtBody, buildReadFirstBody, buildReadEndBody, buildAddShardFromInputsBody,
  buildAddOodShFromInputsBody, buildSqzQVerifyStrideBody, buildVerifyQBody, buildPushYbiBody,
  buildUnpackSibs2Body, buildSliceLeavesBody, buildMerkleVerifyBody, buildPairLeavesBody,
  buildUnpackColskBody, buildScWhirFoldBody, buildTpreFoldBody, buildRoleGkr4, buildRoleAir,
  treeShakeDefs, compactCoreBlob, parseProgHash, splitPadSibs2, padExact,
  unshardedDfsSibs, computeOut48, computeOut24Pre, concatLeaves,
} from './lib/plonk_tx_shared.mjs';

export {PROG_HASH_BYTES, PUB96_BYTES, AIR_OUT_BYTES};

const TX1_COMMIT_TAG = Buffer.from('ivc64-t1', 'ascii'); // 8 B
const VAULT_PREF = asm('INPUTINDEX', 'NOT', 'VERIFY');            // 3 B (`c0 91 69`): ONLY IN 0!
const HELPER_PREF = asm('INPUTINDEX', 0, 'GREATERTHAN', 'VERIFY'); // 4 B (`c0 00 a0 69`): ONLY IN 1..8!
export const STAGE2_REVERT_CSV_BLOCKS = 6; // Permissionless CSV timeout (blocks) returning Vault to R_VAULT!

// Canonical universal `RT_PRE` commitments for `IVC_ROOT_64K` (`L1_PLONK_64K`),
// 100% IDENTICAL across ALL multi-chunk guest ELFs and ALL `K ∈ {2, 4, 8, 16, 32, 64}`!
export const RT_PRE_IVC_DEV8_HEX = '0d316919e191ebffac74cda2d51daa0a1cebf075cbfbfd6f90fa2ed007ea07b8';
export const RT_PRE_IVC_PROD_HEX = '543b647b4f46079f07c3953c1cd86cc6a4ea2f14813053d209c6724e899aee25';

export const PROG_HASH_IVC_HEX = Object.freeze({
  rust_rollup_pq_32tx:   '3572a723d4e0145679a8bb1117385ea7083c3b54f07df3fbea014f014802013d0c91157c6e74b017',
  rust_spv_header_chain: '7215e1483391d3198f8b2aeabd7929e238673dc966cd9948a30dd57172434f5bff928728e7bd33d8',
});

export const TX1_N_INPUTS = 9;
export const TX1_INPUT_LABELS = Object.freeze([
  'TX1_HUB', 'TREE_W_0(7+M26)', 'TREE_W_1(14)',
  'TREE1_0(8+M25)', 'TREE1_1(8)+PM26',
  'TREE2_0(4+M23)', 'TREE2_1(5)',
  'DATA_AF+PF21', 'TREE2_2(5)',
]);

export const TX2_N_INPUTS = 4;
export const TX2_INPUT_LABELS = Object.freeze([
  'HEAD', 'CODE_CORE', 'GKR4(L=16)', 'L1_PLONK_AIR',
]);

export const SHARED_PREF_LEN = 1464; // zFull(504) + rZc(384) + rSh(384) + 8 EFs(192)
export const AUX_OUT_BYTES = 72;     // sigma_next(24) || sigma_col_w(24) || sigma_col_p(24)
export const GKR_OUT_BYTES = 464;    // st_after_gkr(32) || r_leaf(384) || gkr_final_claim(24) || lam_final(24)
export const OUTS168_BYTES = 168;    // tw0.S || tw1.S || tp.S || t10.S || t11.S || aux24_w || t_val (7 x 24 B!)
export const GKR4_PROOF_BYTES = gkr4Geometry(L1P64_LOG_ROWS).proofBytes; // 8,280 B

// Wave B Disjoint 4-Way Split of the ONE single `6,144 B` copy of `a_final` across TX 2's 4 inputs (0 B duplication!):
export const AF_0_BYTES = 1408; // TX 2 IN 0 (HEAD)
export const AF_1_BYTES = 384;  // TX 2 IN 1 (CODE_CORE) — shifted +128 B from AF_2 for VerifierMintGate headroom!
export const AF_2_BYTES = 64;   // TX 2 IN 2 (GKR4) — ~9,809 B <= 10,000 B standard scriptSig!
export const AF_3_BYTES = PLONK64_FINAL_POLY_BYTES - AF_0_BYTES - AF_1_BYTES - AF_2_BYTES; // 4,288 B on TX 2 IN 3 (AIR)

export const DEFAULT_MIN_VERIFIER_SATS = 20_000n;
export const DEFAULT_PUB_BOND_SATS = 5_000_000n; // 0.05 BCH slashable anti-griefing bond on R_VAULT_PUB!

// Exact leaf folding splits & worst-case UNSHARDED pruned Merkle sibling targets:
//   Tree_w   (H=26, Q=21): 452 sibs = 14,464 B = 7,424 B (IN 1) + 7,040 B (IN 2)
//   Tree_pre (H=26, Q=21): 452 sibs = 14,464 B = 6,144 B (IN 4) + 8,320 B (IN 6)
//   Tree1    (H=25, Q=16): 336 sibs = 10,752 B = 6,144 B (IN 3) + 4,608 B (IN 8)
//   Tree2    (H=23, Q=14): 269 sibs =  8,608 B (single chunk on IN 5!)
export const Q0_SPLIT  = 7;
export const Q1_SPLIT  = 8;
export const Q2_SPLIT1 = 4;
export const Q2_SPLIT2 = 9;

export const T0_SIB_TOT = maxSibs(PLONK64_TREE0_H, PLONK64_Q0) * 32; // 14,464 B
export const T1_SIB_TOT = maxSibs(PLONK64_TREE1_H, PLONK64_Q1) * 32; // 10,752 B
export const T2_SIB_TOT = maxSibs(PLONK64_TREE2_H, PLONK64_Q2) * 32; //  8,608 B

export const T0_W_SIB_A   = 7424;
export const T0_W_SIB_B   = T0_SIB_TOT - T0_W_SIB_A;   // 7,040 B
export const T0_PRE_SIB_A = 6144;
export const T0_PRE_SIB_B = T0_SIB_TOT - T0_PRE_SIB_A; // 8,320 B
export const T1_SIB_A     = 6144;
export const T1_SIB_B     = T1_SIB_TOT - T1_SIB_A;     // 4,608 B

const T0W0_ALL_BYTES = Q0_SPLIT * PLONK64_LEAF_W_BYTES;                    // 1,792 B on TX1 IN 1
const T0W1_ALL_BYTES = (PLONK64_Q0 - Q0_SPLIT) * PLONK64_LEAF_W_BYTES;     // 3,584 B on TX1 IN 7
const T0P_ALL_BYTES  = PLONK64_Q0 * PLONK64_LEAF_PRE_BYTES;                // 1,344 B on TX1 IN 0
const T1_0_ALL_BYTES = Q1_SPLIT * PLONK64_LEAF1_BYTES;                     // 3,072 B on TX1 IN 3
const T1_1_ALL_BYTES = (PLONK64_Q1 - Q1_SPLIT) * PLONK64_LEAF1_BYTES;      // 3,072 B on TX1 IN 4
const T2_0_ALL_BYTES = Q2_SPLIT1 * PLONK64_LEAF2_BYTES;                    // 1,536 B (4 lvs) on TX1 IN 2
const T2_1_LA_BYTES  = 3 * PLONK64_LEAF2_BYTES;                            // 1,152 B (3 lvs) on TX1 IN 2
const T2_1_LB_BYTES  = (Q2_SPLIT2 - Q2_SPLIT1 - 3) * PLONK64_LEAF2_BYTES;  //   768 B (2 lvs) on TX1 IN 8
const T2_2_ALL_BYTES = (PLONK64_Q2 - Q2_SPLIT2) * PLONK64_LEAF2_BYTES;     // 1,920 B (5 lvs) on TX1 IN 8

const TX1_IN0_TAIL_BYTES = encLen(T0P_ALL_BYTES);
const HFN_TX2_READ_AF = EXTRA.HFN_ADD_OOD_SH; // unused in TX 2; clean negative Tier-2 helper slot

// Declarative TX 1 & TX 2 slot manifests (single source of truth for cross-input readers!)
export const TX1_SLOTS = Object.freeze({
  t0p:      {inIdx: 0, pos: 'last',    len: T0P_ALL_BYTES},
  tw0Out48: {inIdx: 1, pos: 'first',   len: 48},
  tw1Out48: {inIdx: 2, pos: 'first',   len: 48},
  sibsW_B:  {inIdx: 2, pos: 'fromEnd', len: T0_W_SIB_B, after: encLen(T2_0_ALL_BYTES) + encLen(T2_1_LA_BYTES)},
  t2_0:     {inIdx: 2, pos: 'fromEnd', len: T2_0_ALL_BYTES, after: encLen(T2_1_LA_BYTES)},
  t2_1_La:  {inIdx: 2, pos: 'last',    len: T2_1_LA_BYTES},
  t10Out48: {inIdx: 3, pos: 'first',   len: 48},
  t11Out48: {inIdx: 4, pos: 'first',   len: 48},
  t1_1:     {inIdx: 4, pos: 'last',    len: T1_1_ALL_BYTES},
  sibsPreB: {inIdx: 6, pos: 'first',   len: T0_PRE_SIB_B},
  aFinal:   {inIdx: 7, pos: 'first',   len: PLONK64_FINAL_POLY_BYTES},
  t0w1:     {inIdx: 7, pos: 'fromEnd', len: T0W1_ALL_BYTES, after: encLen(24)},
  tpOut24:  {inIdx: 7, pos: 'last',    len: 24},
  sibsT1_B: {inIdx: 8, pos: 'first',   len: T1_SIB_B},
  t2_1_Lb:  {inIdx: 8, pos: 'fromEnd', len: T2_1_LB_BYTES, after: encLen(T2_2_ALL_BYTES)},
  t2_2:     {inIdx: 8, pos: 'last',    len: T2_2_ALL_BYTES},
});

const readSlot = (s) => (
  s.pos === 'first' ? readFirstPush(s.inIdx, s.len)
    : s.pos === 'last' ? readLastPush(s.inIdx, s.len)
    : readFromEnd(s.inIdx, s.len, s.after)
);

export function headOffsetsPlonk64(cfg) {
  return buildHeadOffsets(cfg, {
    logRows: L1P64_LOG_ROWS, kW: PLONK64_K_W, k1: PLONK64_K1, k2: PLONK64_K2, mFinal: PLONK64_M_FINAL,
  });
}

// =========================================================================
// TX 1: 9-Input Atomic Pre-Verification (`Merkle(4 trees) + Folds + FinalEval(256) + W_final*f_final + ShiftT`)
// =========================================================================
//   IN 0 (R_VAULT):  TX1_HUB          [code1, roots96(96), SHARED(~1708), T0p_All(1344)]
//   IN 1 (R_HELPER): TREE_W_0(7+M26)  [tw0Out48(48), len2_w(2), sibs_w_A(7424), T0w0_All(1792)]
//   IN 2 (R_HELPER): TREE_W_1(14)     [tw1Out48(48), sibs_w_B(7040), T2_0_All(1536), T2_1_La(1152)]
//   IN 3 (R_HELPER): TREE1_0(8+M25)   [t10Out48(48), len2_t1(2), sibs_t1_A(6144), T1_0_All(3072)]
//   IN 4 (R_HELPER): TREE1_1(8)+PM26  [t11Out48(48), len2_pre(2), sibs_pre_A(6144), T1_1_All(3072)]
//   IN 5 (R_HELPER): TREE2_0(4+M23)   [len2_t2(2), sibs_t2_All(8608)]
//   IN 6 (R_HELPER): TREE2_1(5)       [sibs_pre_B(8320)]
//   IN 7 (R_HELPER): DATA_AF+PF21     [a_final(6144), T0w1_All(3584), tpOut24(24)]
//   IN 8 (R_HELPER): TREE2_2(5)       [sibs_t1_B(4608), T2_1_Lb(768), T2_2_All(1920)]

function buildTx1Roles(tx1CodeLen, rtPreBytes, rStage2Suf, {
  verifierMode = 'legacy',
  vaultPref = VAULT_PREF,
  pubBondSats = DEFAULT_PUB_BOND_SATS,
} = {}) {
  const isSeq = verifierMode === 'seq';
  const isPub = verifierMode === 'pub';
  const roots96Off = pushPrefix(tx1CodeLen).length + tx1CodeLen + (isSeq ? encLen(65) : 0) + pushPrefix(96).length;
  const shStartTx1 = roots96Off + 96;
  const readTx1Shared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];
  const readTx1Root = (idx) => [roots96Off + 32 * idx, EXTRA.HFN_READ_RT, 'INVOKE'];
  const readTx1AFinal = () => readSlot(TX1_SLOTS.aFinal);
  const readTx1T0pAll = () => readSlot(TX1_SLOTS.t0p);

  const readShTx1Body = [
    0, 'INPUTBYTECODE', shStartTx1, 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', TX1_IN0_TAIL_BYTES, 'SUB', 'SPLIT', 'DROP',
    3, 'SPLIT', 'SWAP', 1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    B0, 'CAT', 'BIN2NUM',
    'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];

  // TX1_ROLE.HUB (IN 0, R_VAULT): [code1(3), roots96(2), SHARED(1), T0p_All(0)]
  // Note: for R_VAULT_SEQ, VAULT_PREF_SEQ verifies & pops sig65 in the top-level bare-P2S script BEFORE
  // invoking code1_seq, so roleTx1Hub enters cleanly at DEPTH == 4 with zero OP_INVOKE scriptCode ambiguity!
  const roleTx1Hub = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0P_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    'OVER', 'SIZE', 'NIP', 96, 'NUMEQUALVERIFY',
    'ROT', 'DROP',                                            // [roots96(1), SHARED(0)]
    // Enforce IN 1..8 are exact R_HELPER (= HELPER_PREF || (0 UTXOBYTECODE)[vaultPref.length..]) AND tokenless
    0, 'UTXOBYTECODE', vaultPref.length, 'SPLIT', 'NIP', HELPER_PREF, 'SWAP', 'CAT',
    1,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY',
      'DUP', 'UTXOTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY',
      '1ADD', 'DUP', TX1_N_INPUTS, 'NUMEQUAL',
    'UNTIL', '2DROP',

    // Wave B Step 1: aux24_w = EVAL_FINAL_MLE(a_final(6144), alphas_fin(192)) * W_FINAL_V
    'DUP', 504, 'SPLIT', 'DROP',                              // zFull(504)
    1, 'PICK', 504, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',     // rZc(384)
    2, 'PICK', 888, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',     // rSh(384)
    3, 'PICK', ...slice24(1320),                              // gammaCol
    4, 'PICK', ...slice24(1296),                              // betaSh
    5, 'PICK', ...slice24(1344),                              // eta
    FN_M21.EVAL_W0_M21, 'INVOKE',                             // [roots96, SHARED, w0..w2]
    // + gamma_0 * eq(pow_16(z_ood_0), z1) + tw0.W(IN 1) + tw1.W(IN 2)
    1368, 120, 1, 2, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    // + gamma_1 * eq(pow_12(z_ood_1), z2) + t10.W(IN 3) + t11.W(IN 4)
    1416, 216, 3, 4, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    ...readTx1AFinal(),
    4, 'PICK', 312, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',     // alphas_fin(192)
    FN_M21.EVAL_FINAL_MLE, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [aux24_w]

    // Wave B Step 2: t_val = EVAL_SHIFT_T(r_zc(384), r_sh(384))
    'DUP', 504, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',
    1, 'PICK', 888, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',
    FN_M21.EVAL_SHIFT_T, 'INVOKE', 'TOALTSTACK',              // alt top->bot: [t_val, aux24_w]

    // Build commit1 = SHA256("ivc64-t1" || roots96 || SHA256(SHARED) || SHA256(a_final) || outs168)
    'SHA256', 'CAT',                                          // roots96 || hSh
    ...readTx1AFinal(), 'SHA256', 'CAT',
    ...readSlot(TX1_SLOTS.tw0Out48), 24, 'SPLIT', 'DROP', 'CAT', // tw0.S
    ...readSlot(TX1_SLOTS.tw1Out48), 24, 'SPLIT', 'DROP', 'CAT', // tw1.S
    ...readSlot(TX1_SLOTS.tpOut24), 'CAT',                       // tp.S
    ...readSlot(TX1_SLOTS.t10Out48), 24, 'SPLIT', 'DROP', 'CAT', // t10.S
    ...readSlot(TX1_SLOTS.t11Out48), 24, 'SPLIT', 'DROP', 'CAT', // t11.S
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'CAT', 'CAT',        // || aux24_w || t_val
    TX1_COMMIT_TAG, 'SWAP', 'CAT', 'SHA256',                     // commit1 (32 B)

    // Build P2SH32(redeemStage2(commit1, R_VAULT)) with CSV=6 permissionless revert branch
    Uint8Array.of(0x20), 'SWAP', 'CAT',
    0, 'UTXOBYTECODE',
    'DUP', 'SIZE', 'NIP', 1, 'NUM2BIN',
    ...(vaultPref.length > 17 ? [Uint8Array.of(0x4c), 'SWAP', 'CAT'] : []), // OP_PUSHDATA1 when R_VAULT > 75 B!
    'SWAP', 'CAT',
    'CAT', rStage2Suf, 'CAT',
    'HASH256', Uint8Array.of(0xaa, 0x20), 'SWAP', 'CAT', Uint8Array.of(0x87), 'CAT',
    // Enforce exact 4 outputs locked to P2SH32(redeemStage2), preserving Vault CashToken & satoshis on Output 0
    'TXOUTPUTCOUNT', TX2_N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'OUTPUTBYTECODE', 2, 'PICK', 'EQUALVERIFY',
      '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
    'UNTIL', '2DROP',
    ...(isPub
      ? [0, 'OUTPUTVALUE', 0, 'UTXOVALUE', Number(pubBondSats), 'ADD', 'GREATERTHANOREQUAL', 'VERIFY']
      : [0, 'OUTPUTVALUE', 0, 'UTXOVALUE', 'NUMEQUALVERIFY']),
    0, 'OUTPUTTOKENCATEGORY', 0, 'UTXOTOKENCATEGORY', 'EQUALVERIFY',
    0, 'OUTPUTTOKENCOMMITMENT', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
    0, 'OUTPUTTOKENAMOUNT', 0, 'UTXOTOKENAMOUNT', 'NUMEQUALVERIFY',
    1,
    'BEGIN',
      'DUP', 'OUTPUTTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY',
      '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // TX1_ROLE.T01 (IN 1, 2: Tree_w H=26, K=5, M1=16; IN 3, 4: Tree1 H=25, K=4, M2=12; IN 4 also verifies Tree_pre Merkle!)
  const isT0 = ['INPUTINDEX', 3, 'LESSTHAN'];
  const isFirst = ['INPUTINDEX', 2, 'MOD'];
  const roleT01 = asm(
    ...readTx1Shared(),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ENDIF',
    'TOALTSTACK', 'TOALTSTACK',

    ...isFirst, 'IF',
      'DEPTH', 4, 'NUMEQUALVERIFY',
      3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
      ...isT0, 'IF',
        'DUP', 'SIZE', 'NIP', T0W0_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T0_W_SIB_A, ...readSlot(TX1_SLOTS.sibsW_B), T0_W_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        'FROMALTSTACK',
        'DUP', ...readSlot(TX1_SLOTS.t0w1), 'CAT',
      'ELSE',
        'DUP', 'SIZE', 'NIP', T1_0_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T1_SIB_A, ...readSlot(TX1_SLOTS.sibsT1_B), T1_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        'FROMALTSTACK',
        'DUP', ...readSlot(TX1_SLOTS.t1_1), 'CAT',
      'ENDIF',
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...isT0, 'IF',
        ...readTx1Root(0), PLONK64_TREE0_H, 3, 'ROLL', 3, 'ROLL', PLONK64_LEAF_W_BYTES, 4,
      'ELSE',
        ...readTx1Root(1), PLONK64_TREE1_H, 3, 'ROLL', 3, 'ROLL', PLONK64_LEAF1_BYTES, 4,
      'ENDIF',
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      ...isT0, 'IF', Q0_SPLIT * 4, 'ELSE', Q1_SPLIT * 4, 'ENDIF', 'SPLIT', 'DROP',
      0, 'TOALTSTACK',
    'ELSE',
      ...isT0, 'IF',
        'DEPTH', 4, 'NUMEQUALVERIFY',
        3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'SIZE', T2_1_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SIZE', T2_0_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SIZE', T0_W_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        ...readSlot(TX1_SLOTS.t0w1),
      'ELSE',
        'DEPTH', 4, 'NUMEQUALVERIFY',
        3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T1_1_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T0_PRE_SIB_A, ...readSlot(TX1_SLOTS.sibsPreB), T0_PRE_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        rtPreBytes, PLONK64_TREE0_H, ...readTx1T0pAll(),
        'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
        SHARED_PREF_LEN, 'SPLIT', 'NIP',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        PLONK64_LEAF_PRE_BYTES, 4, EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
        'FROMALTSTACK',
      'ENDIF',
      'FROMALTSTACK', 'FROMALTSTACK',
      ...isT0, 'IF', Q0_SPLIT * 4, 'SPLIT', 'NIP', Q0_SPLIT, 'ELSE', Q1_SPLIT * 4, 'SPLIT', 'NIP', Q1_SPLIT, 'ENDIF',
      'TOALTSTACK',
    'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'SWAP',
    ...isT0, 'IF', ...sliceExactLeaves(PLONK64_LEAF_W_BYTES, 4), 'ELSE', ...sliceExactLeaves(PLONK64_LEAF1_BYTES, 4), 'ENDIF',
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',

    1, 'PICK', ...isT0, 'IF', 1392, 'ELSE', 1440, 'ENDIF', HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',

    4, ...isT0, 'IF', W31_INV, 'ELSE', W29_INV, 'ENDIF', 6, FN_M21.MK_POW, 'INVOKE',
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
      'DUP', 'IF', 1, 25, ...isT0, 'ADD', 'LSHIFTNUM', 'SWAP', 'SUB', 'ENDIF',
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

    // Exact sumW (M1 = 16 EVEN, M2 = 12 EVEN -> ZERO INV2 padding, ZERO doubling!)
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK', 504, 'SPLIT', 'DROP', ...isT0, 'IF', 120, 'ELSE', 216, 'ENDIF', 'SPLIT', 'NIP',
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
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',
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
  );

  const tpreFoldBody = buildTpreFoldBody({
    readT0pAll: readTx1T0pAll, sharedPrefLen: SHARED_PREF_LEN, gamma0Off: 1392,
    wPreInv: W29_INV, inv8: INV_8, leafPreBytes: PLONK64_LEAF_PRE_BYTES,
  });

  // TX1_ROLE.T2 (IN 5: 4 lvs + Tree2 Merkle(14); IN 6: 5 lvs; IN 8: 5 lvs)
  const roleT2 = asm(
    ...readTx1Shared(),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',

    'INPUTINDEX', 5, 'NUMEQUAL', 'IF',
      'DEPTH', 2, 'NUMEQUALVERIFY',
      T2_SIB_TOT, new Uint8Array(0), 0,
      EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
      ...readSlot(TX1_SLOTS.t2_0),
      'DUP', ...readSlot(TX1_SLOTS.t2_1_La), 'CAT',
      ...readSlot(TX1_SLOTS.t2_1_Lb), 'CAT',
      ...readSlot(TX1_SLOTS.t2_2), 'CAT',
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...readTx1Root(2), PLONK64_TREE2_H,
      3, 'ROLL', 3, 'ROLL', PLONK64_LEAF2_BYTES, 3,
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      Q2_SPLIT1 * 3, 'SPLIT', 'DROP',
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    'ELSE',
      'INPUTINDEX', 6, 'NUMEQUAL', 'IF',
        'DEPTH', 1, 'NUMEQUALVERIFY',
        'SIZE', T0_PRE_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        ...readSlot(TX1_SLOTS.t2_1_La),
        ...readSlot(TX1_SLOTS.t2_1_Lb), 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK',
        Q2_SPLIT1 * 3, 'SPLIT', 'NIP',
        (Q2_SPLIT2 - Q2_SPLIT1) * 3, 'SPLIT', 'DROP',
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
        'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
      'ELSE',
        'DEPTH', 3, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T2_2_ALL_BYTES, 'NUMEQUALVERIFY',
        'SWAP', 'SIZE', T2_1_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SWAP', 'SIZE', T1_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        'FROMALTSTACK', 'FROMALTSTACK',
        Q2_SPLIT2 * 3, 'SPLIT', 'NIP',
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
        'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
      'ENDIF',
    'ENDIF',

    // Common fold + FINAL_EVAL(256) tail
    1, 'PICK', 216, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
    W27_INV, 3, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    2, 'PICK', PLONK64_LEAF2_BYTES, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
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
    ...readTx1AFinal(),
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
    256, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // TX1_ROLE.DATA (IN 7: [a_final(6144)(2), T0w1_All(3584)(1), tpOut24(24)(0)] — verifies Tree_pre 21 folds!)
  const roleData = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
    'SWAP', 'SIZE', T0W1_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SWAP', 'SIZE', PLONK64_FINAL_POLY_BYTES, 'NUMEQUALVERIFY', 'DROP',
    ...readTx1Shared(),
    EXTRA.HFN_TPRE_FOLD, 'INVOKE',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  return {readShTx1Body, roleTx1Hub, roleT01, tpreFoldBody, roleT2, roleData};
}

// =========================================================================
// TX 2: 4-Input Final Settlement (`HEAD + CODE_CORE + GKR4(L=16) + L1_PLONK_AIR`)
// =========================================================================
//   IN 0: HEAD          [pub96(96), proofHead(5472), SHARED(~1708), outs168(168), af_0(1408), 1, redeemStage2]
//   IN 1: CODE_CORE     [code2(~2800), AUX_OUT(72), af_1(256), 1, redeemStage2]
//   IN 2: GKR4(L=16)    [blob_gkr4(740), gkr4_bytes(8280), GKR_OUT(464), af_2(192), 1, redeemStage2]
//   IN 3: L1_PLONK_AIR  [blob_air(3054), outEvals(1344), AIR_OUT(48), af_3(4288), 1, redeemStage2]

function buildTx2Roles(cfg, off, initStPre, meta, p2shTailBytes, {
  verifierMode = 'legacy',
  minVerifierSats = DEFAULT_MIN_VERIFIER_SATS,
} = {}) {
  const useMintGate = verifierMode === 'seq' || verifierMode === 'pub';
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const chkSh = (shD, offB, lenB) => (
    lenB === 24
      ? [shD, 'PICK', ...slice24(offB), 'EQUALVERIFY']
      : [shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY']
  );

  // Declarative TX 2 slot manifest
  const tx2Slots = {
    pub96:    {inIdx: 0, pos: 'first',   len: PUB96_BYTES},
    outs168:  {inIdx: 0, pos: 'fromEnd', len: OUTS168_BYTES, after: encLen(AF_0_BYTES) + p2shTailBytes},
    af0:      {inIdx: 0, pos: 'fromEnd', len: AF_0_BYTES, after: p2shTailBytes},
    auxOut:   {inIdx: 1, pos: 'fromEnd', len: AUX_OUT_BYTES, after: encLen(AF_1_BYTES) + p2shTailBytes},
    af1:      {inIdx: 1, pos: 'fromEnd', len: AF_1_BYTES, after: p2shTailBytes},
    gkrOut:   {inIdx: 2, pos: 'fromEnd', len: GKR_OUT_BYTES, after: encLen(AF_2_BYTES) + p2shTailBytes},
    af2:      {inIdx: 2, pos: 'fromEnd', len: AF_2_BYTES, after: p2shTailBytes},
    outEvals: {inIdx: 3, pos: 'fromEnd', len: PLONK_OUT_EVALS_BYTES, after: encLen(AIR_OUT_BYTES) + encLen(AF_3_BYTES) + p2shTailBytes},
    airOut:   {inIdx: 3, pos: 'fromEnd', len: AIR_OUT_BYTES, after: encLen(AF_3_BYTES) + p2shTailBytes},
    af3:      {inIdx: 3, pos: 'fromEnd', len: AF_3_BYTES, after: p2shTailBytes},
  };
  const tx2In0TailBytes = encLen(OUTS168_BYTES) + encLen(AF_0_BYTES) + p2shTailBytes;
  const readPub96      = () => readSlot(tx2Slots.pub96);
  const readOuts168    = () => readSlot(tx2Slots.outs168);
  const readAuxOut     = () => readSlot(tx2Slots.auxOut);
  const readGkrOut     = () => readSlot(tx2Slots.gkrOut);
  const readOutEvals   = () => readSlot(tx2Slots.outEvals);
  const readAirOut     = () => readSlot(tx2Slots.airOut);
  const readHeadShared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];
  const readAFinal     = () => [HFN_TX2_READ_AF, 'INVOKE'];

  // Reassemble the ONE single `6,144 B` `a_final` from disjoint slices `af_0 || af_1 || af_2 || af_3` across IN 0..3!
  const readAfTx2Body = [
    ...readSlot(tx2Slots.af0),
    ...readSlot(tx2Slots.af1), 'CAT',
    ...readSlot(tx2Slots.af2), 'CAT',
    ...readSlot(tx2Slots.af3), 'CAT',
  ];

  // HFN_READ_SH for TX 2: reads SHARED from TX2 IN 0
  const readShTx2Body = [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', tx2In0TailBytes, 'SUB', 'SPLIT', 'DROP',
    3, 'SPLIT', 'SWAP', 1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    B0, 'CAT', 'BIN2NUM',
    'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];

  // HFN_ADD_SHARD for TX 2: `[acc0, acc1, acc2, offInOuts168]` -> `[acc0', acc1', acc2']`
  const addShardTx2Body = [
    'TOALTSTACK',
    ...readOuts168(),
    'FROMALTSTACK', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
  ];

  // HFN_WHIR_OOD_Q for TX 2 (alt top before call: [qStream], returns alt top: [st', rem', qStream']):
  // Stack in: [SH(10), rem(9), st(8), c0(7), c1(6), c2(5), offZ(4), qTh(3), qCnt(2), domShift(1), offA(0)]
  const whirOodQBody = [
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
    1, 6, 'ROLL', 'LSHIFTNUM',
    4,
    EXTRA.HFN_VERIFY_Q, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE',
    12, 'PICK', 9, 'ROLL', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK',
    FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', EXTRA.HFN_ADD_SHARD, 'INVOKE', // + outs168[offA..offA+24]
    'FROMALTSTACK', 24, 'ADD', EXTRA.HFN_ADD_SHARD, 'INVOKE',           // + outs168[offA+24..offA+48]
  ];

  // Optional Stage 4 VerifierMintGate (57 B exact, prepended BEFORE DEPTH 6 NUMEQUALVERIFY on IN 0):
  // Enters at DEPTH == 7: [R_VAULT (61 B, top), commit1 (32 B), af_0, outs168, SHARED, proofHead, pub96]
  // Consumes R_VAULT, enforces minting-NFT custody on OUT 0 + exact 1 immutable 32 B ProofTicket on OUT 1
  // + optional tokenless OUT 2 (R_VAULT_PUB bond refund), exiting at DEPTH == 6 with commit1 on top!
  const verifierMintGateOps = useMintGate ? [
    0, 'OUTPUTBYTECODE', 'EQUALVERIFY',
    0, 'OUTPUTVALUE', Number(minVerifierSats), 'GREATERTHANOREQUAL', 'VERIFY',
    0, 'OUTPUTTOKENCATEGORY', 0, 'UTXOTOKENCATEGORY', 'DUP',
    'ROT', 'EQUALVERIFY',
    32, 'SPLIT', 2, 'EQUALVERIFY',
    0, 'OUTPUTTOKENCOMMITMENT', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
    0, 'OUTPUTTOKENAMOUNT', 'NOT', 'VERIFY',
    1, 'OUTPUTTOKENCATEGORY', 'EQUALVERIFY',
    1, 'OUTPUTTOKENAMOUNT', 'NOT', 'VERIFY',
    1, 'OUTPUTTOKENCOMMITMENT', 'SIZE', 'NIP', 32, 'NUMEQUALVERIFY',
    'TXOUTPUTCOUNT', 2, 'NUMEQUAL', 'NOTIF',
      'TXOUTPUTCOUNT', 3, 'NUMEQUALVERIFY',
      2, 'OUTPUTTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY',
    'ENDIF',
  ] : [];

  // ROLE_HEAD (TX2 IN 0): [pub96(5), proofHead(4), SHARED(3), outs168(2), af_0(1408)(1), commit1(0)] (+ R_VAULT on top if useMintGate)
  const verifyNextQ = (qCount, treeH, stride) => [qCount, 1 << treeH, stride, EXTRA.HFN_VERIFY_Q, 'INVOKE'];
  const roleHead = asm(
    ...verifierMintGateOps,
    'DEPTH', 6, 'NUMEQUALVERIFY',
    'TOALTSTACK',                                             // save commit1 (pushed by redeemStage2!) on altstack
    'SIZE', AF_0_BYTES, 'NUMEQUALVERIFY', 'DROP',             // exact size check on af_0
    'DUP', 'SIZE', 'NIP', OUTS168_BYTES, 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', PUB96_BYTES, 'NUMEQUALVERIFY',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    // Verify commit1 == SHA256("ivc64-t1" || rt_w || rt1 || rt2 || SHA256(SHARED) || SHA256(a_final) || outs168)
    TX1_COMMIT_TAG,
    ...readProofRoot(off.rtWIn0Off), 'CAT',
    ...readProofRoot(off.rt1In0Off), 'CAT',
    ...readProofRoot(off.rt2In0Off), 'CAT',
    2, 'PICK', 'SHA256', 'CAT',
    ...readAFinal(), 'SHA256', 'CAT',
    'SWAP', 'CAT',
    'SHA256',
    'FROMALTSTACK', 'EQUALVERIFY',
    // Enforce `exit_code == 0` (`pub96[48..52] == 0x00000000`)
    2, 'ROLL', 48, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', new Uint8Array(4), 'EQUALVERIFY',

    // 1. Skip rt_w (32 B), read GKR_OUT(464) from IN 2
    'SWAP', 32, 'SPLIT', 'TOALTSTACK', 'DROP',
    ...readGkrOut(),
    32, 'SPLIT', 384, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    'TOALTSTACK',

    // 2. 16-Round Deg-9 Zerocheck (`L1_PLONK_64K`)
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(2, 1272, 24),
    FN_M21.SQZ_EF, 'INVOKE', ...pk17, 'TOALTSTACK',
    new Uint8Array(0), L1P64_LOG_ROWS,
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
    L1P64_LOG_ROWS, 'SWAP', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN_M21.SC_DEG9, 'INVOKE',
    'DUP', ...chkSh(7, 504, 384),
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

    // 3. 16-Round Deg-2 Shift Sumcheck (aux24_w & t_val from outs168[120..168]; sigma_next/col_w/col_p from AUX_OUT(72))
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1296, 24),
    ...readOuts168(), 120, 'SPLIT', 'NIP', 24, 'SPLIT',       // [..., aux24_w, t_val]
    'SWAP', 'TOALTSTACK', 'TOALTSTACK',                       // alt: [aux24_w, t_val]
    ...readAuxOut(), 24, 'SPLIT', 24, 'SPLIT',                // [..., sig_next, sig_col_w, sig_col_p]
    'FROMALTSTACK',                                           // [..., sig_next, sig_col_w, sig_col_p, t_val]
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK', // alt: [aux24_w, sig_col_p, sig_col_w, t_val] | [..., sig_next]
    FN_M21.UNP_EF, 'INVOKE',
    0, L1P64_LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    ...chkSh(6, 888, 384),
    4, 'ROLL', 48, 'SPLIT', 'TOALTSTACK',
    4, 'ROLL', 'OVER', FN_M21.OBS, 'INVOKE', 'TOALTSTACK',
    24, 'SPLIT', 'TOALTSTACK',
    'DUP', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK', 2, 'ROLL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',

    // 4. Initial 2-Tree Batched WHIR Claim
    'FROMALTSTACK', 'FROMALTSTACK',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1320, 24),
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1344, 24),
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

    // 5. WHIR Round 0 (`K_w = 5`, `Q0 = 21`, `H = 26`, outs168: tw0.S @ 0, tw1.S @ 24, tp.S @ 48!)
    th(cfg.foldPow[0]), PLONK64_K_W, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 0, 120),
    1368, th(cfg.queryPow[0]), PLONK64_Q0, PLONK64_TREE0_H, 0, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    4, 'PICK', 72, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    4, 'PICK', 96, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    ...readOuts168(), 48, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', ...pk24To17,
    FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 6. WHIR Round 1 (`K1 = 4`, `Q1 = 16`, `H = 25`, outs168: t10.S @ 72, t11.S @ 96!)
    th(cfg.foldPow[1]), PLONK64_K1, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 120, 96),
    1416, th(cfg.queryPow[1]), PLONK64_Q1, PLONK64_TREE1_H, 72, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 7. WHIR Round 2 (`K2 = 4`, `Q2 = 14`, `H = 23`) + `a_final(6144)` + Final 8-rd SC
    th(cfg.foldPow[2]), PLONK64_K2, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 216, 96),
    3, 'ROLL', ...readAFinal(), FN_M21.OBS, 'INVOKE',
    0, PLONK64_M_FINAL, 6, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    ...chkSh(6, 312, 192),
    ...(cfg.queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(cfg.queryPow[2]), FN_M21.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(PLONK64_Q2, PLONK64_TREE2_H, 3), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    FN_M21.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE_CODE_CORE (TX2 IN 1): [code2(2), AUX_OUT(72)(1), af_1(256)(0)]
  // Wave B: ONLY the 3 `HORNER_BLOB_CANON` calls on `outEvals` (~2.44M ops, down from 6.84M!)
  const roleCodeCore = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', AF_1_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AUX_OUT_BYTES, 'NUMEQUALVERIFY',
    'NIP',
    ...readOutEvals(),
    ...readHeadShared(),
    // 1. sigma_next = HORNER_BLOB_CANON(w_next_eval(384), COLSK(beta_sh))
    1, 'PICK', (L1P_N_COLS_W + L1P_N_COLS_P) * 24, 'SPLIT', 'NIP',
    1, 'PICK', ...slice24(1296), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'TOALTSTACK',
    // 2 & 3. sigma_col_w & sigma_col_p
    'DUP', ...slice24(1320), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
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
  );

  const roleGkr4 = buildRoleGkr4({
    initStPre, rtWIn0Off: off.rtWIn0Off, gkrMeta: meta.gkr4, gkrOutBytes: GKR_OUT_BYTES,
    readPub96, depth: 4, tailCheckOps: ['SIZE', AF_2_BYTES, 'NUMEQUALVERIFY', 'DROP'],
  });

  const roleAir = buildRoleAir({
    initStPre, rtWIn0Off: off.rtWIn0Off, airMeta: meta.air,
    readPub96, readHeadShared, readGkrOut,
    zFullBytes: 504, rZcBytes: 384, alphaAirOff: 1272, depth: 4,
    tailCheckOps: ['SIZE', AF_3_BYTES, 'NUMEQUALVERIFY', 'DROP'],
  });

  return {readAfTx2Body, readShTx2Body, addShardTx2Body, whirOodQBody, roleHead, roleCodeCore, roleGkr4, roleAir};
}

// =========================================================================
// Program Compiler (`buildProgramIvc`) & 2-TX Spend Assembler (`buildSpendTxsIvc`)
// =========================================================================

export function buildProgramIvc(cfg = PLONK64_PROD_CFG, {
  progHash,
  bindNftCommitment = false,
  rtPre = null,
  finalEvalVariant = 'looped16',
  testStaticCtx = null,
  verifierMode = 'legacy',
  sequencerPk33 = null,
  pubBondSats = DEFAULT_PUB_BOND_SATS,
  minVerifierSats = DEFAULT_MIN_VERIFIER_SATS,
} = {}) {
  if (!['legacy', 'seq', 'pub'].includes(verifierMode)) {
    throw new Error(`unknown verifierMode: ${verifierMode}`);
  }
  const useMintGate = verifierMode === 'seq' || verifierMode === 'pub';
  const progHashBytes = parseProgHash(progHash, 'buildProgramIvc');
  const isDev8 = cfg.foldPow[0] === 8 && cfg.queryPow[0] === 8;
  const rtPreHexUse = rtPre
    ? (typeof rtPre === 'string' ? rtPre : Buffer.from(rtPre).toString('hex'))
    : (isDev8 ? RT_PRE_IVC_DEV8_HEX : RT_PRE_IVC_PROD_HEX);
  if (!rtPreHexUse || rtPreHexUse.length !== 64) {
    throw new Error('buildProgramIvc: valid 32-byte rtPre hex is required');
  }
  const rtPreBytes = Uint8Array.from(Buffer.from(rtPreHexUse, 'hex'));

  const off = headOffsetsPlonk64(cfg);
  const initStPre = sha256(sha256(domainHeaderPlonk64(cfg)), B0, rtPreBytes);

  // Build full M21 base defs natively with `twoBufs: true` + POW26 + EVAL_W0_PLONK + stride SQZ_Q_VERIFY!
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant, twoBufs: true});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));

  const replaceAll = new Map([
    [FN_M21.POW_DOM, asm(...buildPow26Ops())],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
    [FN_M21.SQZ_Q_VERIFY, asm(...buildSqzQVerifyStrideBody())],
  ]);
  const allBaseDefs = parsed0.defs.map((d) => {
    const body = replaceAll.has(d.id) ? replaceAll.get(d.id) : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    return asm(body, d.id, 'DEFINE');
  });

  // Shared coreIdMap for both TX 1 and TX 2
  const allBaseIds = new Set(parsed0.defs.map((d) => d.id));
  const coreIdMap = new Map();
  let nextGlob = 0;
  for (const id of HOT_GLOBAL_ORDER) {
    if (allBaseIds.has(id) && nextGlob < GLOBAL_ONE_BYTE_IDS.length) {
      coreIdMap.set(id, GLOBAL_ONE_BYTE_IDS[nextGlob++]);
    }
  }
  let nextT2 = 17;
  const allocT2 = (id) => {
    while (GLOBAL_ONE_BYTE_IDS.includes(nextT2) || LOCAL_ONE_BYTE_POOL.includes(nextT2)) nextT2++;
    if (nextT2 <= 57) return nextT2++;
    throw new Error(`Tier-2 ID overflow for ${id}`);
  };
  for (const d of parsed0.defs) {
    if (!coreIdMap.has(d.id)) coreIdMap.set(d.id, allocT2(d.id));
  }
  for (const id of Object.values(EXTRA)) {
    if (!coreIdMap.has(id)) coreIdMap.set(id, id < 0 ? id : allocT2(id));
  }

  // ---- 1. Build Sub-Blobs for TX 2 (`blob_gkr4` for L=16 & `blob_air`) ----
  const allCoreIds = new Set([...coreIdMap.values()]);
  const coreStub = {
    hierarchical: true,
    allDefinedIds: allCoreIds,
    coreIdMap,
    id: (orig) => {
      const v = coreIdMap.get(orig);
      if (v === undefined) throw new Error(`unknown coreId ${orig}`);
      return v;
    },
  };
  const gkrRes = adaptGkr4BlobForCore(coreStub, {logLeaves: L1P64_LOG_ROWS, maxOpDeltaPerByte: 250});
  const airRes = buildL1PlonkAirBlob({coreIdMap, entryId: AIR_ENTRY_ID, compact: true, pinnedIds: allCoreIds});
  const blobs = {gkr4: gkrRes.blob, air: airRes.blob};
  const meta = {
    gkr4: {len: gkrRes.blob.length, hash: sha256(gkrRes.blob)},
    air: {len: airRes.blob.length, hash: sha256(airRes.blob)},
  };

  // ---- 2. Build TX 2 `code2` & `rStage2Suf` (BFS tree-shaken automatically!) ----
  const scWhirFoldBody = buildScWhirFoldBody();
  const tx2Dispatch = asm(
    'INPUTINDEX',
    'DUP', 'NOT', 'IF', 'DROP', EXTRA.ROLE_HEAD, 'INVOKE',
    'ELSE', 'DUP', 1, 'NUMEQUAL', 'IF', 'DROP', EXTRA.ROLE_CODE_CORE, 'INVOKE',
    'ELSE', 2, 'NUMEQUAL', 'IF', EXTRA.ROLE_GKR4, 'INVOKE',
    'ELSE', EXTRA.ROLE_AIR, 'INVOKE',
    'ENDIF', 'ENDIF', 'ENDIF',
  );
  const tx2Hot = [
    FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
    HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
    FN_M21.UNP_F, FN_M21.OBS,
  ];
  const makeTx1CommonSuf = (cLen, hC1) => {
    const pC1 = pushPrefix(cLen);
    return asm(
      'TXINPUTCOUNT', TX1_N_INPUTS, 'NUMEQUALVERIFY',
      0, 'INPUTBYTECODE', pC1.length, 'SPLIT', 'SWAP', pC1, 'EQUALVERIFY',
      cLen, 'SPLIT', 'DROP', 'DUP', 'SHA256', hC1, 'EQUALVERIFY',
      -1, 'DEFINE', -1, 'INVOKE',
    );
  };
  const vaultPref = verifierMode === 'seq'
    ? (() => {
        if (!(sequencerPk33 instanceof Uint8Array) || sequencerPk33.length !== 33) {
          throw new Error('verifierMode="seq" requires 33-byte compressed sequencerPk33');
        }
        return asm(
          'INPUTINDEX', 'NOT', 'VERIFY',
          3, 'PICK', 'SIZE', 'NIP', 65, 'NUMEQUALVERIFY',
          3, 'ROLL', sequencerPk33, 'CHECKSIGVERIFY',
        );
      })()
    : VAULT_PREF;
  const expectedVaultLen = vaultPref.length + makeTx1CommonSuf(5500, new Uint8Array(32)).length;
  const progPrefix = Uint8Array.from([...pushPrefix(PUB96_BYTES), ...progHashBytes]);

  const buildTx2ForTail = (p2shTail) => {
    const tx2Roles = buildTx2Roles(cfg, off, initStPre, meta, p2shTail, {verifierMode, minVerifierSats});
    const tx2ExtraDefs = [
      asm(asm(...scWhirFoldBody), EXTRA.SC_WHIR_FOLD, 'DEFINE'),
      asm(testStaticCtx ? asm(testStaticCtx) : ctxCode(), EXTRA.HFN_CTX, 'DEFINE'),
      asm(asm(...tx2Roles.readShTx2Body), EXTRA.HFN_READ_SH, 'DEFINE'),
      asm(asm(...tx2Roles.readAfTx2Body), HFN_TX2_READ_AF, 'DEFINE'),
      asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
      asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
      asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
      asm(asm(...tx2Roles.addShardTx2Body), EXTRA.HFN_ADD_SHARD, 'DEFINE'),
      asm(asm(...buildVerifyQBody()), EXTRA.HFN_VERIFY_Q, 'DEFINE'),
      asm(asm(...tx2Roles.whirOodQBody), EXTRA.HFN_WHIR_OOD_Q, 'DEFINE'),
      asm(tx2Roles.roleHead, EXTRA.ROLE_HEAD, 'DEFINE'),
      asm(tx2Roles.roleCodeCore, EXTRA.ROLE_CODE_CORE, 'DEFINE'),
      asm(tx2Roles.roleGkr4, EXTRA.ROLE_GKR4, 'DEFINE'),
      asm(tx2Roles.roleAir, EXTRA.ROLE_AIR, 'DEFINE'),
    ];
    const mappedDefs = remapExternalCalls(
      Uint8Array.from([...allBaseDefs.flatMap((d) => [...d]), ...tx2ExtraDefs.flatMap((d) => [...d])]),
      coreIdMap,
    );
    const mappedDisp = remapExternalCalls(tx2Dispatch, coreIdMap);
    const shook = treeShakeDefs(mappedDefs, mappedDisp, {extraBlobs: [blobs.gkr4, blobs.air]});
    const tx2Mapped = Uint8Array.from([...shook.keptBytes, ...mappedDisp]);
    const cmp = compactCoreBlob(tx2Mapped, coreIdMap, tx2Hot, 9200, 'TX2 CODE_CORE');
    const c2Blob = cmp.blob;
    const hC2 = sha256(c2Blob);
    const pC2 = pushPrefix(c2Blob.length);
    const suf = asm(
      'ROT', 'IF',
        // PRIMARY BRANCH (TX 2 4-input atomic settlement, selector = 1):
        ...(useMintGate
          ? ['INPUTINDEX', 'IF', '2DROP', 'ENDIF'] // -1 B: IN 0 keeps [R_VAULT(top), commit1]; IN 1..3 drop both!
          : ['DROP', 'INPUTINDEX', 'IF', 'DROP', 'ENDIF']),
        'TXINPUTCOUNT', TX2_N_INPUTS, 'NUMEQUALVERIFY',
        0, 'UTXOBYTECODE',
        1,
        'BEGIN',
          'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY',
          '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
        'UNTIL', '2DROP',
        0, 'INPUTBYTECODE', progPrefix.length, 'SPLIT', 'DROP', progPrefix, 'EQUALVERIFY',
        ...(bindNftCommitment ? NFT_COMMITMENT_BIND_OPS : []),
        1, 'INPUTBYTECODE', pC2.length, 'SPLIT', 'SWAP', pC2, 'EQUALVERIFY',
        c2Blob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hC2, 'EQUALVERIFY',
        -1, 'DEFINE', -1, 'INVOKE',
      'ELSE',
        // REVERT BRANCH (permissionless after CSV = 6 blocks, selector = 0):
        'NIP',
        'DEPTH', 1, 'NUMEQUALVERIFY',
        'INPUTINDEX', 'NOT', 'VERIFY',
        'TXINPUTCOUNT', 2, 'LESSTHANOREQUAL', 'VERIFY',
        'TXOUTPUTCOUNT', 'DUP', 2, 'LESSTHANOREQUAL', 'VERIFY',
        2, 'NUMEQUAL', 'IF', 1, 'OUTPUTTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY', 'ENDIF',
        STAGE2_REVERT_CSV_BLOCKS, {raw: Uint8Array.of(0xb2)}, 'DROP',
        0, 'OUTPUTBYTECODE', 'EQUALVERIFY',
        ...(useMintGate
          ? [0, 'OUTPUTVALUE', Number(minVerifierSats), 'GREATERTHANOREQUAL', 'VERIFY']
          : [0, 'OUTPUTVALUE', 0, 'UTXOVALUE', 'NUMEQUALVERIFY']),
        0, 'OUTPUTTOKENCATEGORY', 0, 'UTXOTOKENCATEGORY', 'EQUALVERIFY',
        0, 'OUTPUTTOKENCOMMITMENT', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
        0, 'OUTPUTTOKENAMOUNT', 0, 'UTXOTOKENAMOUNT', 'NUMEQUALVERIFY',
        1,
      'ENDIF',
    );
    const redeemLen = 33 + encLen(expectedVaultLen) + suf.length;
    const exactTail = 1 + encLen(redeemLen);
    return {code2Cmp: cmp, code2Blob: c2Blob, rStage2Suf: suf, redeemStage2Len: redeemLen, p2shTailBytes: exactTail};
  };
  let tx2Res = buildTx2ForTail(255);
  for (let iter = 0; iter < 4; iter++) {
    const next = buildTx2ForTail(tx2Res.p2shTailBytes);
    const done = next.p2shTailBytes === tx2Res.p2shTailBytes && next.code2Blob.length === tx2Res.code2Blob.length;
    tx2Res = next;
    if (done) break;
  }
  const {code2Cmp, code2Blob, rStage2Suf, redeemStage2Len, p2shTailBytes} = tx2Res;

  // ---- 3. Build TX 1 `code1` (BFS tree-shaken automatically; includes Wave B `aux24_w` + `t_val`!) ----
  const tx1Hot = [
    FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
    HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
    FN_M21.UNP_F, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
    FN_M21.MERKLE_PRUNED, FN_M21.POW_DOM, FN_M21.MK_POW,
  ];
  const tx1Dispatch = asm(
    'INPUTINDEX',
    'DUP', 'NOT', 'IF', 'DROP', TX1_ROLE.HUB, 'INVOKE',
    'ELSE',
      'DUP', 'UTXOBYTECODE', HELPER_PREF.length, 'SPLIT', 'NIP', vaultPref, 'SWAP', 'CAT',
      0, 'UTXOBYTECODE', 'EQUALVERIFY',
      'DUP', 5, 'LESSTHAN', 'IF', 'DROP', TX1_ROLE.T01, 'INVOKE',
      'ELSE', 7, 'NUMEQUAL', 'IF', TX1_ROLE.DATA, 'INVOKE',
      'ELSE', TX1_ROLE.T2, 'INVOKE', 'ENDIF', 'ENDIF',
    'ENDIF',
  );
  const buildTx1ForLen = (estLen) => {
    const r = buildTx1Roles(estLen, rtPreBytes, rStage2Suf, {verifierMode, vaultPref, pubBondSats});
    const tx1ExtraDefs = [
      asm(asm(...buildFoldT0BaseK3Ops((x) => x)), EXTRA.FOLD_T0_BASE_K3, 'DEFINE'),
      asm(asm(...r.readShTx1Body), EXTRA.HFN_READ_SH, 'DEFINE'),
      asm(asm(...buildUnpackSibs2Body()), EXTRA.HFN_UNPACK_SIBS2, 'DEFINE'),
      asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
      asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
      asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
      asm(asm(...buildAddShardFromInputsBody()), EXTRA.HFN_ADD_SHARD, 'DEFINE'),
      asm(asm(...buildAddOodShFromInputsBody(504)), EXTRA.HFN_ADD_OOD_SH, 'DEFINE'),
      asm(asm(...r.tpreFoldBody), EXTRA.HFN_TPRE_FOLD, 'DEFINE'),
      asm(asm(...buildSliceLeavesBody()), EXTRA.HFN_SLICE_LEAVES, 'DEFINE'),
      asm(asm(...buildMerkleVerifyBody()), EXTRA.HFN_MERKLE_VERIFY, 'DEFINE'),
      asm(asm(...buildPushYbiBody()), EXTRA.HFN_PUSH_YBI, 'DEFINE'),
      asm(asm(...buildPairLeavesBody()), EXTRA.HFN_PAIR_LEAVES, 'DEFINE'),
      asm(asm(...buildUnpackColskBody()), EXTRA.HFN_UNPACK_COLSK, 'DEFINE'),
      asm(r.roleTx1Hub, TX1_ROLE.HUB, 'DEFINE'),
      asm(r.roleT01, TX1_ROLE.T01, 'DEFINE'),
      asm(r.roleT2, TX1_ROLE.T2, 'DEFINE'),
      asm(r.roleData, TX1_ROLE.DATA, 'DEFINE'),
    ];
    const mappedDefs = remapExternalCalls(
      Uint8Array.from([...allBaseDefs.flatMap((d) => [...d]), ...tx1ExtraDefs.flatMap((d) => [...d])]),
      coreIdMap,
    );
    const mappedDisp = remapExternalCalls(tx1Dispatch, coreIdMap);
    const shook = treeShakeDefs(mappedDefs, mappedDisp);
    const tx1Mapped = Uint8Array.from([...shook.keptBytes, ...mappedDisp]);
    return compactCoreBlob(tx1Mapped, coreIdMap, tx1Hot, 6500, 'TX1 CODE');
  };
  let code1Cmp = buildTx1ForLen(5400);
  for (let iter = 0; iter < 4; iter++) {
    const len = code1Cmp.blob.length;
    const next = buildTx1ForLen(len);
    code1Cmp = next;
    if (next.blob.length === len) break;
  }
  const code1Blob = code1Cmp.blob;
  const hCode1 = sha256(code1Blob);
  const rCommonSuf = makeTx1CommonSuf(code1Blob.length, hCode1);

  const lockingVault  = Uint8Array.from([...vaultPref, ...rCommonSuf]);
  const lockingHelper = Uint8Array.from([...HELPER_PREF, ...rCommonSuf]);
  if (lockingVault.length !== expectedVaultLen) {
    throw new Error(`lockingVault length drift: ${lockingVault.length} != ${expectedVaultLen}`);
  }
  if (lockingVault.length > 201 || lockingHelper.length > 201) {
    throw new Error(`R_VAULT=${lockingVault.length} B / R_HELPER=${lockingHelper.length} B out of bounds!`);
  }

  return {
    lockingVault,
    lockingHelper,
    rStage2Suf,
    redeemStage2Len,
    p2shTailBytes,
    code1Blob,
    code2Blob,
    code1Stats: code1Cmp,
    code2Stats: code2Cmp,
    blobs,
    meta,
    progHash: progHashBytes,
    progHashHex: Buffer.from(progHashBytes).toString('hex'),
    rtPre: rtPreBytes,
    rtPreHex: rtPreHexUse,
    cfg,
    bindNftCommitment,
    verifierMode,
    sequencerPk33,
    pubBondSats,
    minVerifierSats,
    off,
  };
}

/**
 * Assemble the complete atomic 2-TX (`TX 1 ~80.8 KB` + `TX 2 ~31.6 KB`) BCH-2026 settlement
 * for a real Rust `L1_PLONK_64K` IVC proof (`outer_proof.bin` + `pub_stmt.bin`)!
 */
export function buildSpendTxsIvc(prog, proofBytes, pubStmtBytes, finalOutputs, {
  vaultSats = 1_000_000n,
  helperSats = 20_000n,
  stage2HelperSats = 14_000n,
  tx1Inputs = null,
  allowProgHashMismatch = false,
  vaultNftCommitment = null,
  tx1VaultToken = null,
  signTx1Seq = null,
  helper1Sats = null,
} = {}) {
  if (pubStmtBytes.length !== 128) throw new Error(`pubStmtBytes must be 128 B`);
  const proofProgHash = pubStmtBytes.subarray(0, PROG_HASH_BYTES);
  if (!allowProgHashMismatch && Buffer.compare(proofProgHash, prog.progHash) !== 0) {
    throw new Error(`proof PROG_HASH_GL16 mismatch with R_VAULT!`);
  }
  const parsed = parseOuterPlonk64KProof(proofBytes, prog.rtPre, pubStmtBytes, prog.cfg);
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
    Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1,
    Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u24le), pos2,
  ]));

  const aux24W = encodeEF(efMul(parsed.fFinal, parsed.wFinal));
  const tVal24 = encodeEF(parsed.tVal);
  const auxOut = Uint8Array.from(Buffer.concat([
    encodeEF(parsed.sigmaNext),
    encodeEF(parsed.sigmaColW),
    encodeEF(parsed.sigmaColP),
  ]));
  const gkrOut = Uint8Array.from(Buffer.concat([
    parsed.gkrV.stFinal,
    parsed.gkrV.rLeafBytes,
    parsed.gkrV.finalClaimBytes,
    parsed.gkrV.lamFinalBytes,
  ]));
  const airOut = Uint8Array.from(Buffer.concat([encodeEF(parsed.airEval), encodeEF(parsed.leafEqComb)]));

  const sibsW   = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE0_H, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique), T0_W_SIB_A, T0_W_SIB_B);
  const sibsPre = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE0_H, parsed.t0PLeaves, parsed.sibP, parsed.q0Unique), T0_PRE_SIB_A, T0_PRE_SIB_B);
  const sibsT1  = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique), T1_SIB_A, T1_SIB_B);
  const sibsT2  = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE2_H, parsed.t2Leaves, parsed.sib2, parsed.q2Unique), T2_SIB_TOT, 0);

  const tw0Out48 = computeOut48(W26, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK64_M1, 0, Q0_SPLIT);
  const tw1Out48 = computeOut48(W26, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK64_M1, Q0_SPLIT, parsed.q0Unique.length);
  const tpOut24  = computeOut24Pre(parsed.t0PLeaves, parsed.gamma0);
  const t10Out48 = computeOut48(W25, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK64_M2, 0, Q1_SPLIT);
  const t11Out48 = computeOut48(W25, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK64_M2, Q1_SPLIT, parsed.q1Unique.length);

  const roots96 = Uint8Array.from(Buffer.concat([parsed.rtW, parsed.rt1, parsed.rt2]));
  const outs168 = Uint8Array.from(Buffer.concat([
    tw0Out48.subarray(0, 24),
    tw1Out48.subarray(0, 24),
    tpOut24,
    t10Out48.subarray(0, 24),
    t11Out48.subarray(0, 24),
    aux24W,
    tVal24,
  ]));
  const commit1 = sha256(TX1_COMMIT_TAG, roots96, sha256(shared), sha256(parsed.aFinalBytes), outs168);
  const redeemStage2 = Uint8Array.from([
    0x20, ...commit1, ...pushPrefix(prog.lockingVault.length), ...prog.lockingVault, ...prog.rStage2Suf,
  ]);
  if (redeemStage2.length !== prog.redeemStage2Len) {
    throw new Error(`redeemStage2 length drift: ${redeemStage2.length} != ${prog.redeemStage2Len}`);
  }
  const lockingStage2 = Uint8Array.from([0xaa, 0x20, ...sha256(sha256(redeemStage2)), 0x87]);

  const t0w0L = padExact(concatLeaves(parsed.t0WLeaves, 0, Q0_SPLIT), T0W0_ALL_BYTES);
  const t0w1L = padExact(concatLeaves(parsed.t0WLeaves, Q0_SPLIT, parsed.q0Unique.length), T0W1_ALL_BYTES);
  const t0pL  = padExact(concatLeaves(parsed.t0PLeaves, 0, parsed.q0Unique.length), T0P_ALL_BYTES);
  const t1_0L = padExact(concatLeaves(parsed.t1Leaves, 0, Q1_SPLIT), T1_0_ALL_BYTES);
  const t1_1L = padExact(concatLeaves(parsed.t1Leaves, Q1_SPLIT, parsed.q1Unique.length), T1_1_ALL_BYTES);
  const t2_0L = padExact(concatLeaves(parsed.t2Leaves, 0, Q2_SPLIT1), T2_0_ALL_BYTES);
  const t2_1L = padExact(concatLeaves(parsed.t2Leaves, Q2_SPLIT1, Q2_SPLIT2), T2_1_LA_BYTES + T2_1_LB_BYTES);
  const t2_2L = padExact(concatLeaves(parsed.t2Leaves, Q2_SPLIT2, parsed.q2Unique.length), T2_2_ALL_BYTES);

  // ---- TX 1 (9 inputs: IN 0 = R_VAULT, IN 1..8 = R_HELPER) ----
  const isSeq = prog.verifierMode === 'seq';
  const isPub = prog.verifierMode === 'pub';
  const sig65Placeholder = new Uint8Array(65);
  const tx1Items = [
    isSeq
      ? [prog.code1Blob, sig65Placeholder, roots96, shared, t0pL]               // 0: TX1_HUB (R_VAULT_SEQ)
      : [prog.code1Blob, roots96, shared, t0pL],                                // 0: TX1_HUB (legacy / R_VAULT_PUB)
    [tw0Out48, sibsW.len2, sibsW.sibPadA, t0w0L],                               // 1: TREE_W_0
    [tw1Out48, sibsW.sibPadB, t2_0L, t2_1L.subarray(0, T2_1_LA_BYTES)],         // 2: TREE_W_1
    [t10Out48, sibsT1.len2, sibsT1.sibPadA, t1_0L],                             // 3: TREE1_0
    [t11Out48, sibsPre.len2, sibsPre.sibPadA, t1_1L],                           // 4: TREE1_1 + PM26
    [sibsT2.len2, sibsT2.sibPadA],                                              // 5: TREE2_0 (4 + M23)
    [sibsPre.sibPadB],                                                          // 6: TREE2_1 (5)
    [parsed.aFinalBytes, t0w1L, tpOut24],                                       // 7: DATA_AF + PF21
    [sibsT1.sibPadB, t2_1L.subarray(T2_1_LA_BYTES), t2_2L],                     // 8: TREE2_2 (5)
  ];
  const tx1Unl = tx1Items.map((its) => pushes(its));
  const tokOut = finalOutputs.find((o) => o.token);
  const vaultToken = tx1VaultToken ?? (tokOut
    ? (vaultNftCommitment
        ? {...tokOut.token, nft: {capability: tokOut.token.nft?.capability ?? 'mutable', commitment: Uint8Array.from(vaultNftCommitment)}}
        : tokOut.token)
    : (vaultNftCommitment
        ? {amount: 0n, category: new Uint8Array(32).fill(0x5a), nft: {capability: 'mutable', commitment: Uint8Array.from(vaultNftCommitment)}}
        : undefined));
  const tx1Out0Sats = isPub ? vaultSats + prog.pubBondSats : vaultSats;
  const h1Sats = helper1Sats ?? (isPub ? helperSats + prog.pubBondSats : helperSats);
  const tx1SourceOutputs = tx1Unl.map((_, i) => ({
    lockingBytecode: i === 0 ? prog.lockingVault : prog.lockingHelper,
    valueSatoshis: i === 0 ? vaultSats : (i === 1 ? h1Sats : helperSats),
    ...(i === 0 && vaultToken ? {token: vaultToken} : {}),
  }));
  const tx1Outputs = Array.from({length: TX2_N_INPUTS}, (_, i) => ({
    lockingBytecode: lockingStage2,
    valueSatoshis: i === 0 ? tx1Out0Sats : stage2HelperSats,
    ...(i === 0 && vaultToken ? {token: vaultToken} : {}),
  }));
  const tx1 = {
    version: 2,
    locktime: 0,
    inputs: tx1Unl.map((u, i) => ({
      outpointTransactionHash: tx1Inputs ? tx1Inputs[i].txidBytes : new Uint8Array(32).fill(0x50 + i),
      outpointIndex: tx1Inputs ? tx1Inputs[i].vout : i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: tx1Outputs,
  };
  if (isSeq && signTx1Seq) {
    const sig65 = signTx1Seq({tx: tx1, sourceOutputs: tx1SourceOutputs, coveredBytecode: prog.lockingVault});
    if (!(sig65 instanceof Uint8Array) || sig65.length !== 65) {
      throw new Error(`signTx1Seq must return 65-byte Schnorr sig+sighash, got ${sig65?.length}`);
    }
    tx1Items[0][1] = sig65;
    tx1Unl[0] = pushes(tx1Items[0]);
    tx1.inputs[0].unlockingBytecode = tx1Unl[0];
  }
  const tx1Raw = encodeTransaction(tx1);
  const tx1TxidUi = hashTransactionUiOrder(tx1Raw);

  // ---- TX 2 (4 inputs spending TX 1's 4 P2SH32 outputs; ONE disjoint 6,144 B `a_final`, 0 B ballast!) ----
  const af0 = parsed.aFinalBytes.subarray(0, AF_0_BYTES);
  const af1 = parsed.aFinalBytes.subarray(AF_0_BYTES, AF_0_BYTES + AF_1_BYTES);
  const af2 = parsed.aFinalBytes.subarray(AF_0_BYTES + AF_1_BYTES, AF_0_BYTES + AF_1_BYTES + AF_2_BYTES);
  const af3 = parsed.aFinalBytes.subarray(AF_0_BYTES + AF_1_BYTES + AF_2_BYTES);
  const tx2Items = [
    [pub96, parsed.proofHead, shared, outs168, af0],                            // 0: HEAD
    [prog.code2Blob, auxOut, af1],                                              // 1: CODE_CORE
    [prog.blobs.gkr4, parsed.gkr4Bytes, gkrOut, af2],                           // 2: GKR4(L=16)
    [prog.blobs.air, parsed.outEvals, airOut, af3],                             // 3: L1_PLONK_AIR
  ];
  const tx2Unl = tx2Items.map((its) => pushes([...its, Uint8Array.of(1), redeemStage2]));
  const tx2 = {
    version: 2,
    locktime: 0,
    inputs: tx2Unl.map((u, i) => ({
      outpointTransactionHash: tx1TxidUi,
      outpointIndex: i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs: finalOutputs,
  };
  const tx2Raw = encodeTransaction(tx2);

  return {
    tx1, tx1Raw, tx1Bytes: tx1Raw.length, tx1SourceOutputs, tx1Unl, tx1Items,
    tx2, tx2Raw, tx2Bytes: tx2Raw.length, tx2SourceOutputs: tx1Outputs, tx2Unl, tx2Items,
    tx1TxidUi, lockingStage2, redeemStage2, commit1, parsed, shared,
    totalBytes: tx1Raw.length + tx2Raw.length,
  };
}

/**
 * Build the permissionless `OP_CHECKSEQUENCEVERIFY >= 6` revert transaction that returns a
 * stalled `R_STAGE2` Vault UTXO (from an uncompleted or forged TX 1) directly back to `R_VAULT`
 * with exact BCH satoshi and CashToken NFT/FT preservation (0 sat loss to the Vault)!
 */
export function buildRevertTxIvc(prog, tx1TxidUi, redeemStage2, vaultStage2Output, {
  feeInput = null,
  changeOutput = null,
  bountyOutput = null,
  revertVaultSats = null,
  sequenceNumber = STAGE2_REVERT_CSV_BLOCKS,
} = {}) {
  const revertUnl = pushes([new Uint8Array(0), redeemStage2]);
  const inputs = [{
    outpointTransactionHash: tx1TxidUi,
    outpointIndex: 0,
    sequenceNumber,
    unlockingBytecode: revertUnl,
  }];
  const sourceOutputs = [vaultStage2Output];
  const outputs = [{
    lockingBytecode: prog.lockingVault,
    valueSatoshis: revertVaultSats ?? vaultStage2Output.valueSatoshis,
    ...(vaultStage2Output.token ? {token: vaultStage2Output.token} : {}),
  }];
  if (feeInput) {
    inputs.push({
      outpointTransactionHash: feeInput.txid,
      outpointIndex: feeInput.vout,
      sequenceNumber: 0,
      unlockingBytecode: feeInput.unlockingBytecode ?? new Uint8Array(0),
    });
    sourceOutputs.push(feeInput.output);
    if (changeOutput) outputs.push(changeOutput);
  } else if (bountyOutput) {
    outputs.push(bountyOutput);
  }
  const tx = {version: 2, locktime: 0, inputs, outputs};
  const raw = encodeTransaction(tx);
  return {tx, raw, bytes: raw.length, sourceOutputs};
}
