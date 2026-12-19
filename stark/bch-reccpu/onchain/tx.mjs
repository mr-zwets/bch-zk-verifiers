// Complete End-to-End 1-Transaction, 12-Input `<= 100 KB` Standard BCH-2026 CashVM Verifier
// for 1-Hop `L0a (RV32IM M16) -> On-Chain L1_PLONK (32,768 x 32w + 8p)` (`128.21 b` conservative [BCIKS20] Johnson!):
//   - Outer 2-Tree Batched SHA256-WHIR (`M_w = 20`, `M_pre = 18`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//     `ds = [2, 1]`, `H = [25, 24, 23]`, `Q = [21, 16, 13]`, `M_FINAL = 7` = `128 EFs = 3,072 B`, `pow <= 28`)
//   - Reuses 100% bit-exact Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, `7,344 B` proof)
//   - Full 160-constraint `L1_PLONK` AIR + 4-frac GKR-LogUp leaf (`l1_plonk_air_cashvm.mjs`)
//   - Immutable `RT_PRE` shared identically by `fib`, `rollup`, and ALL `L0a` guest ELFs
//   - Full CashToken NFT+FT covenant `CTX` output introspection bound into `PubStmtBytes[96..128]`
//   - Single `70 B <= 201 B` bare-P2S locking bytecode `R` across ALL `12` inputs
//   - `0 B` dummy padding, `0 B` malleability, `sizeConstant: true` (worst-case `maxSibs` sibling layout!)
//
// Exact 12-Input Layout (every input `<= 9,660 B`, every op-cost `< 92%`, total tx `<= 100,000 B`):
//   IN  0: HEAD              [pub96(96), proofHead(5160), SHARED(1765), T2_0_La(1536)]
//   IN  1: CODE_CORE         [blob1, AUX_OUT(120)]
//   IN  2: GKR4              [blob_gkr4(811), gkr4_bytes(7344), GKR_OUT(440), T0w0_La(768)]
//   IN  3: L1_PLONK_AIR      [blob_air(4643), outEvals(1344), AIR_OUT(48), a_final(3072)]
//   IN  4: TREE_W_0   (11)   [OUT48(48), len2(2), sibs_w0(7552), T0w0_Lb(2048)]
//   IN  5: TREE_W_1   (10)   [OUT48(48), len2(2), sibs_w1(6912), T0w1_All(2560)]
//   IN  6: TREE_PRE_0 (11)   [OUT24(24), len2(2), sibs_p0(7552)]
//   IN  7: TREE_PRE_1 (10)   [OUT24(24), len2(2), sibs_p1(6912)]
//   IN  8: TREE1_0    ( 8)   [OUT48(48), len2(2), sibs_t1_0(5376), T1_0_La(1536)]
//   IN  9: TREE1_1    ( 8)   [OUT48(48), len2(2), sibs_t1_1(5376), T1_1_La(1536)]
//   IN 10: TREE2_0    ( 7)   [len2(2), sibs_t2_0(4608), T0p0_All(704), T0p1_All(640), T1_0_Lb(1536), T2_0_Lb(1152)]
//   IN 11: TREE2_1    ( 6)   [len2(2), sibs_t2_1(4000), T1_1_Lb(1536), T2_1_All(2304)]
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {ctxCode} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, INV_2, sha256, u32le, u16le, encodeEF, efAdd, efMul, efSq, efZero,
  fPow, evalEqJS, evalFinalMleJS, powVecBase, shardPrunedMultiproof,
} from '../../recursive-rv32im/onchain/lib/js_ref.mjs';
import {
  FN_M21, HFN_M21, HOT_GLOBAL_ORDER, INV_32, INV_16,
  maxSibs, buildCoreDefsM21, buildRecCoreOpsDefsM21, adaptGkr4BlobForCore,
} from './lib/outer_kernels_m21.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls, compactProgramV2,
} from './lib/compact_v2.mjs';
import {GFN, gkr4Geometry} from './lib/gkr4_cashvm.mjs';
import {
  L1P_LOG_ROWS, L1P_N_COLS_W, L1P_N_COLS_P, L1P_N_NEXT_W, L1P_DEG_ZC,
  PLONK_K_W, PLONK_K_PRE, PLONK_K1, PLONK_K2, PLONK_M1, PLONK_M2, PLONK_M_FINAL,
  PLONK_FINAL_POLY_BYTES, PLONK_TREE0_H, PLONK_TREE1_H, PLONK_TREE2_H,
  PLONK_LEAF_W_BYTES, PLONK_LEAF_PRE_BYTES, PLONK_LEAF1_BYTES, PLONK_LEAF2_BYTES,
  PLONK_Q0, PLONK_Q1, PLONK_Q2, PLONK_OUT_EVALS_BYTES,
  INV_8, W30_INV, W28_INV, W27_INV, W25, W24,
  PLONK_PROD_CFG, PLONK_DEV8_CFG,
  domainHeaderPlonk, parseOuterPlonkProof,
  buildL1PlonkAirBlob, buildFoldT0BaseK3Ops, buildEvalW0PlonkOps,
  buildPackFp128Ops, buildFinalEval128Ops,
} from './lib/l1_plonk_air_cashvm.mjs';
import {SHL} from '../../recursive-rv32im/onchain/lib/kernels.mjs';
import {pk24To17} from '../../recursive-rv32im/onchain/lib/rec_ops.mjs';

const B0 = Uint8Array.of(0);
const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const INV2_EF24 = encodeEF([INV_2, 0n, 0n]);

// Canonical immutable `RT_PRE` commitments (bit-for-bit identical for `fib`, `rollup`, and ALL `L0a` ELFs!)
export const RT_PRE_PROD_HEX = '0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee';
export const RT_PRE_DEV8_HEX = 'f5bd204bd45e381187440955b1c22e1154c81f4bb7ddd788012ecaa8e1a2b5bc';

export const N_INPUTS = 12;
export const INPUT_LABELS = Object.freeze([
  'HEAD', 'CODE_CORE', 'GKR4(L=15)', 'L1_PLONK_AIR',
  'TREE_W_0(11)', 'TREE_W_1(10)', 'TREE_PRE_0(11)', 'TREE_PRE_1(10)',
  'TREE1_0(8)', 'TREE1_1(8)', 'TREE2_0(7)', 'TREE2_1(6)',
]);

export const PUB96_BYTES = 96;
export const SHARED_PREF_LEN = 1512;
export const AUX_OUT_BYTES = 120; // aux24_w(24) || sigma_next(24) || t_val(24) || sigma_col_w(24) || sigma_col_p(24)
export const GKR_OUT_BYTES = 440; // st_after_gkr(32) || r_leaf(360) || gkr_final_claim(24) || lam_final(24)
export const AIR_OUT_BYTES = 48;  // air_eval(24) || leaf_eq_comb(24)
export const GKR4_PROOF_BYTES = gkr4Geometry(L1P_LOG_ROWS).proofBytes; // 7,344 B

// Exact leaf sharding & mathematical worst-case pruned Merkle sibling byte targets:
//   H=25: 11 leaves -> 236 sibs (7,552 B); 10 leaves -> 216 sibs (6,912 B)
//   H=24:  8 leaves -> 168 sibs (5,376 B)
//   H=23:  7 leaves -> 144 sibs (4,608 B);  6 leaves -> 125 sibs (4,000 B)
export const Q0_SPLIT = 11;
export const Q1_SPLIT = 8;
export const Q2_SPLIT = 7;
export const T0_SIB_PAD_TARGETS = [maxSibs(PLONK_TREE0_H, Q0_SPLIT) * 32, maxSibs(PLONK_TREE0_H, PLONK_Q0 - Q0_SPLIT) * 32]; // [7552, 6912]
export const T1_SIB_PAD_TARGETS = [maxSibs(PLONK_TREE1_H, Q1_SPLIT) * 32, maxSibs(PLONK_TREE1_H, PLONK_Q1 - Q1_SPLIT) * 32]; // [5376, 5376]
export const T2_SIB_PAD_TARGETS = [maxSibs(PLONK_TREE2_H, Q2_SPLIT) * 32, maxSibs(PLONK_TREE2_H, PLONK_Q2 - Q2_SPLIT) * 32]; // [4608, 4000]

// Fixed leaf chunk sizes (exact leaf boundaries, 0 B malleability!)
const T0W0_LA_BYTES  = 3 * PLONK_LEAF_W_BYTES;                       //   768 B on IN 2 (last push)
const T0W0_LB_BYTES  = (Q0_SPLIT - 3) * PLONK_LEAF_W_BYTES;          // 2,048 B on IN 4 (last push)
const T0W1_ALL_BYTES = (PLONK_Q0 - Q0_SPLIT) * PLONK_LEAF_W_BYTES;   // 2,560 B on IN 5 (last push)
const T0P0_ALL_BYTES = Q0_SPLIT * PLONK_LEAF_PRE_BYTES;              //   704 B on IN 10 (push 2)
const T0P1_ALL_BYTES = (PLONK_Q0 - Q0_SPLIT) * PLONK_LEAF_PRE_BYTES; //   640 B on IN 10 (push 3)
const T1_0_LA_BYTES  = 4 * PLONK_LEAF1_BYTES;                        // 1,536 B on IN 8 (last push)
const T1_0_LB_BYTES  = (Q1_SPLIT - 4) * PLONK_LEAF1_BYTES;           // 1,536 B on IN 10 (push 4)
const T1_1_LA_BYTES  = 4 * PLONK_LEAF1_BYTES;                        // 1,536 B on IN 9 (last push)
const T1_1_LB_BYTES  = (PLONK_Q1 - Q1_SPLIT - 4) * PLONK_LEAF1_BYTES;// 1,536 B on IN 11 (push 2)
const T2_0_LA_BYTES  = 4 * PLONK_LEAF2_BYTES;                        // 1,536 B on IN 0 (last push)
const T2_0_LB_BYTES  = (Q2_SPLIT - 4) * PLONK_LEAF2_BYTES;           // 1,152 B on IN 10 (last push)
const T2_1_ALL_BYTES = (PLONK_Q2 - Q2_SPLIT) * PLONK_LEAF2_BYTES;    // 2,304 B on IN 11 (last push)

// Pre-mapping IDs for extra helpers & roles inside `CODE_CORE` (`blob1`)
// After hierarchical mapping: Tier 0 = `0..9`, Tier 2 = `17..57` + `-4..-12`, outlines = `-20..-127`.
// Tier 1 (`10..16`) and `58..127` stay 100% FREE for `blob_gkr4` (`IN 2`) and `blob_air` (`IN 3`)!
const EXTRA = {
  FOLD_T0_BASE_K3: 55,
  SC_WHIR_FOLD:    -4,
  HFN_CTX:         -5,
  HFN_READ_SH:     -6,
  HFN_UNPACK_SIBS: -7,
  ROLE_HEAD:       -8,
  ROLE_CODE_CORE:  -9,
  ROLE_GKR4:       -10,
  ROLE_AIR:        -11,
  ROLE_T01:        -12,
  ROLE_TPRE:       -13,
  ROLE_T2:         -14,
};
const SUB_BLOB_LOAD_ID = -2;
const AIR_ENTRY_ID = 98;

const encLen = (n) => pushPrefix(n).length + n;
const IN0_TAIL_BYTES = encLen(T2_0_LA_BYTES); // 1,539 B

export function headOffsetsPlonk(cfg) {
  const fp = (i) => (cfg.foldPow[i] > 0 ? 8 : 0);
  const qp = (i) => (cfg.queryPow[i] > 0 ? 8 : 0);

  const pubHdr = pushPrefix(PUB96_BYTES); // 2 B
  const pubOff = pubHdr.length;           // 2
  const rtWLen = 32;
  const zcLen = L1P_LOG_ROWS * L1P_DEG_ZC * 24;   // 3,240
  const shLen = L1P_LOG_ROWS * 48 + 48;           //   768 (15x48 + sigma_shift + sigma_shift_pre)
  const r0Len = PLONK_K_W * 48 + fp(0) + 32 + 24 + qp(0); // 240 + 8 + 56 + 8 = 312
  const r1Len = PLONK_K1 * 48 + fp(1) + 32 + 24 + qp(1);  // 192 + 8 + 56 + 8 = 264
  const r2PreLen = PLONK_K2 * 48 + fp(2);                 // 192 + 8 = 200
  const finLen = PLONK_M_FINAL * 48 + qp(2);              // 336 + 8 = 344
  const pheadLen = rtWLen + zcLen + shLen + r0Len + r1Len + r2PreLen + finLen; // 5,160 for prod!
  const phHdr = pushPrefix(pheadLen);     // 3 B
  const phOff = pubOff + PUB96_BYTES + phHdr.length; // 101
  const shStart = phOff + pheadLen;
  return {pubOff, rtWLen, zcLen, shLen, r0Len, r1Len, r2PreLen, finLen, pheadLen, phHdr, phOff, shStart};
}

// Strict push readers (verify exact pushdata header & length -> 0 B malleability!)
const readFirstPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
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

const readPub96    = () => readFirstPush(0, PUB96_BYTES);
const readAuxOut   = () => readLastPush(1, AUX_OUT_BYTES);
const readGkrOut   = () => readFromEnd(2, GKR_OUT_BYTES, encLen(T0W0_LA_BYTES));
const readOutEvals = () => readFromEnd(3, PLONK_OUT_EVALS_BYTES, encLen(AIR_OUT_BYTES) + encLen(PLONK_FINAL_POLY_BYTES));
const readAirOut   = () => readFromEnd(3, AIR_OUT_BYTES, encLen(PLONK_FINAL_POLY_BYTES));
const readAFinal   = () => readLastPush(3, PLONK_FINAL_POLY_BYTES);
const readHeadShared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];

// Helper: unpack `[len2, sibPad, targetLen]` -> `[sibsExact]`, verifying exact targetLen AND all-zero pad tail!
function buildUnpackSibsBody() {
  // Stack in: [len2(2), sibPad(1), targetLen(0)] -> [sibsExact(0)]
  return [
    'OVER', 'SIZE', 'NIP', 'OVER', 'NUMEQUALVERIFY',
    'ROT', 'DUP', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
    'DUP', 'ROT', 'LESSTHANOREQUAL', 'VERIFY',
    'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
  ];
}

// Helper: slice `leaves` to exact `(qSlice.length / 4) * leafBytes` and verify any unused duplicate-query tail is all 0x00!
function sliceExactLeaves(leafBytes) {
  // Stack in: [leaves(1), qSlice(0)] -> [leavesExact(1), qSlice(0)]
  return [
    'SIZE', 2, 'RSHIFTNUM', leafBytes, 'MUL',
    'ROT', 'SWAP', 'SPLIT',
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    'SWAP',
  ];
}

// =========================================================================
// Role Builders (all use raw FN_M21 / HFN_M21 / EXTRA IDs, then remapped via coreIdMap!)
// =========================================================================

// ROLE_HEAD (IN 0): [pub96(3), proofHead(2), SHARED(1), T2_0_La(0)]
function buildRoleHead(cfg, off, initStPre) {
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const chkSh = (shD, offB, lenB) => [
    shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY',
  ];
  const ops = [];

  // 0. Exact stack depth & push lengths
  ops.push(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T2_0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', PUB96_BYTES, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'DROP',                                        // [proofHead(1), SHARED(0)]
  );

  // 1. Check rt_w == SHARED[0..32], read GKR_OUT (from IN 2) -> set st = st_after_gkr!
  ops.push(
    'SWAP', 32, 'SPLIT', 'TOALTSTACK',                        // alt: [remPhead] | [SHARED(1), rt_w(0)]
    ...chkSh(1, 0, 32),                                       // [SHARED(0)]
    ...readGkrOut(),                                          // [SHARED(1), GKR_OUT(440)]
    32, 'SPLIT', 360, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // [SHARED(2), st_after_gkr(1), gkr_cl_24(0)]
    'TOALTSTACK',                                             // alt: [remPhead, gkr_cl_24] | [SHARED(1), st(0)]
  );

  // 2. 15-Round Deg-9 Zerocheck (`L1_PLONK` AIR + 4-frac GKR4 Leaf)
  ops.push(
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(2, 1296, 24), // alpha_air
    FN_M21.SQZ_EF, 'INVOKE', ...pk17, 'TOALTSTACK',           // alt: [remPhead, gkr_cl_24, alpha_lu_pk]
    // Squeeze tau_zc (15 EFs = 360 B)
    new Uint8Array(0), L1P_LOG_ROWS,
    'BEGIN',
      'ROT', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                            // alt: [remPhead, gkr_cl_24, alpha_lu_pk, tau_zc]
    // Compute initial zc_claim = alpha_lu * (-gkr_final_claim) = alpha_lu * (P_PK - gkr_cl_pk)
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [SHARED, st, tau, alpha_lu, gkr_cl_24]
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE',
    'OVER', FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', // [SHARED, st, tau, alpha_lu, cl0, cl1, cl2]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [remPhead, alpha_lu]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [remPhead, alpha_lu, tau]
    // Slice zcStream(3,240 B) from remPhead
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [..., cl0..cl2, tau, alpha_lu, remPhead]
    off.zcLen, 'SPLIT', 'TOALTSTACK',                         // alt: [postZcPhead]
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',                // alt: [postZcPhead, tau, alpha_lu] | [SHARED(5), st(4), cl0..cl2, zcStream(0)]
    L1P_LOG_ROWS, 'SWAP', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN_M21.SC_DEG9, 'INVOKE',                                 // [SHARED(6), empty(5), st'(4), zc0..zc2, r_zc(0)]
    'DUP', ...chkSh(7, 576, 360),
    5, 'ROLL', 'DROP',                                        // drop empty zcStream
    // Observe outEvals (1,344 B from IN 3)
    4, 'ROLL', ...readOutEvals(), FN_M21.OBS, 'INVOKE', 'TOALTSTACK', // alt: [postZcPhead, tau, alpha_lu, st'']
    // Check eq_tau * air_eval + alpha_lu * leaf_eq_comb == zc_claim
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [SHARED, zc0..zc2, r_zc, st'', alpha_lu, tau]
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',                // alt: [postZcPhead, st'', alpha_lu] | [..., r_zc, tau]
    FN_M21.EVAL_EQ, 'INVOKE',                                 // [SHARED, zc0..zc2, eq_tau_pk]
    ...readAirOut(), 24, 'SPLIT',                             // [..., eq_tau_pk, air24, leaf24]
    ...pk24To17, 'FROMALTSTACK', HFN_M21.MULE_RAW, 'INVOKE',  // alt: [postZcPhead, st''] | [..., eq_tau_pk, air24, alpha_lu*leaf]
    'ROT', 'ROT', ...pk24To17, HFN_M21.MULE_RAW, 'INVOKE',
    'ADD', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',                   // [SHARED(2), postZcPhead(1), st''(0)]
  );

  // 3. 15-Round Deg-2 Shift Sumcheck (`w_next[0..16]`)
  ops.push(
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1320, 24), // beta_sh
    ...readAuxOut(),                                          // [SHARED(3), remPhead(2), st(1), AUX_OUT(120)]
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',       // [..., aux24_w(4), sig_next(3), t_val(2), sig_col_w(1), sig_col_p(0)]
    4, 'ROLL', 'TOALTSTACK',                                  // alt: [aux24_w]
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',                 // alt: [aux24_w, sig_col_p, sig_col_w, t_val] | [SHARED, remPhead, st, sig_next]
    FN_M21.UNP_EF, 'INVOKE',
    0, L1P_LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',                                 // [SHARED(6), remPhead'(5), st'(4), sh0..sh2, r_sh(0)]
    ...chkSh(6, 936, 360),
    // Read [sigma_shift(24) || sigma_shift_pre(24)] (48 B) & observe!
    4, 'ROLL', 48, 'SPLIT', 'TOALTSTACK',                     // alt: [..., remPhead''] | [SHARED, st', sh0..sh2, sigSh48]
    4, 'ROLL', 'OVER', FN_M21.OBS, 'INVOKE', 'TOALTSTACK',    // alt: [..., remPhead'', st'']
    24, 'SPLIT', 'TOALTSTACK',                                // alt: [..., remPhead'', st'', sigShPre24] | [SHARED, sh0..sh2, sigSh24]
    'DUP', 'TOALTSTACK',                                      // alt: [..., remPhead'', st'', sigShPre24, sigSh24]
    FN_M21.UNP_EF, 'INVOKE',
    // Pop t_val from beneath 4 alt items:
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // [..., ss0..ss2, sigSh24, sigShPre24, st'', remPhead'', t_val]
    4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK', 2, 'ROLL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    // alt: [aux24_w, sig_col_p, sig_col_w, sigSh24, sigShPre24, st'', remPhead''] | [..., ss0..ss2, t_val]
    FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // 4. Initial 2-Tree Batched WHIR Claim:
  //    `(sig_col_w + eta * sigSh) + beta_pre * (sig_col_p + eta * sigShPre)`
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK',                           // [SHARED(2), remPhead(1), st(0)]
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1344, 24), // gamma_col
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1368, 24), // eta
    ...pk17, 'TOALTSTACK',                                    // alt: [aux24_w, sig_col_p, sig_col_w, sigSh, sigShPre, eta_pk]
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1392, 24), // beta_pre
    ...pk17,                                                  // [SHARED(3), remPhead(2), st(1), beta_pre_pk(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // [..., beta_pre(5), eta(4), sigShPre(3), sigSh(2), sigColW(1), sigColP(0)]
    ...pk24To17, 'TOALTSTACK',                                // alt: [aux24_w, sigColP_pk]
    ...pk24To17, 'TOALTSTACK',                                // alt: [aux24_w, sigColP_pk, sigColW_pk]
    ...pk24To17, 2, 'PICK', HFN_M21.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'ADD', FN_M21.CANON17, 'INVOKE',          // wPart = sigColW + eta*sigSh
    'TOALTSTACK',                                             // alt: [aux24_w, sigColP_pk, wPart]
    ...pk24To17, FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',     // alt: [aux24_w, wPart] | [..., beta_pre, eta*sigShPre, sigColP]
    'ADD', FN_M21.CANON17, 'INVOKE',
    HFN_M21.MULE_RAW, 'INVOKE',                               // beta_pre * pPart
    'FROMALTSTACK', 'ADD', FN_M21.CANON17, 'INVOKE',
    FN_M21.UNPK_SK, 'INVOKE',                                 // [SHARED(5), remPhead(4), st(3), cl0..cl2] | alt: [aux24_w]
    5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK', // alt: [aux24_w, qStream]
  );

  const addShardS = (inIdx) => [
    ...readFirstPush(inIdx, 48), 24, 'SPLIT', 'DROP', FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
  ];
  const verifyNextQ = (qCount, treeH) => [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    qCount, 'SPLIT', 'TOALTSTACK',
    qCount, 1 << treeH, 3, 'ROLL', 3, 'ROLL',
    FN_M21.SQZ_Q_VERIFY, 'INVOKE',
  ];

  // 5. WHIR Round 0 (`K_w = 5`, fold PoW at `s == 0`, `Q0 = 21`, `H = 25`; `Tree_w = IN 4,5`, `Tree_pre = IN 6,7`)
  ops.push(
    th(cfg.foldPow[0]), PLONK_K_W, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 96, 120),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 32, 32),                               // rt1
    4, 'ROLL', 'SWAP', FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(5, 1416, 24), // z_ood_0
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',                // y_ood_0
    'SWAP', 'OVER', FN_M21.OBS, 'INVOKE',
    ...(cfg.queryPow[0] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(cfg.queryPow[0]), FN_M21.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(PLONK_Q0, PLONK_TREE0_H),
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(10, 1440, 24), // gamma_0
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',         // alt: [aux24_w, qStream, remPhead, st']
    3, 'ROLL', FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE', // + gamma_0 * y_ood_0
    ...addShardS(4), ...addShardS(5),                         // + sumS_w0 + sumS_w1
    // + scale_pre * (sumS_p0 + sumS_p1), where scale_pre = beta_pre * (1 - a0[3]) * (1 - a0[4])!
    3, 'PICK', 1392, HFN_M21.GET_PK17, 'INVOKE',              // beta_pre
    4, 'PICK', 168, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    4, 'PICK', 192, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',                                 // scale_pre_pk
    ...readFirstPush(6, 24), ...pk24To17,
    ...readFirstPush(7, 24), ...pk24To17, 'ADD', FN_M21.CANON17, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',                           // [SHARED, cl0..cl2, st', remPhead]
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',                          // [SHARED, remPhead, st', cl0..cl2]
  );

  // 6. WHIR Round 1 (`K1 = 4`, fold PoW at `s == 0`, `Q1 = 16`, `H = 24`; `Tree1 = IN 8,9`)
  ops.push(
    th(cfg.foldPow[1]), PLONK_K1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 216, 96),
    4, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',
    'DUP', ...chkSh(6, 64, 32),                               // rt2
    4, 'ROLL', 'SWAP', FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(5, 1464, 24), // z_ood_1
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',                // y_ood_1
    'SWAP', 'OVER', FN_M21.OBS, 'INVOKE',
    ...(cfg.queryPow[1] > 0 ? ['FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', th(cfg.queryPow[1]), FN_M21.CHK_POW, 'INVOKE'] : []),
    'FROMALTSTACK', 'SWAP',
    ...verifyNextQ(PLONK_Q1, PLONK_TREE1_H),
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(10, 1488, 24), // gamma_1
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',
    3, 'ROLL', FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    ...addShardS(8), ...addShardS(9),
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 7. WHIR Round 2 (`K2 = 4`, fold PoW at `s == 0`, `Q2 = 13`, `H = 23`) + `a_final (3,072 B from IN 3)` + Final 7-rd SC!
  ops.push(
    th(cfg.foldPow[2]), PLONK_K2, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 312, 96),
    // Observe a_final (3,072 B from IN 3!)
    3, 'ROLL', ...readAFinal(), FN_M21.OBS, 'INVOKE',         // [SHARED(5), remPhead(4), cl0..cl2, st'(0)]
    0, PLONK_M_FINAL, 6, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',                                 // [SHARED(6), remPhead'(5), st'(4), cl0..cl2, alphas_fin(0)]
    ...chkSh(6, 408, 168),
    ...(cfg.queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(cfg.queryPow[2]), FN_M21.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(PLONK_Q2, PLONK_TREE2_H), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',           // qStream empty!
    FN_M21.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',                            // whir_claim == aux24_w (verified in IN 1!)
    'DROP',                                                   // drop SHARED
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  return asm(...ops);
}

// ROLE_CODE_CORE (IN 1): [blob1(1), AUX_OUT(120B)(0)]
function buildRoleCodeCore() {
  const ops = [
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', AUX_OUT_BYTES, 'NUMEQUALVERIFY',
    'NIP',                                                    // [AUX_OUT(0)]
    ...readOutEvals(),                                        // [AUX_OUT(1), outEvals(0)]
    ...readHeadShared(),                                      // [AUX_OUT(2), outEvals(1), SH(0)]

    // 1. aux24_w = EVAL_FINAL_MLE(a_final, alphas_fin) * W_FINAL_V
    'DUP', 96, 'SPLIT', 'NIP', 480, 'SPLIT', 'DROP',          // zFull (480 B)
    1, 'PICK', 576, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',     // rZc (360 B)
    2, 'PICK', 936, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',     // rSh (360 B)
    3, 'PICK', 1344, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // gammaCol
    4, 'PICK', 1320, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // betaSh
    5, 'PICK', 1368, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // eta
    FN_M21.EVAL_W0_M21, 'INVOKE',                             // [AUX_OUT, outEvals, SH, w0, w1, w2]
    // + gamma_0 * eq(pow_15(z_ood_0), z1) + sumW(IN 4) + sumW(IN 5)
    3, 'PICK', 1416, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // zOod0
    4, 'PICK', 216, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',     // z1 (15 EFs = 360 B)
    HFN_M21.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 1440, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNPF_FAST, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    ...[4, 5].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    ]),
    // + gamma_1 * eq(pow_11(z_ood_1), z2) + sumW(IN 8) + sumW(IN 9)
    3, 'PICK', 1464, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // zOod1
    4, 'PICK', 312, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',     // z2 (11 EFs = 264 B)
    HFN_M21.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 1488, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNPF_FAST, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    ...[8, 9].flatMap((idx) => [
      ...readFirstPush(idx, 48), 24, 'SPLIT', 'NIP', FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    ]),
    ...readAFinal(),                                          // a_final (3,072 B)
    4, 'PICK', 408, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',     // alphas_fin (7 EFs = 168 B)
    FN_M21.EVAL_FINAL_MLE, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [aux24_w]

    // 2. sigma_next = HORNER_BLOB_CANON(w_next_eval(384B), COLSK(beta_sh))
    1, 'PICK', (L1P_N_COLS_W + L1P_N_COLS_P) * 24, 'SPLIT', 'NIP',
    1, 'PICK', 1320, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNPF_FAST, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 3. t_val = EVAL_SHIFT_T_15(r_zc, r_sh)
    'DUP', 576, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    1, 'PICK', 936, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    FN_M21.EVAL_SHIFT_T_15, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 4. sigma_col_w = HORNER_BLOB_CANON(w_eval(768B), COLSK(gamma_col))
    // 5. sigma_col_p = HORNER_BLOB_CANON(p_eval(192B), COLSK(gamma_col))
    'DUP', 1344, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNPF_FAST, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    // [AUX_OUT(5), outEvals(4), SH(3), G0(2), G1(1), G2(0)]
    4, 'PICK', L1P_N_COLS_W * 24, 'SPLIT', 'DROP',            // w_eval (768 B)
    3, 'PICK', 3, 'PICK', 3, 'PICK',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
    4, 'ROLL', L1P_N_COLS_W * 24, 'SPLIT', 'NIP', L1P_N_COLS_P * 24, 'SPLIT', 'DROP', // p_eval (192 B)
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
    'NIP', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

// ROLE_GKR4 (IN 2): [blob_gkr4(3), gkr4_bytes(7344)(2), GKR_OUT(440)(1), T0w0_La(768)(0)]
function buildRoleGkr4(initStPre, gkrMeta) {
  return asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0W0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', GKR_OUT_BYTES, 'NUMEQUALVERIFY',
    'TOALTSTACK',                                             // alt: [GKR_OUT]
    'SWAP', 'DUP', 'SHA256', gkrMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',   // [gkr4_bytes]
    // st_gkr_init = OBS(initStPre, rt_w)
    initStPre, ...readHeadShared(), 32, 'SPLIT', 'DROP', FN_M21.OBS, 'INVOKE',
    // pubStmt128 = pub96 || CTX()
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    'ROT',                                                    // [st_gkr_init, pubStmt128, gkr4_bytes]
    GFN.GKR4_VERIFY, 'INVOKE',                                // [st_final(32), r_leaf(360), final_claim(24), lam_final(24)]
    'CAT', 'CAT', 'CAT',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// ROLE_AIR (IN 3): [blob_air(3), outEvals(1344)(2), AIR_OUT(48)(1), a_final(3072)(0)]
function buildRoleAir(initStPre, airMeta) {
  return asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', PLONK_FINAL_POLY_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AIR_OUT_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [AIR_OUT]
    'DUP', 'SIZE', 'NIP', PLONK_OUT_EVALS_BYTES, 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SHA256', airMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',   // [outEvals(0)]
    // Read SHARED & GKR_OUT
    ...readHeadShared(),                                      // [outEvals(1), SH(0)]
    'DUP', 576, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',         // r_zc(360)
    ...readGkrOut(), 32, 'SPLIT', 'NIP', 360, 'SPLIT',        // [outEvals, SH, r_zc, r_leaf, cl24||lam24]
    24, 'SPLIT', 'NIP',                                       // lam_gkr_24
    // Compute lam_air = -lam_gkr = P_PK - lam_gkr
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'TOALTSTACK',                                             // alt: [AIR_OUT, lam_air_24]
    // Re-squeeze (gamma_lu, beta_lu) from OBS(OBS(initStPre, rt_w), pub96 || CTX())
    2, 'PICK', 32, 'SPLIT', 'DROP',                           // rt_w
    initStPre, 'SWAP', FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',                                  // [..., st1, g0, g1, g2]
    ...pk17,                                                  // gamma_lu_pk
    // beta_air = -(gamma_lu + 1) = P_PK - (gamma_lu + 1) = P_PK - 1 - gamma_lu
    FN_M21.P_PK, 'INVOKE', '1SUB', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'SWAP', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',  // [..., beta_air_24, st2, gamma_air_24 (=beta_lu)]
    'NIP', 'SWAP',                                            // [..., gamma_air_24, beta_air_24]
    // Build chals(96) = alpha_air || gamma_air || beta_air || lam_air
    4, 'ROLL', 1296, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // alpha_air_24 (consumed SH!)
    'ROT', 'CAT', 'SWAP', 'CAT', 'FROMALTSTACK', 'CAT',       // [outEvals(3), r_zc(2), r_leaf(1), chals(0)]
    3, 'ROLL', 'SWAP',                                        // [r_zc(3), r_leaf(2), outEvals(1), chals(0)]
    AIR_ENTRY_ID, 'INVOKE',                                   // [out48]
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// ROLE_T01 (IN 4, 5: Tree_w H=25, K=5, M1=15; IN 8, 9: Tree1 H=24, K=4, M2=11)
function buildRoleTreeWAnd1() {
  const isT0 = ['INPUTINDEX', 6, 'LESSTHAN']; // IN 4, 5 -> Tree_w; IN 8, 9 -> Tree1
  const ops = [
    'DEPTH', 4, 'NUMEQUALVERIFY',
    ...isT0, 'IF',
      'INPUTINDEX', 4, 'NUMEQUAL', 'IF',
        // IN 4: [OUT48, len2, sibs(7552), T0w0_Lb(2048)] -> leaves = T0w0_La(IN 2) || T0w0_Lb
        'DUP', 'SIZE', 'NIP', T0W0_LB_BYTES, 'NUMEQUALVERIFY',
        ...readLastPush(2, T0W0_LA_BYTES), 'SWAP', 'CAT',
        'ROT', 'ROT',
      'ELSE',
        // IN 5: [OUT48, len2, sibs(6912), T0w1_All(2560)]
        'DUP', 'SIZE', 'NIP', T0W1_ALL_BYTES, 'NUMEQUALVERIFY',
        'ROT', 'ROT',
      'ENDIF',
    'ELSE',
      // IN 8: [OUT48, len2, sibs(5376), T1_0_La(1536)] + T1_0_Lb(IN 10)
      // IN 9: [OUT48, len2, sibs(5376), T1_1_La(1536)] + T1_1_Lb(IN 11)
      'DUP', 'SIZE', 'NIP', T1_0_LA_BYTES, 'NUMEQUALVERIFY',
      'INPUTINDEX', 8, 'NUMEQUAL', 'IF',
        ...readFromEnd(10, T1_0_LB_BYTES, encLen(T2_0_LB_BYTES)),
      'ELSE',
        ...readFromEnd(11, T1_1_LB_BYTES, encLen(T2_1_ALL_BYTES)),
      'ENDIF',
      'CAT',
      'ROT', 'ROT',
    'ENDIF',
    // Stack: [OUT48(3), leaves(2), len2(1), sibPad(0)]
    3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
    ...isT0, 'IF',
      'INPUTINDEX', 4, 'NUMEQUAL', 'IF', T0_SIB_PAD_TARGETS[0], 'ELSE', T0_SIB_PAD_TARGETS[1], 'ENDIF',
    'ELSE',
      T1_SIB_PAD_TARGETS[0],
    'ENDIF',
    EXTRA.HFN_UNPACK_SIBS, 'INVOKE',                          // [OUT48(2), leaves(1), sibs(0)]
    ...readHeadShared(),                                      // [OUT48(3), leaves(2), sibs(1), SH(0)]

    // Extract qSlice & lo:
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'INPUTINDEX', 4, 'NUMEQUAL', 'IF', Q0_SPLIT * 4, 'SPLIT', 'DROP', 0, 'ELSE', Q0_SPLIT * 4, 'SPLIT', 'NIP', Q0_SPLIT, 'ENDIF',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'INPUTINDEX', 8, 'NUMEQUAL', 'IF', Q1_SPLIT * 4, 'SPLIT', 'DROP', 0, 'ELSE', Q1_SPLIT * 4, 'SPLIT', 'NIP', Q1_SPLIT, 'ENDIF',
    'ENDIF',
    'TOALTSTACK',                                             // alt: [lo] | [OUT48(4), leaves(3), sibs(2), SH(1), qSlice(0)]
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    // Slice leaves to exact unique count (0 B malleability if duplicate query occurred!)
    3, 'ROLL', 'SWAP',
    ...isT0, 'IF', ...sliceExactLeaves(PLONK_LEAF_W_BYTES), 'ELSE', ...sliceExactLeaves(PLONK_LEAF1_BYTES), 'ENDIF',
    'SWAP', 3, 'ROLL', 'SWAP',                                // Wait: restore [OUT48(4), leavesExact(3), sibs(2), SH(1), qSlice(0)]
    // Let's trace that reorder carefully!
    // Before 3 ROLL: [OUT48(4), leaves(3), sibs(2), SH(1), qSlice(0)]
    // After 3 ROLL, SWAP: [OUT48(4), sibs(3), SH(2), leaves(1), qSlice(0)]
    // After sliceExactLeaves: [OUT48(4), sibs(3), SH(2), leavesExact(1), qSlice(0)]
    // Keep clean order: [OUT48(4), sibs(3), SH(2), leavesExact(1), qSlice(0)] -> let's roll sibs & SH cleanly:
    // Actually: `3 ROLL` moves sibs to top? No! From [OUT48(4), sibs(3), SH(2), leavesExact(1), qSlice(0)]:
    // Put leavesExact back at depth 3 -> `TOALTSTACK` qSlice, `ROT` sibs, `ROT` SH, `FROMALTSTACK` qSlice!
  ];
  // Replace last awkward line cleanly by popping it!
  ops.length -= 4;
  ops.push(
    'TOALTSTACK', 'ROT', 'ROT', 'FROMALTSTACK',               // [OUT48(4), leavesExact(3), sibs(2), SH(1), qSlice(0)]
    // Build Merkle layerBlob
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', ...isT0, 'IF', PLONK_LEAF_W_BYTES, 'ELSE', PLONK_LEAF1_BYTES, 'ENDIF', 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', ...isT0, 'NOTIF', 32, 'SPLIT', 'NIP', 'ENDIF', 32, 'SPLIT', 'DROP', // rt_w or rt1
    ...isT0, 'IF', PLONK_TREE0_H, 'ELSE', PLONK_TREE1_H, 'ENDIF',
    'ROT', 5, 'PICK',
    FN_M21.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',                                        // drop sibs -> [OUT48(3), leaves(2), SH(1), qSlice(0)]

    // gamma & gp = gamma^(lo + 2)
    1, 'PICK', ...isT0, 'IF', 1440, 'ELSE', 1488, 'ENDIF', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    HFN_M21.UNPF_FAST, 'INVOKE', ...pk17,
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',                       // alt: [gp_S, gamma_S] | stack: [OUT48(5), leaves(4), SH(3), qSlice(2), gamma(1), gp(0)]

    // Single MK_POW(wInvDom, 6) -> [T0..T5, b24] (7 items!)
    ...isT0, 'IF', W30_INV, 'ELSE', W28_INV, 'ENDIF', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    9, 'PICK',                                                // qSlice (depth 2 + 7 = 9!)
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    new Uint8Array(0), 'TOALTSTACK',
    9, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 'IF', ...isT0, 'IF', 1 << PLONK_TREE0_H, 'ELSE', 1 << PLONK_TREE1_H, 'ENDIF', 'SWAP', 'SUB', 'ENDIF',
      FN_M21.POW25, 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      ...isT0, 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', 'DROP',                        // drop [T0..T5, b24] (7 items!)
    'FROMALTSTACK',                                           // uBlob

    // Evaluate sumW using INV_2 odd-M padding trick (`M1=15 -> 16`, `M2=11 -> 12`) then double ONCE!
    'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 0, 'TOALTSTACK', 'TOALTSTACK',
    1, 'PICK',
    ...isT0, 'IF', 216, 'SPLIT', 'NIP', 360, 'ELSE', 312, 'SPLIT', 'NIP', 264, 'ENDIF', 'SPLIT', 'DROP',
    INV2_EF24, 'CAT',                                         // pad z1(360->384) or z2(264->288) with INV_2!
    FN_M21.PREP_EQ2, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', ...isT0, 'IF', (PLONK_M1 + 1) / 2, 'ELSE', (PLONK_M2 + 1) / 2, 'ENDIF', 'SWAP',
      FN_M21.EVAL_EQ_POW_BASE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK',
      'OVER', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', HFN_M21.MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'FROMALTSTACK', 'DUP', 'ADD', FN_M21.CANON17, 'INVOKE',   // x2 undoes INV_2 factor!
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    ...isT0, 'IF', 2 * (PLONK_M1 + 1), 'ELSE', 2 * (PLONK_M2 + 1), 'ENDIF',
    'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', HFN_M21.PK17_TO_24, 'INVOKE',
    4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',             // OUT48[24..48] == sumW!

    // Pair leaves with ybi & fold -> check sumS against OUT48[0..24]
    'DROP',                                                   // drop qSlice -> [OUT48, leaves, SH]
    ...isT0, 'IF', 96, 'SPLIT', 'NIP', 120, 'ELSE', 216, 'SPLIT', 'NIP', 96, 'ENDIF', 'SPLIT', 'DROP', 'SWAP',
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', ...isT0, 'IF', PLONK_LEAF_W_BYTES, 'ELSE', PLONK_LEAF1_BYTES, 'ENDIF', 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                           // drop sentinel -1
    'FROMALTSTACK', 'FROMALTSTACK',                           // [..., gamma_S, gp_S]
    ...isT0, 'IF', INV_32, 'ELSE', INV_16, 'ENDIF', 'MUL', FN_M21.CANON17, 'INVOKE', 'SWAP',
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',

    'DEPTH', 2, 'SUB', 'ROLL',                                // alphas blob
    ...isT0, 'IF',
      24, 'SPLIT', 'SWAP', FN_M21.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      24, 'SPLIT', 'SWAP', FN_M21.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
    'ENDIF',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',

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
      'ROT', HFN_M21.MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK',
      ...isT0, 'IF', 11, 'ELSE', 12, 'ENDIF', 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN_M21.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    24, 'SPLIT', 'DROP', 'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
  return asm(...ops);
}

// ROLE_TPRE (IN 6, 7: Tree_pre H=25, K_pre=3, 64 B leaves, hardcoded immutable RT_PRE, NO sumW!)
function buildRoleTreePre(rtPre) {
  const isP0 = ['INPUTINDEX', 6, 'NUMEQUAL'];
  const ops = [
    // Stack in: [OUT24(2), len2(1), sibPad(0)] (leaves stored on IN 10!)
    'DEPTH', 3, 'NUMEQUALVERIFY',
    ...isP0, 'IF',
      ...readFromEnd(10, T0P0_ALL_BYTES, encLen(T0P1_ALL_BYTES) + encLen(T1_0_LB_BYTES) + encLen(T2_0_LB_BYTES)),
    'ELSE',
      ...readFromEnd(10, T0P1_ALL_BYTES, encLen(T1_0_LB_BYTES) + encLen(T2_0_LB_BYTES)),
    'ENDIF',
    'ROT', 'ROT',                                             // [OUT24(3), leaves(2), len2(1), sibPad(0)]
    3, 'PICK', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
    ...isP0, 'IF', T0_SIB_PAD_TARGETS[0], 'ELSE', T0_SIB_PAD_TARGETS[1], 'ENDIF',
    EXTRA.HFN_UNPACK_SIBS, 'INVOKE',                          // [OUT24(2), leaves(1), sibs(0)]
    ...readHeadShared(),                                      // [OUT24(3), leaves(2), sibs(1), SH(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    ...isP0, 'IF', Q0_SPLIT * 4, 'SPLIT', 'DROP', 0, 'ELSE', Q0_SPLIT * 4, 'SPLIT', 'NIP', Q0_SPLIT, 'ENDIF',
    'TOALTSTACK',                                             // alt: [lo] | [OUT24(4), leaves(3), sibs(2), SH(1), qSlice(0)]
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    3, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK_LEAF_PRE_BYTES),
    'TOALTSTACK', 'ROT', 'ROT', 'FROMALTSTACK',               // [OUT24(4), leavesExact(3), sibs(2), SH(1), qSlice(0)]

    // Merkle verify against immutable RT_PRE!
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', PLONK_LEAF_PRE_BYTES, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    rtPre, PLONK_TREE0_H, 'ROT', 5, 'PICK',
    FN_M21.MERKLE_PRUNED, 'INVOKE',
    2, 'ROLL', 'DROP',                                        // [OUT24(3), leaves(2), SH(1), qSlice(0)]

    // Compute gamma_0 & gp = gamma_0^(lo+2) * INV_8 -> save on altstack
    1, 'PICK', 1440, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN_M21.UNPF_FAST, 'INVOKE', ...pk17,
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    INV_8, 'MUL', FN_M21.CANON17, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK',                               // alt: [gp_scaled, gamma_0]

    // MK_POW(W28_INV, 6) -> ybi = W28_INV^idx onto altstack above sentinel -1
    W28_INV, 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    7, 'PICK',                                                // qSlice (depth 0 + 7 = 7!)
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', 'DROP',                        // drop [T0..T5, b24]
    'DROP',                                                   // drop qSlice -> [OUT24(2), leaves(1), SH(0)]

    // Slice alphas_0[0..3] (72 B = SHARED[96..168]), pair leaves with ybi!
    96, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', 'SWAP',          // [OUT24, alphas3(72), leaves]
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      'SIZE', PLONK_LEAF_PRE_BYTES, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                           // drop sentinel -1; alt top->bot: [gamma_0, gp_scaled]
    0, 'TOALTSTACK',                                          // alt top->bot: [acc=0, gamma_0, gp_scaled]

    // Unpack alphas3 -> [a0_pk, a1_pk, R2_0, R2_1, R2_2] (5 items!)
    'DEPTH', 2, 'SUB', 'ROLL',
    24, 'SPLIT', 'SWAP', FN_M21.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
    24, 'SPLIT', 'SWAP', FN_M21.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',

    // Fold every leaf via FOLD_T0_BASE_K3 (depth of next [leaf, ybi] pair below 5 items = 6, 6!)
    'BEGIN',
      6, 'ROLL', 6, 'ROLL',
      EXTRA.FOLD_T0_BASE_K3, 'INVOKE',
      FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [..., folded(3), acc(2), gamma(1), gp(0)]
      '2DUP', FN_M21.MULE_PK, 'INVOKE', 'TOALTSTACK',         // alt: [gp_next]
      'SWAP', 'TOALTSTACK',                                   // alt: [gp_next, gamma]
      'ROT', HFN_M21.MULE_RAW, 'INVOKE', 'ADD', 'TOALTSTACK', // alt: [gp_next, gamma, acc']!
      5, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    HFN_M21.PK17_TO_24, 'INVOKE', 'TOALTSTACK',
    'BEGIN', 'DROP', 'DEPTH', 1, 'NUMEQUAL', 'UNTIL',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  ];
  return asm(...ops);
}

// ROLE_T2 (IN 10: Tree2_0 H=23, K2=4, 7 leaves; IN 11: Tree2_1 H=23, K2=4, 6 leaves; m_fin=7 = 128 EFs!)
function buildRoleTree2() {
  const leafBytes = PLONK_LEAF2_BYTES;
  const isT20 = ['INPUTINDEX', 10, 'NUMEQUAL'];
  const ops = [
    ...isT20, 'IF',
      // IN 10: [len2(5), sibPad(4608)(4), T0p0_All(704)(3), T0p1_All(640)(2), T1_0_Lb(1536)(1), T2_0_Lb(1152)(0)]
      'DEPTH', 6, 'NUMEQUALVERIFY',
      'DUP', 'SIZE', 'NIP', T2_0_LB_BYTES, 'NUMEQUALVERIFY',
      ...readLastPush(0, T2_0_LA_BYTES), 'SWAP', 'CAT',        // leaves = T2_0_La(IN 0) || T2_0_Lb
      'SWAP', 'SIZE', T1_0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
      'SWAP', 'SIZE', T0P1_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
      'SWAP', 'SIZE', T0P0_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
      'ROT', 'ROT',                                           // [leaves, len2, sibPad]
      T2_SIB_PAD_TARGETS[0],
    'ELSE',
      // IN 11: [len2(3), sibPad(4000)(2), T1_1_Lb(1536)(1), T2_1_All(2304)(0)]
      'DEPTH', 4, 'NUMEQUALVERIFY',
      'DUP', 'SIZE', 'NIP', T2_1_ALL_BYTES, 'NUMEQUALVERIFY',
      'SWAP', 'SIZE', T1_1_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
      'ROT', 'ROT',                                           // [leaves, len2, sibPad]
      T2_SIB_PAD_TARGETS[1],
    'ENDIF',
    EXTRA.HFN_UNPACK_SIBS, 'INVOKE',                          // [leaves, sibs]
    ...readHeadShared(),                                      // [leaves, sibs, SH]
    // Extract q2_u slice (0..Q2_SPLIT on IN 10, Q2_SPLIT..end on IN 11) from SHARED
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    ...isT20, 'IF', Q2_SPLIT * 4, 'SPLIT', 'DROP', 'ELSE', Q2_SPLIT * 4, 'SPLIT', 'NIP', 'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',                       // [leaves(3), sibs(2), SH(1), q2Slice(0)]
    3, 'ROLL', 'SWAP', ...sliceExactLeaves(leafBytes),
    'TOALTSTACK', 'ROT', 'ROT', 'FROMALTSTACK',               // [leavesExact(3), sibs(2), SH(1), q2(0)]

    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', leafBytes, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',       // rt2
    PLONK_TREE2_H, 'ROT', 5, 'PICK',
    FN_M21.MERKLE_PRUNED, 'INVOKE',                           // [leaves(3), sibs(2), SH(1), q2(0)]
    // Save alphas_2 (96 B = SHARED[312..408]) on altstack!
    1, 'PICK', 312, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
    -1, 'TOALTSTACK',
    W27_INV, 6, FN_M21.MK_POW, 'INVOKE',
    7, 'PICK',                                                // q2 (depth 0 + 7 = 7!)
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', 'DROP',                        // drop [T0..T5, b24]
    new Uint8Array(0), 4, 'PICK',                             // [leaves, sibs, SH, q2, "", leaves]
    'BEGIN',
      'SIZE', leafBytes, 'SUB', 'SPLIT',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                           // drop sentinel -1
    'FROMALTSTACK',                                           // alphas_2 (96 B)
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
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
    FN_M21.PACK_FP, 'INVOKE',                                 // [c_0..c_127]
    'BEGIN',
      'FROMALTSTACK',
      FN_M21.FINAL_EVAL, 'INVOKE',                            // [c_0..c_127, u^127, v0, v1, v2]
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

export function buildProgram(cfg = PLONK_PROD_CFG, {
  rtPre = null,
  finalEvalVariant = 'looped16',
  compact = true,
  maxCodeLen = 9600,
  testStaticCtx = null,
} = {}) {
  const isDev8 = cfg.foldPow[0] === 8 && cfg.queryPow[0] === 8;
  const rtPreBytes = rtPre
    ? (typeof rtPre === 'string' ? Uint8Array.from(Buffer.from(rtPre, 'hex')) : Uint8Array.from(rtPre))
    : Uint8Array.from(Buffer.from(isDev8 ? RT_PRE_DEV8_HEX : RT_PRE_PROD_HEX, 'hex'));
  if (rtPreBytes.length !== 32) throw new Error('buildProgram: rtPre must be 32 bytes');

  const off = headOffsetsPlonk(cfg);
  const initStPre = sha256(sha256(domainHeaderPlonk(cfg)), B0, rtPreBytes);

  // 1. Build base WHIR defs & swap in L1_PLONK-specific PACK_FP(128), FINAL_EVAL(128), EVAL_W0_PLONK, FOLD_T0_BASE_K3!
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant: 'looped16'});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));

  const replaceMap = new Map([
    [FN_M21.PACK_FP, asm(...buildPackFp128Ops(FN_M21.PACK_FP_64))],
    [FN_M21.FINAL_EVAL, asm(...buildFinalEval128Ops((x) => x, finalEvalVariant))],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
  ]);
  const unusedBaseIds = new Set([FN_M21.SQE, FN_M21.SUBE, HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.UNP_FWD_PK]);
  const baseDefsArr = [];
  for (const d of parsed0.defs) {
    if (unusedBaseIds.has(d.id)) continue;
    const body = replaceMap.has(d.id)
      ? replaceMap.get(d.id)
      : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    baseDefsArr.push(asm(body, d.id, 'DEFINE'));
  }
  baseDefsArr.push(asm(asm(...buildFoldT0BaseK3Ops((x) => x)), EXTRA.FOLD_T0_BASE_K3, 'DEFINE'));
  const baseRaw = Uint8Array.from(baseDefsArr.flatMap((x) => [...x]));
  const baseIds = parseProgramDefs(baseRaw).defs.map((d) => d.id);

  // 2. Hierarchical ID mapping: Tier 0 (`0..9`) = HOT_GLOBAL_ORDER, Tier 2 (`17..57`) = remaining base defs!
  const coreIdMap = new Map();
  for (let i = 0; i < HOT_GLOBAL_ORDER.length; i++) {
    coreIdMap.set(HOT_GLOBAL_ORDER[i], GLOBAL_ONE_BYTE_IDS[i]);
  }
  const used = new Set([...coreIdMap.values(), ...LOCAL_ONE_BYTE_POOL]);
  const freeTier2 = [];
  for (let x = 17; x <= 57; x++) if (!used.has(x)) freeTier2.push(x);
  let ti = 0;
  for (const id of baseIds) {
    if (!coreIdMap.has(id)) {
      if (ti >= freeTier2.length) throw new Error('buildProgram: exhausted Tier-2 IDs 17..57');
      coreIdMap.set(id, freeTier2[ti++]);
    }
  }
  for (const id of Object.values(EXTRA)) {
    if (!coreIdMap.has(id)) coreIdMap.set(id, id);
  }

  // Build mock coreInfo for adapting `blob_gkr4` & `blob_air` (so their SHA-256 hashes can be pinned in `CODE_CORE`!)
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

  // 3. Build `blob_gkr4` (`logLeaves = 15`) and `blob_air` (`L1_PLONK` 160-constraint AIR + 4-frac leaf)!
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

  // 4. Build `SC_WHIR_FOLD`, `HFN_CTX`, `HFN_READ_SH`, `HFN_UNPACK_SIBS`, all 7 roles, and 11-input dispatch!
  const scWhirFoldBody = asm(
    5, 'ROLL', '1SUB', 'TOALTSTACK',
    5, 'ROLL', 1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    0, 'SWAP', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
  );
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

  const roleDefsRaw = [
    asm(scWhirFoldBody, EXTRA.SC_WHIR_FOLD, 'DEFINE'),
    asm(ctxBody, EXTRA.HFN_CTX, 'DEFINE'),
    asm(readShBody, EXTRA.HFN_READ_SH, 'DEFINE'),
    asm(asm(...buildUnpackSibsBody()), EXTRA.HFN_UNPACK_SIBS, 'DEFINE'),
    asm(buildRoleHead(cfg, off, initStPre), EXTRA.ROLE_HEAD, 'DEFINE'),
    asm(buildRoleCodeCore(), EXTRA.ROLE_CODE_CORE, 'DEFINE'),
    asm(buildRoleGkr4(initStPre, meta.gkr4), EXTRA.ROLE_GKR4, 'DEFINE'),
    asm(buildRoleAir(initStPre, meta.air), EXTRA.ROLE_AIR, 'DEFINE'),
    asm(buildRoleTreeWAnd1(), EXTRA.ROLE_T01, 'DEFINE'),
    asm(buildRoleTreePre(rtPreBytes), EXTRA.ROLE_TPRE, 'DEFINE'),
    asm(buildRoleTree2(), EXTRA.ROLE_T2, 'DEFINE'),
  ];

  // Dispatch (12 inputs):
  //   0 -> ROLE_HEAD (-8), 1 -> ROLE_CODE_CORE (-9), 2 -> ROLE_GKR4 (-10), 3 -> ROLE_AIR (-11),
  //   4,5,8,9 -> ROLE_T01 (-12), 6,7 -> ROLE_TPRE (-13), 10,11 -> ROLE_T2 (-14)
  const dispatchRaw = asm(
    'INPUTINDEX',
    'DUP', 4, 'LESSTHAN', 'IF', -8, 'SWAP', 'SUB',
    'ELSE', 'DUP', 6, 'LESSTHAN', 'IF', 'DROP', EXTRA.ROLE_T01,
    'ELSE', 'DUP', 8, 'LESSTHAN', 'IF', 'DROP', EXTRA.ROLE_TPRE,
    'ELSE', 10, 'LESSTHAN', 'IF', EXTRA.ROLE_T01,
    'ELSE', EXTRA.ROLE_T2, 'ENDIF', 'ENDIF', 'ENDIF', 'ENDIF',
    'INVOKE',
  );

  const fullRaw = Uint8Array.from([
    ...baseRaw,
    ...roleDefsRaw.flatMap((d) => [...d]),
    ...dispatchRaw,
  ]);
  const mappedFull = remapExternalCalls(fullRaw, coreIdMap);

  let codeCoreBlob = mappedFull;
  let compactStats = null;
  if (compact) {
    const pinnedIds = new Set([
      ...coreIdMap.values(),
      ...LOCAL_ONE_BYTE_POOL, // NEVER touch 10..16!
      -1, -2, -3,
    ]);
    const hotFreezeOrig = [
      FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
      HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
      FN_M21.UNP_F, FN_M21.OBS, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
      FN_M21.POW25, FN_M21.FINAL_EVAL, FN_M21.MERKLE_PRUNED,
      FN_M21.FOLD_T0_BASE_K5, EXTRA.FOLD_T0_BASE_K3, FN_M21.FOLD_EXT_K4,
    ];
    const frozenOrigIds = new Set(hotFreezeOrig.map((id) => coreIdMap.get(id)).filter((x) => x !== undefined));
    const res = compactProgramV2(mappedFull, {
      pinnedIds,
      globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
      localOneBytePool: [], // outlined helpers in CODE_CORE get negative Tier-2 IDs (-20..-127)!
      frozenOrigIds,
      mode: 'size',
      minSave: 2,
      maxOutlines: 180,
      skipLoops: false,
    });
    // Relocate any outlined helpers to negative Tier-2 (-20..-127) so 10..127 stay 100% clean!
    const parsedCmp = parseProgramDefs(res.bytecode);
    const origMappedSet = new Set(coreIdMap.values());
    const fixMap = new Map();
    let negId = -20;
    const usedAfter = new Set([...origMappedSet, ...LOCAL_ONE_BYTE_POOL, -1, -2, -3]);
    for (const d of parsedCmp.defs) {
      if (!origMappedSet.has(d.id)) {
        while (usedAfter.has(negId)) negId--;
        fixMap.set(d.id, negId);
        usedAfter.add(negId);
        negId--;
      }
    }
    codeCoreBlob = fixMap.size > 0 ? remapExternalCalls(res.bytecode, fixMap) : res.bytecode;
    compactStats = {
      rawBytes: mappedFull.length,
      compactedBytes: codeCoreBlob.length,
      savedBytes: mappedFull.length - codeCoreBlob.length,
      outlinesAdded: res.outlinesAdded,
    };
  }

  if (codeCoreBlob.length > maxCodeLen) {
    throw new Error(`CODE_CORE blob ${codeCoreBlob.length} B > ${maxCodeLen} B (raw ${mappedFull.length} B)`);
  }

  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);

  // Single 70 B <= 201 B bare-P2S locking bytecode R shared by ALL 11 inputs!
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

  return {
    locking,
    codeCoreBlob,
    blobs,
    meta,
    rtPre: rtPreBytes,
    rtPreHex: Buffer.from(rtPreBytes).toString('hex'),
    cfg,
    rawCoreLen: mappedFull.length,
    compactStats,
    off,
    h0,
    coreIdMap,
  };
}

function padSibs(sibsBuf, targetLen) {
  if (sibsBuf.length > targetLen) {
    throw new Error(`sibs length ${sibsBuf.length} exceeds PAD_TARGET ${targetLen}`);
  }
  const out = new Uint8Array(targetLen);
  out.set(sibsBuf, 0);
  return [u16le(sibsBuf.length / 32), out];
}

function padExact(buf, len) {
  if (buf.length === len) return buf;
  if (buf.length > len) throw new Error(`leaf chunk ${buf.length} > ${len}`);
  const out = new Uint8Array(len);
  out.set(buf, 0);
  return out;
}

/**
 * Build the complete 11-input `<= 100 KB` standard BCH-2026 spending transaction
 * for a REAL exported Rust `L1_PLONK` proof (`outer_proof.bin` + `pub_stmt.bin`)!
 */
export function buildSpendTx(prog, proofBytes, pubStmtBytes, outputs) {
  if (pubStmtBytes.length !== 128) throw new Error(`buildSpendTx: pubStmtBytes must be 128 B (got ${pubStmtBytes.length})`);
  const parsed = parseOuterPlonkProof(proofBytes, prog.rtPre, pubStmtBytes, prog.cfg);
  const pub96 = Uint8Array.from(pubStmtBytes.subarray(0, PUB96_BYTES));

  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(parsed.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(parsed.q2Raw.map((x) => parsed.q2Unique.indexOf(x)));

  const shared = Uint8Array.from(Buffer.concat([
    parsed.rtW, parsed.rt1, parsed.rt2,
    ...parsed.zFull.map(encodeEF),
    ...parsed.rZc.map(encodeEF),
    ...parsed.rSh.map(encodeEF),
    encodeEF(parsed.alphaAir), encodeEF(parsed.betaSh), encodeEF(parsed.gammaCol),
    encodeEF(parsed.eta), encodeEF(parsed.betaPre),
    encodeEF(parsed.zOod0), encodeEF(parsed.gamma0),
    encodeEF(parsed.zOod1), encodeEF(parsed.gamma1),
    Uint8Array.of(parsed.q0Unique.length), ...parsed.q0Unique.map(u32le), pos0,
    Uint8Array.of(parsed.q1Unique.length), ...parsed.q1Unique.map(u32le), pos1,
    Uint8Array.of(parsed.q2Unique.length), ...parsed.q2Unique.map(u32le), pos2,
  ]));

  const aux24W = encodeEF(efMul(parsed.fFinal, parsed.wFinal));
  const auxOut = Uint8Array.from(Buffer.concat([
    aux24W,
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

  const makeT01Shard = (treeH, wGen, leavesAll, sibAll, qUnique, gamma, zNext, mNext, lo, hi, sibTarget) => {
    const subIdx = qUnique.slice(lo, hi);
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(treeH, allPairs, sibAll, subIdx);
    const leaves = Uint8Array.from(Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw)));
    const sibs = Uint8Array.from(Buffer.concat(s.subSibs));
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = lo; j < hi; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(wGen, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {out48: Uint8Array.from(Buffer.concat([encodeEF(sumS), encodeEF(sumW)])), leaves, len2, sibPad, sibCount: s.subSibs.length};
  };

  const makeTPreShard = (leavesAll, sibAll, qUnique, gamma, lo, hi, sibTarget) => {
    const subIdx = qUnique.slice(lo, hi);
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(PLONK_TREE0_H, allPairs, sibAll, subIdx);
    const leaves = Uint8Array.from(Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw)));
    const sibs = Uint8Array.from(Buffer.concat(s.subSibs));
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero();
    for (let j = lo; j < hi; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      gp = efMul(gp, gamma);
    }
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {out24: encodeEF(sumS), leaves, len2, sibPad, sibCount: s.subSibs.length};
  };

  const tw0 = makeT01Shard(PLONK_TREE0_H, W25, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, 0, Q0_SPLIT, T0_SIB_PAD_TARGETS[0]);
  const tw1 = makeT01Shard(PLONK_TREE0_H, W25, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, Q0_SPLIT, parsed.q0Unique.length, T0_SIB_PAD_TARGETS[1]);
  const tp0 = makeTPreShard(parsed.t0PLeaves, parsed.sibP, parsed.q0Unique, parsed.gamma0, 0, Q0_SPLIT, T0_SIB_PAD_TARGETS[0]);
  const tp1 = makeTPreShard(parsed.t0PLeaves, parsed.sibP, parsed.q0Unique, parsed.gamma0, Q0_SPLIT, parsed.q0Unique.length, T0_SIB_PAD_TARGETS[1]);
  const t1_0 = makeT01Shard(PLONK_TREE1_H, W24, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, 0, Q1_SPLIT, T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(PLONK_TREE1_H, W24, parsed.t1Leaves, parsed.sib1, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, Q1_SPLIT, parsed.q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const makeT2Shard = (lo, hi, sibTarget) => {
    const subIdx = parsed.q2Unique.slice(lo, hi);
    const allPairs = parsed.t2Leaves.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(PLONK_TREE2_H, allPairs, parsed.sib2, subIdx);
    const leaves = Uint8Array.from(Buffer.concat(parsed.t2Leaves.slice(lo, hi).map((l) => l.raw)));
    const sibs = Uint8Array.from(Buffer.concat(s.subSibs));
    const [len2, sibPad] = padSibs(sibs, sibTarget);
    return {leaves, len2, sibPad, sibCount: s.subSibs.length};
  };

  const t2_0 = makeT2Shard(0, Q2_SPLIT, T2_SIB_PAD_TARGETS[0]);
  const t2_1 = makeT2Shard(Q2_SPLIT, parsed.q2Unique.length, T2_SIB_PAD_TARGETS[1]);

  const t0w0L = padExact(tw0.leaves, T0W0_LA_BYTES + T0W0_LB_BYTES);
  const t0w1L = padExact(tw1.leaves, T0W1_ALL_BYTES);
  const t0p0L = padExact(tp0.leaves, T0P0_ALL_BYTES);
  const t0p1L = padExact(tp1.leaves, T0P1_ALL_BYTES);
  const t1_0L = padExact(t1_0.leaves, T1_0_LA_BYTES + T1_0_LB_BYTES);
  const t1_1L = padExact(t1_1.leaves, T1_1_LA_BYTES + T1_1_LB_BYTES);
  const t2_0L = padExact(t2_0.leaves, T2_0_LA_BYTES + T2_0_LB_BYTES);
  const t2_1L = padExact(t2_1.leaves, T2_1_ALL_BYTES);

  const items = [
    [pub96, parsed.proofHead, shared, t2_0L.subarray(0, T2_0_LA_BYTES)],                     //  0: HEAD
    [prog.codeCoreBlob, auxOut],                                                             //  1: CODE_CORE
    [prog.blobs.gkr4, parsed.gkr4Bytes, gkrOut, t0w0L.subarray(0, T0W0_LA_BYTES)],           //  2: GKR4
    [prog.blobs.air, parsed.outEvals, airOut, parsed.aFinalBytes],                           //  3: L1_PLONK_AIR
    [tw0.out48, tw0.len2, tw0.sibPad, t0w0L.subarray(T0W0_LA_BYTES)],                        //  4: TREE_W_0
    [tw1.out48, tw1.len2, tw1.sibPad, t0w1L],                                                //  5: TREE_W_1
    [tp0.out24, tp0.len2, tp0.sibPad],                                                       //  6: TREE_PRE_0
    [tp1.out24, tp1.len2, tp1.sibPad],                                                       //  7: TREE_PRE_1
    [t1_0.out48, t1_0.len2, t1_0.sibPad, t1_0L.subarray(0, T1_0_LA_BYTES)],                  //  8: TREE1_0
    [t1_1.out48, t1_1.len2, t1_1.sibPad, t1_1L.subarray(0, T1_1_LA_BYTES)],                  //  9: TREE1_1
    [t2_0.len2, t2_0.sibPad, t0p0L, t0p1L, t1_0L.subarray(T1_0_LA_BYTES), t2_0L.subarray(T2_0_LA_BYTES)], // 10: TREE2_0
    [t2_1.len2, t2_1.sibPad, t1_1L.subarray(T1_1_LA_BYTES), t2_1L],                          // 11: TREE2_1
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
    shared,
  };
}
