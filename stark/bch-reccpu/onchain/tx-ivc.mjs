// Complete End-to-End 2-Transaction Atomic BCH-2026 CashVM Verifier for
// Multi-Chunk Binary-Tree IVC (`L0B_CHUNK_P2 -> IVC_PLONK_128K -> L1_PLONK_64K`):
//   - Outer 2-Tree Batched SHA256-WHIR (`M_w = 21`, `M_pre = 19`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//     `ds = [2, 2]`, `H = [26, 25, 23]`, `Q = [21, 16, 14]`, `M_FINAL = 8` = `256 EFs = 6,144 B`,
//     `pow <= 28` -> `128.3298 b` outer SHA-256 WHIR -> **`128.3113 b` E2E at `K = 64` chunks!**)
//   - Zero-duplication unsharded pruned Merkle multiproofs across ALL 4 trees
//   - Reuses 100% bit-exact `gkr4_cashvm.mjs` (`logLeaves = 16`, `8,280 B`) & `l1_plonk_air_cashvm.mjs`
//   - Hardened Atomic CashToken + BCH Custody across 2 standard BCH transactions (`TX 1 ~80.0 KB` +
//     `TX 2 ~39.0 KB`, both << 100 KB, both relay at 0-conf and mine in the SAME block on unmodified BCHN `v29.2.0`!):
//       * `R_VAULT` (~58 B bare-P2S, strictly `INPUTINDEX == 0`) + `R_HELPER` (~59 B bare-P2S, strictly `INPUTINDEX > 0`,
//         tokenless, bound to `R_VAULT` on `IN 0`): prevents input-reordering Vault theft or CashToken burn!
//       * `R_STAGE2(commit1, R_VAULT)` (`35 B` standard P2SH32 locking script, `~245 B` redeemScript):
//           - Primary branch (`selector = 1`, 4-input atomic TX 2 settlement at 0-conf): verifies `commit1`,
//             `PROG_HASH_GL16`, `exit_code == 0`, `GKR4(L=16)`, `L1_PLONK_AIR`, `ZC(16)`, `Shift(16)`,
//             `WHIR(R0/R1/R2/Fin)`, `EVAL_W0`, `EVAL_FINAL_MLE(256)`, and live CashToken `CTX`!
//           - Permissionless CSV Revert branch (`selector = 0`, `OP_CHECKSEQUENCEVERIFY >= 6` blocks, `IN 0` only,
//             `<= 2` inputs): returns exact Vault satoshis + CashToken NFT/FT back to `R_VAULT` with 0 sat loss,
//             eliminating permissionless freeze attacks via forged TX 1 `commit1`!
import {encodeTransaction, hashTransactionUiOrder} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {ctxCode} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, sha256, u32le, u16le, encodeEF, efAdd, efMul, efSq, efZero,
  fPow, evalEqJS, powVecBase, shardPrunedMultiproof,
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
  L1P64_LOG_ROWS, L1P_N_COLS_W, L1P_N_COLS_P, L1P_DEG_ZC,
  PLONK64_K_W, PLONK64_K1, PLONK64_K2, PLONK64_M1, PLONK64_M2, PLONK64_M_FINAL,
  PLONK64_FINAL_POLY_BYTES, PLONK64_TREE0_H, PLONK64_TREE1_H, PLONK64_TREE2_H,
  PLONK64_LEAF_W_BYTES, PLONK64_LEAF_PRE_BYTES, PLONK64_LEAF1_BYTES, PLONK64_LEAF2_BYTES,
  PLONK64_Q0, PLONK64_Q1, PLONK64_Q2, PLONK_OUT_EVALS_BYTES,
  INV_8, W31_INV, W29_INV, W27_INV, W26, W25,
  PLONK64_PROD_CFG, PLONK64_DEV8_CFG,
  domainHeaderPlonk64, parseOuterPlonk64KProof, buildPow26Ops,
  buildL1PlonkAirBlob, buildFoldT0BaseK3Ops, buildEvalW0PlonkOps,
} from './lib/l1_plonk_air_64k_cashvm.mjs';
import {SHL} from '../../recursive-rv32im/onchain/lib/kernels.mjs';

const B0 = Uint8Array.of(0);
const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [HFN_M21.UNP_PK_CANON, 'INVOKE'];
const u24le = (n) => Uint8Array.of(n & 0xff, (n >>> 8) & 0xff, (n >>> 16) & 0xff);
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

export const PROG_HASH_BYTES = 40;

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

export const PUB96_BYTES = 96;
export const SHARED_PREF_LEN = 1464; // zFull(504) + rZc(384) + rSh(384) + 8 EFs(192)
export const AUX_OUT_BYTES = 120;
export const GKR_OUT_BYTES = 464;    // st_after_gkr(32) || r_leaf(384) || gkr_final_claim(24) || lam_final(24)
export const AIR_OUT_BYTES = 48;
export const OUTS216_BYTES = 216;    // tw0Out48(48) || tw1Out48(48) || tpOut24(24) || t10Out48(48) || t11Out48(48)
export const HEAD_AF_CHK_BYTES = 1600; // verified slice of a_final on TX2 IN 0 (0 B malleability; ~88% opCost!)
export const AIR_AF_CHK_BYTES  = 4800; // verified prefix of a_final on TX2 IN 3 (0 B malleability; ~88% opCost!)
export const GKR_AF_CHK_BYTES  = 224;  // verified suffix of a_final on TX2 IN 2 (0 B malleability; ~95.4% opCost with P2SH32!)
export const GKR4_PROOF_BYTES = gkr4Geometry(L1P64_LOG_ROWS).proofBytes; // 8,280 B

// Exact leaf folding splits & worst-case UNSHARDED pruned Merkle sibling targets:
//   Tree_w   (H=26, Q=21): 452 sibs = 14,464 B = 7,424 B (IN 1) + 7,040 B (IN 2)
//   Tree_pre (H=26, Q=21): 452 sibs = 14,464 B = 6,144 B (IN 4) + 8,320 B (IN 6)
//   Tree1    (H=25, Q=16): 336 sibs = 10,752 B = 6,144 B (IN 3) + 4,608 B (IN 8)
//   Tree2    (H=23, Q=14): 269 sibs =  8,608 B (single chunk on IN 5!)
export const Q0_SPLIT  = 7;  // IN 1 folds 7 + Tree_w Merkle(21); IN 2 folds 14
export const Q1_SPLIT  = 8;  // IN 3 folds 8 + Tree1 Merkle(16);  IN 4 folds 8 + Tree_pre Merkle(21)
export const Q2_SPLIT1 = 4;  // IN 5 folds 4 + Tree2 Merkle(14) (~87% opCost!)
export const Q2_SPLIT2 = 9;  // IN 6 folds 5 (~82%); IN 8 folds 5 (~88%)!

export const T0_SIB_TOT = maxSibs(PLONK64_TREE0_H, PLONK64_Q0) * 32; // 14,464 B (452 sibs)
export const T1_SIB_TOT = maxSibs(PLONK64_TREE1_H, PLONK64_Q1) * 32; // 10,752 B (336 sibs)
export const T2_SIB_TOT = maxSibs(PLONK64_TREE2_H, PLONK64_Q2) * 32; //  8,608 B (269 sibs)

export const T0_W_SIB_A   = 7424;                    // 232 sibs on TX1 IN 1
export const T0_W_SIB_B   = T0_SIB_TOT - T0_W_SIB_A; // 7,040 B (220 sibs) on TX1 IN 2
export const T0_PRE_SIB_A = 6144;                    // 192 sibs on TX1 IN 4
export const T0_PRE_SIB_B = T0_SIB_TOT - T0_PRE_SIB_A; // 8,320 B (260 sibs) on TX1 IN 6
export const T1_SIB_A     = 6144;                    // 192 sibs on TX1 IN 3
export const T1_SIB_B     = T1_SIB_TOT - T1_SIB_A;   // 4,608 B (144 sibs) on TX1 IN 8

const T0W0_ALL_BYTES = Q0_SPLIT * PLONK64_LEAF_W_BYTES;                // 1,792 B on TX1 IN 1
const T0W1_ALL_BYTES = (PLONK64_Q0 - Q0_SPLIT) * PLONK64_LEAF_W_BYTES; // 3,584 B on TX1 IN 7
const T0P_ALL_BYTES  = PLONK64_Q0 * PLONK64_LEAF_PRE_BYTES;            // 1,344 B on TX1 IN 0
const T1_0_ALL_BYTES = Q1_SPLIT * PLONK64_LEAF1_BYTES;                 // 3,072 B on TX1 IN 3
const T1_1_ALL_BYTES = (PLONK64_Q1 - Q1_SPLIT) * PLONK64_LEAF1_BYTES;  // 3,072 B on TX1 IN 4
const T2_0_ALL_BYTES = Q2_SPLIT1 * PLONK64_LEAF2_BYTES;                // 1,536 B (4 lvs) on TX1 IN 2
const T2_1_LA_BYTES  = 3 * PLONK64_LEAF2_BYTES;                        // 1,152 B (3 lvs) on TX1 IN 2
const T2_1_LB_BYTES  = (Q2_SPLIT2 - Q2_SPLIT1 - 3) * PLONK64_LEAF2_BYTES; // 768 B (2 lvs) on TX1 IN 8
const T2_2_ALL_BYTES = (PLONK64_Q2 - Q2_SPLIT2) * PLONK64_LEAF2_BYTES; // 1,920 B (5 lvs) on TX1 IN 8

const encLen = (n) => pushPrefix(n).length + n;
const TX1_IN0_TAIL_BYTES = encLen(T0P_ALL_BYTES); // 1,347 B

const EXTRA = {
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
};
const SUB_BLOB_LOAD_ID = -2;
const AIR_ENTRY_ID = 98;

export function headOffsetsPlonk64(cfg) {
  const fp = (i) => (cfg.foldPow[i] > 0 ? 8 : 0);
  const qp = (i) => (cfg.queryPow[i] > 0 ? 8 : 0);
  const pubHdr = pushPrefix(PUB96_BYTES);
  const pubOff = pubHdr.length;
  const rtWLen = 32;
  const zcLen = L1P64_LOG_ROWS * L1P_DEG_ZC * 24;   // 3,456
  const shLen = L1P64_LOG_ROWS * 48 + 48;           //   816
  const r0Len = PLONK64_K_W * 48 + fp(0) + 32 + 24 + qp(0); // 312
  const r1Len = PLONK64_K1 * 48 + fp(1) + 32 + 24 + qp(1);  // 264
  const r2PreLen = PLONK64_K2 * 48 + fp(2);                 // 200
  const finLen = PLONK64_M_FINAL * 48 + qp(2);              // 392
  const pheadLen = rtWLen + zcLen + shLen + r0Len + r1Len + r2PreLen + finLen; // 5,472 for prod!
  const phHdr = pushPrefix(pheadLen);
  const phOff = pubOff + PUB96_BYTES + phHdr.length;
  const shStart = phOff + pheadLen;
  const rtWIn0Off = phOff;
  const rt1In0Off = phOff + rtWLen + zcLen + shLen + PLONK64_K_W * 48 + fp(0);
  const rt2In0Off = phOff + rtWLen + zcLen + shLen + r0Len + PLONK64_K1 * 48 + fp(1);
  return {
    pubOff, rtWLen, zcLen, shLen, r0Len, r1Len, r2PreLen, finLen, pheadLen, phHdr, phOff, shStart,
    rtWIn0Off, rt1In0Off, rt2In0Off,
  };
}

// Strict push readers
const readFirstPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr, len, EXTRA.HFN_READ_FIRST, 'INVOKE'];
};
const readLastPush = (inIdx, len) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr.length + len, hdr, len, EXTRA.HFN_READ_END, 'INVOKE'];
};
const readFromEnd = (inIdx, len, afterEncodedBytes) => {
  const hdr = pushPrefix(len);
  return [inIdx, hdr.length + len + afterEncodedBytes, hdr, len, EXTRA.HFN_READ_END, 'INVOKE'];
};
const slice24 = (offB) => [offB, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP'];
const assertAllZero = [
  'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
];

function buildReadRtBody() {
  return [0, 'INPUTBYTECODE', 'SWAP', 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP'];
}
function buildReadFirstBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'INPUTBYTECODE',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}
function buildReadEndBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'SWAP', 'INPUTBYTECODE', 'SIZE', 'ROT', 'SUB', 'SPLIT', 'NIP',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}
function buildUnpackSibs2Body() {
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
function buildSliceLeavesBody() {
  return [
    2, 'PICK', 'SIZE', 'NIP', 'SWAP', 'DIV', 'MUL',
    'ROT', 'SWAP', 'SPLIT',
    ...assertAllZero,
    'SWAP',
  ];
}
const sliceExactLeaves = (leafBytes, stride) => [leafBytes, stride, EXTRA.HFN_SLICE_LEAVES, 'INVOKE'];

function buildMerkleVerifyBody() {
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
function buildPairLeavesBody() {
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
function buildUnpackColskBody() {
  return [
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  ];
}
function buildPushYbiBody() {
  return [
    'SWAP', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    8, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE', // replaced by POW26!
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',
  ];
}
function buildSqzQVerifyStrideBody() {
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
function buildVerifyQBody() {
  return [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'PICK', 'MUL', 'SPLIT',
    4, 'PICK', 'SPLIT', 'TOALTSTACK',
    FN_M21.SQZ_Q_VERIFY, 'INVOKE',
  ];
}
function patchMerklePrunedForTwoBufs(origBodyBytes) {
  if (origBodyBytes[0] !== 0x4f || origBodyBytes[1] !== 0x6b || origBodyBytes[2] !== 0x00 || origBodyBytes[3] !== 0x7c) {
    throw new Error('patchMerklePrunedForTwoBufs: unexpected prologue');
  }
  return Uint8Array.from([0x4f, 0x6b, 0x00, 0x7b, 0x7b, ...origBodyBytes.subarray(4)]);
}

// =========================================================================
// TX 1: 9-Input Atomic Pre-Verification (`Merkle(4 trees) + Folds + FinalEval(256)`)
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

function buildTx1Roles(tx1CodeLen, rtPreBytes, rStage2Suf) {
  const roots96Off = pushPrefix(tx1CodeLen).length + tx1CodeLen + pushPrefix(96).length;
  const shStartTx1 = roots96Off + 96;
  const readTx1Shared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];
  const readTx1Root = (idx) => [roots96Off + 32 * idx, EXTRA.HFN_READ_RT, 'INVOKE'];
  const readTx1AFinal = () => readFirstPush(7, PLONK64_FINAL_POLY_BYTES);
  const readTx1T0pAll = () => readLastPush(0, T0P_ALL_BYTES);

  // HFN_READ_SH for TX 1: reads SHARED from TX1 IN 0 (between roots96 and T0p_All)
  const readShTx1Body = [
    0, 'INPUTBYTECODE', shStartTx1, 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', TX1_IN0_TAIL_BYTES, 'SUB', 'SPLIT', 'DROP',
    3, 'SPLIT', 'SWAP', 1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    B0, 'CAT', 'BIN2NUM',
    'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];

  // ROLE_TX1_HUB (IN 0, R_VAULT): [code1(3), roots96(2), SHARED(1), T0p_All(0)]
  const roleTx1Hub = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0P_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    'OVER', 'SIZE', 'NIP', 96, 'NUMEQUALVERIFY',
    'ROT', 'DROP',                                            // [roots96(1), SHARED(0)]
    // CRITICAL FIX #1: Enforce IN 1..8 are exact R_HELPER (= HELPER_PREF || (0 UTXOBYTECODE)[3..]) AND carry NO tokens!
    0, 'UTXOBYTECODE', VAULT_PREF.length, 'SPLIT', 'NIP', HELPER_PREF, 'SWAP', 'CAT', // expectedHelper
    1,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY',
      'DUP', 'UTXOTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY',
      '1ADD', 'DUP', TX1_N_INPUTS, 'NUMEQUAL',
    'UNTIL', '2DROP',
    // Build commit1 = SHA256("ivc64-t1" || roots96 || SHA256(SHARED) || SHA256(a_final) || tw0Out48 || tw1Out48 || tpOut24 || t10Out48 || t11Out48)
    'SHA256', 'CAT',                                          // roots96 || hSh
    ...readTx1AFinal(), 'SHA256', 'CAT',
    ...readFirstPush(1, 48), 'CAT',                           // tw0Out48
    ...readFirstPush(2, 48), 'CAT',                           // tw1Out48
    ...readLastPush(7, 24), 'CAT',                            // tpOut24 (on IN 7)
    ...readFirstPush(3, 48), 'CAT',                           // t10Out48
    ...readFirstPush(4, 48), 'CAT',                           // t11Out48
    TX1_COMMIT_TAG, 'SWAP', 'CAT', 'SHA256',                  // commit1 (32 B)
    // CRITICAL FIX #2: Build P2SH32(redeemStage2(commit1, R_VAULT)) with CSV=6 permissionless revert branch!
    //   redeemStage2 = 0x20 || commit1(32 B) || push1(vaultLen) || R_VAULT || rStage2Suf
    //   p2sh32Stage2 = 0xaa 0x20 || HASH256(redeemStage2) || 0x87  (35 B standard P2SH32!)
    Uint8Array.of(0x20), 'SWAP', 'CAT',                       // 0x20 || commit1 (33 B)
    0, 'UTXOBYTECODE',                                        // R_VAULT (<= 75 B)
    'DUP', 'SIZE', 'NIP', 1, 'NUM2BIN', 'SWAP', 'CAT',        // push1(vaultLen) || R_VAULT
    'CAT', rStage2Suf, 'CAT',                                 // redeemStage2
    'HASH256', Uint8Array.of(0xaa, 0x20), 'SWAP', 'CAT', Uint8Array.of(0x87), 'CAT', // p2sh32Stage2 (35 B)
    // Enforce exact 4 outputs locked to P2SH32(redeemStage2), preserving Vault CashToken & satoshis on Output 0!
    'TXOUTPUTCOUNT', TX2_N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'OUTPUTBYTECODE', 2, 'PICK', 'EQUALVERIFY',
      '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
    'UNTIL', '2DROP',
    0, 'OUTPUTVALUE', 0, 'UTXOVALUE', 'NUMEQUALVERIFY',
    0, 'OUTPUTTOKENCATEGORY', 0, 'UTXOTOKENCATEGORY', 'EQUALVERIFY',
    0, 'OUTPUTTOKENCOMMITMENT', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
    0, 'OUTPUTTOKENAMOUNT', 0, 'UTXOTOKENAMOUNT', 'NUMEQUALVERIFY',
    // Helper outputs 1..3 must carry no tokens (prevent accidental token burns/leaks)
    1,
    'BEGIN',
      'DUP', 'OUTPUTTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY',
      '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE_T01 (IN 1, 2: Tree_w H=26, K=5, M1=16; IN 3, 4: Tree1 H=25, K=4, M2=12; IN 4 also verifies Tree_pre Merkle!)
  const isT0 = ['INPUTINDEX', 3, 'LESSTHAN'];                 // IN 1, 2 -> Tree_w; IN 3, 4 -> Tree1
  const isFirst = ['INPUTINDEX', 2, 'MOD'];                   // IN 1, 3 -> odd (first shard + Merkle); IN 2, 4 -> even (second shard)
  const roleT01 = asm(
    ...readTx1Shared(),
    // Extract full qAll (4B stride for BOTH Tree_w H=26 AND Tree1 H=25!)
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ENDIF',
    'TOALTSTACK', 'TOALTSTACK',

    ...isFirst, 'IF',
      // IN 1: [tw0Out48(3), len2_w(2), sibs_w_A(7424)(1), T0w0_All(1792)(0)]
      // IN 3: [t10Out48(3), len2_t1(2), sibs_t1_A(6144)(1), T1_0_All(3072)(0)]
      'DEPTH', 4, 'NUMEQUALVERIFY',
      3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
      ...isT0, 'IF',
        'DUP', 'SIZE', 'NIP', T0W0_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',                                         // alt: [T0w0, SH, qAll] | [OUT48, len2_w, sibs_w_A]
        T0_W_SIB_A, ...readFromEnd(2, T0_W_SIB_B, encLen(T2_0_ALL_BYTES) + encLen(T2_1_LA_BYTES)), T0_W_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        'FROMALTSTACK',                                       // leaves0 = T0w0_All
        'DUP', ...readFromEnd(7, T0W1_ALL_BYTES, encLen(24)), 'CAT', // leavesAll = T0w0 || T0w1
      'ELSE',
        'DUP', 'SIZE', 'NIP', T1_0_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T1_SIB_A, ...readFirstPush(8, T1_SIB_B), T1_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        'FROMALTSTACK',                                       // leaves0 = T1_0_All
        'DUP', ...readLastPush(4, T1_1_ALL_BYTES), 'CAT',     // leavesAll = T1_0 || T1_1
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
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [OUT48, leaves0, SH, qAll]
      ...isT0, 'IF', Q0_SPLIT * 4, 'ELSE', Q1_SPLIT * 4, 'ENDIF', 'SPLIT', 'DROP',
      0, 'TOALTSTACK',
    'ELSE',
      // IN 2 (TREE_W_1):     [tw1Out48(3), sibs_w_B(7040)(2), T2_0_All(1920)(1), T2_1_La(768)(0)]
      // IN 4 (TREE1_1 + PM): [t11Out48(3), len2_pre(2), sibs_pre_A(6144)(1), T1_1_All(3072)(0)]
      ...isT0, 'IF',
        'DEPTH', 4, 'NUMEQUALVERIFY',
        3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'SIZE', T2_1_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SIZE', T2_0_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SIZE', T0_W_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        ...readFromEnd(7, T0W1_ALL_BYTES, encLen(24)),        // [tw1Out48, T0w1_All]
      'ELSE',
        'DEPTH', 4, 'NUMEQUALVERIFY',
        3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T1_1_ALL_BYTES, 'NUMEQUALVERIFY',
        'TOALTSTACK',
        T0_PRE_SIB_A, ...readFirstPush(6, T0_PRE_SIB_B), T0_PRE_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
        rtPreBytes, PLONK64_TREE0_H, ...readTx1T0pAll(),
        'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
        SHARED_PREF_LEN, 'SPLIT', 'NIP',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        PLONK64_LEAF_PRE_BYTES, 4, EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
        'FROMALTSTACK',                                       // [t11Out48, T1_1_All]
      'ENDIF',
      'FROMALTSTACK', 'FROMALTSTACK',                         // [OUT48, leaves, SH, qAll]
      ...isT0, 'IF', Q0_SPLIT * 4, 'SPLIT', 'NIP', Q0_SPLIT, 'ELSE', Q1_SPLIT * 4, 'SPLIT', 'NIP', Q1_SPLIT, 'ENDIF',
      'TOALTSTACK',
    'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'SWAP',
    ...isT0, 'IF', ...sliceExactLeaves(PLONK64_LEAF_W_BYTES, 4), 'ELSE', ...sliceExactLeaves(PLONK64_LEAF1_BYTES, 4), 'ENDIF',
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',                     // [OUT48(3), leavesExact(2), SH(1), qSlice(0)]

    // gamma & gp = gamma^(lo + 2) (gamma0 at 1392, gamma1 at 1440!)
    1, 'PICK', ...isT0, 'IF', 1392, 'ELSE', 1440, 'ENDIF', HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',

    // MK_POW(wInvDom, 6) + POW26 -> ybi (alt) & uBlob (4B stride for BOTH Tree_w H=26 & Tree1 H=25!)
    4, ...isT0, 'IF', W31_INV, 'ELSE', W29_INV, 'ENDIF', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    new Uint8Array(0), 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 'IF', 1, 25, ...isT0, 'ADD', 'LSHIFTNUM', 'SWAP', 'SUB', 'ENDIF', // 2^26 - idx (T0) or 2^25 - idx (T1)
      FN_M21.POW25, 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      ...isT0, 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK',                                           // uBlob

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
    'FROMALTSTACK', FN_M21.CANON17, 'INVOKE',                 // NO doubling since M1=16 & M2=12 are EVEN!
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK',
    24, ...isT0, 3, 'LSHIFTNUM', 'ADD',
    'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', HFN_M21.PK17_TO_24, 'INVOKE',
    4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',             // OUT48[24..48] == sumW!

    // Pair leaves with ybi & fold -> check sumS against OUT48[0..24]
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

  // HFN_TPRE_FOLD (called inside TX1 IN 6): [OUT24(1), SH(0)] -> []
  const tpreFoldBody = [
    ...readTx1T0pAll(), 'SWAP',
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF_PRE_BYTES, 4),
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    1, 'PICK', 1392, HFN_M21.GET_PK17, 'INVOKE',              // gamma_0 at 1392
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    INV_8, 'MUL', FN_M21.CANON17, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK',
    W29_INV, 4, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    'DROP',
    72, 'SPLIT', 'DROP', 'SWAP',
    PLONK64_LEAF_PRE_BYTES, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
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

  // ROLE_T2 (IN 5: 5 lvs + Tree2 Merkle(14); IN 6: 5 lvs; IN 8: 4 lvs — ALL <= 85% opCost!)
  const roleT2 = asm(
    ...readTx1Shared(),
    // Extract full q2All (3B stride; note q0 is 4B AND q1 is 4B!)
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK64_Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',

    'INPUTINDEX', 5, 'NUMEQUAL', 'IF',
      // IN 5: [len2_t2(1), sibs_t2_All(8608)(0)]
      'DEPTH', 2, 'NUMEQUALVERIFY',
      T2_SIB_TOT, new Uint8Array(0), 0,
      EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',
      ...readFromEnd(2, T2_0_ALL_BYTES, encLen(T2_1_LA_BYTES)), // leaves0 (5 lvs)
      'DUP', ...readLastPush(2, T2_1_LA_BYTES), 'CAT',
      ...readFromEnd(8, T2_1_LB_BYTES, encLen(T2_2_ALL_BYTES)), 'CAT',
      ...readLastPush(8, T2_2_ALL_BYTES), 'CAT',                // leavesAll (14 lvs)
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...readTx1Root(2), PLONK64_TREE2_H,
      3, 'ROLL', 3, 'ROLL', PLONK64_LEAF2_BYTES, 3,
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      Q2_SPLIT1 * 3, 'SPLIT', 'DROP',                           // q2[0..5]
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
    'ELSE',
      'INPUTINDEX', 6, 'NUMEQUAL', 'IF',
        // IN 6: [sibs_pre_B(8320)(0)] -> folds T2_1 = T2_1_La(2) || T2_1_Lb(3) (5 lvs)
        'DEPTH', 1, 'NUMEQUALVERIFY',
        'SIZE', T0_PRE_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        ...readLastPush(2, T2_1_LA_BYTES),
        ...readFromEnd(8, T2_1_LB_BYTES, encLen(T2_2_ALL_BYTES)), 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK',
        Q2_SPLIT1 * 3, 'SPLIT', 'NIP',
        (Q2_SPLIT2 - Q2_SPLIT1) * 3, 'SPLIT', 'DROP',           // q2[5..10]
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
        'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
      'ELSE',
        // IN 8: [sibs_t1_B(4608)(2), T2_1_Lb(1152)(1), T2_2_All(1536)(0)] -> folds T2_2 (4 lvs)
        'DEPTH', 3, 'NUMEQUALVERIFY',
        'DUP', 'SIZE', 'NIP', T2_2_ALL_BYTES, 'NUMEQUALVERIFY',
        'SWAP', 'SIZE', T2_1_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
        'SWAP', 'SIZE', T1_SIB_B, 'NUMEQUALVERIFY', 'DROP',
        'FROMALTSTACK', 'FROMALTSTACK',
        Q2_SPLIT2 * 3, 'SPLIT', 'NIP',                          // q2[10..]
        'SIZE', 0, 'GREATERTHAN', 'VERIFY',
        2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK64_LEAF2_BYTES, 3),
        'TOALTSTACK', 'SWAP', 'FROMALTSTACK',
      'ENDIF',
    'ENDIF',

    // Common fold + FINAL_EVAL(256) tail!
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
    FN_M21.PACK_FP, 'INVOKE',                                 // [c_0..c_255] (256 items!)
    'BEGIN',
      'FROMALTSTACK',
      FN_M21.FINAL_EVAL, 'INVOKE',                            // [c_0..c_255, u^255, v0, v1, v2]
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

  // ROLE_DATA (IN 7: [a_final(6144)(2), T0w1_All(3584)(1), tpOut24(24)(0)] — also verifies Tree_pre 21 folds!)
  const roleData = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',               // tpOut24 on top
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
//   IN 0: HEAD          [pub96(96), proofHead(5472), SHARED(~1708), outs216(216), a_final_head_chk(1600), 1, redeemStage2]
//   IN 1: CODE_CORE     [code2, AUX_OUT(120), a_final(6144), 1, redeemStage2]
//   IN 2: GKR4(L=16)    [blob_gkr4, gkr4_bytes(8280), GKR_OUT(464), a_final_tail_chk(256), 1, redeemStage2]
//   IN 3: L1_PLONK_AIR  [blob_air, outEvals(1344), AIR_OUT(48), a_final_pref_chk(4800), 1, redeemStage2]

function buildTx2Roles(cfg, off, initStPre, meta, p2shTailBytes) {
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const chkSh = (shD, offB, lenB) => (
    lenB === 24
      ? [shD, 'PICK', ...slice24(offB), 'EQUALVERIFY']
      : [shD, 'PICK', offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY']
  );
  const tx2In0TailBytes = encLen(OUTS216_BYTES) + encLen(HEAD_AF_CHK_BYTES) + p2shTailBytes;
  const readPub96 = () => readFirstPush(0, PUB96_BYTES);
  const readAuxOut = () => readFromEnd(1, AUX_OUT_BYTES, encLen(PLONK64_FINAL_POLY_BYTES) + p2shTailBytes);
  const readGkrOut = () => readFromEnd(2, GKR_OUT_BYTES, encLen(GKR_AF_CHK_BYTES) + p2shTailBytes);
  const readOutEvals = () => readFromEnd(3, PLONK_OUT_EVALS_BYTES, encLen(AIR_OUT_BYTES) + encLen(AIR_AF_CHK_BYTES) + p2shTailBytes);
  const readAirOut = () => readFromEnd(3, AIR_OUT_BYTES, encLen(AIR_AF_CHK_BYTES) + p2shTailBytes);
  const readAFinal = () => readFromEnd(1, PLONK64_FINAL_POLY_BYTES, p2shTailBytes);
  const readHeadShared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];
  const readOuts216 = () => readFromEnd(0, OUTS216_BYTES, encLen(HEAD_AF_CHK_BYTES) + p2shTailBytes);
  const readProofRoot = (offIn0) => [offIn0, EXTRA.HFN_READ_RT, 'INVOKE'];

  // HFN_READ_SH for TX 2: reads SHARED from TX2 IN 0 (between proofHead and outs216||af_chk||1||redeemStage2)
  const readShTx2Body = [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    'DUP', 'SIZE', 'NIP', tx2In0TailBytes, 'SUB', 'SPLIT', 'DROP',
    3, 'SPLIT', 'SWAP', 1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    B0, 'CAT', 'BIN2NUM',
    'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];

  // HFN_ADD_SHARD for TX 2: `[acc0, acc1, acc2, offInOuts216]` -> `[acc0', acc1', acc2']`
  const addShardTx2Body = [
    'TOALTSTACK',
    ...readOuts216(),
    'FROMALTSTACK', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
  ];

  // HFN_ADD_OOD_SH for TX 2:
  //   Stack in:  [SH(7), w0(6), w1(5), w2(4), zOodOff(3), zOff(2), offA(1), offB(0)]
  const addOodShTx2Body = [
    'TOALTSTACK', 'TOALTSTACK',
    'OVER', 'TOALTSTACK',
    5, 'PICK', 'ROT', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    5, 'PICK', 504, 'SPLIT', 'DROP', 'ROT', 'SPLIT', 'NIP',  // zNext = SH[zOff..504]
    HFN_M21.EVAL_EQ_POW_EF, 'INVOKE',
    6, 'PICK', 'FROMALTSTACK', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN_M21.UNP_EF, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', EXTRA.HFN_ADD_SHARD, 'INVOKE',
    'FROMALTSTACK', EXTRA.HFN_ADD_SHARD, 'INVOKE',
  ];

  // Clean HFN_WHIR_OOD_Q for TX 2 (alt top before call is [qStream], returns alt top [st', rem', qStream']):
  // Stack in: [SH(10), rem(9), st(8), c0(7), c1(6), c2(5), offZ(4), qTh(3), qCnt(2), domShift(1), offA(0)]
  const whirOodQBody = [
    9, 'ROLL', 32, 'SPLIT', 'TOALTSTACK',                     // alt: [rem', qStream]
    9, 'ROLL', 'SWAP', FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    10, 'PICK', 7, 'PICK', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',                // alt: [rem'', qStream] | [..., st1, y_ood]
    'SWAP', 'OVER', FN_M21.OBS, 'INVOKE',
    5, 'ROLL', 'DUP', 'IF',
      'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK', 'SWAP', FN_M21.CHK_POW, 'INVOKE',
    'ELSE', 'DROP', 'ENDIF',
    'FROMALTSTACK', 'SWAP',                                   // [SH(10), c0..c2, offZ(6), qCnt(5), domShift(4), offA(3), y_ood(2), rem'''(1), st3(0)]
    5, 'ROLL',                                                // qCnt -> domShift now at 5
    1, 6, 'ROLL', 'LSHIFTNUM',                                // after pushing 1, domShift is at 6! domN = 1 << domShift (26 or 25)
    4,                                                        // stride = 4B for both H0=26 and H1=25!
    EXTRA.HFN_VERIFY_Q, 'INVOKE',                             // [SH(8), c0..c2, offZ(4), offA(3), y_ood(2), rem'''(1), st4(0)]
    FN_M21.SQZ_EF, 'INVOKE',                                  // [SH(11), c0..c2, offZ(7), offA(6), y_ood(5), rem'''(4), st5(3), g0..g2]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE',
    12, 'PICK', 9, 'ROLL', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY', // gamma (after 12 PICK, offZ is at 9!)
    // Stack: [SH(10), c0(9), c1(8), c2(7), offA(6), y_ood(5), rem'''(4), st5(3), g0(2), g1(1), g2(0)]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [st5, qStream]
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [rem''', st5, qStream]
    3, 'ROLL', FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', // gamma * y_ood
    3, 'ROLL', 'TOALTSTACK',                                  // alt: [offA, rem''', st5, qStream]
    FN_M21.ADDE, 'INVOKE',                                    // [SH(3), c0', c1', c2']
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', EXTRA.HFN_ADD_SHARD, 'INVOKE',       // + outs216[offA..offA+24]
    'FROMALTSTACK', 48, 'ADD', EXTRA.HFN_ADD_SHARD, 'INVOKE',                 // + outs216[offA+48..offA+72]
  ];

  // ROLE_HEAD (TX2 IN 0): [pub96(5), proofHead(4), SHARED(3), outs216(2), a_final_head_chk(1600)(1), commit1(0)]
  const verifyNextQ = (qCount, treeH, stride) => [qCount, 1 << treeH, stride, EXTRA.HFN_VERIFY_Q, 'INVOKE'];
  const roleHead = asm(
    'DEPTH', 6, 'NUMEQUALVERIFY',
    'TOALTSTACK',                                             // save commit1 (pushed by redeemStage2!) on altstack
    ...readAFinal(), HEAD_AF_CHK_BYTES, 'SPLIT', 'DROP', 'EQUALVERIFY',
    'DUP', 'SIZE', 'NIP', OUTS216_BYTES, 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', PUB96_BYTES, 'NUMEQUALVERIFY',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    // Verify commit1 (from redeemStage2) == SHA256("ivc64-t1" || rt_w || rt1 || rt2 || hSh || hAF || outs216)!
    TX1_COMMIT_TAG,
    ...readProofRoot(off.rtWIn0Off), 'CAT',
    ...readProofRoot(off.rt1In0Off), 'CAT',
    ...readProofRoot(off.rt2In0Off), 'CAT',
    2, 'PICK', 'SHA256', 'CAT',                               // SHA256(SHARED)
    ...readAFinal(), 'SHA256', 'CAT',                         // SHA256(a_final)
    'SWAP', 'CAT',                                            // || outs216 (consumed outs216!)
    'SHA256',
    'FROMALTSTACK', 'EQUALVERIFY',
    // Enforce `exit_code == 0` (`pub96[48..52] == 0x00000000`)!
    2, 'ROLL', 48, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', new Uint8Array(4), 'EQUALVERIFY',
    // Stack: [proofHead(1), SHARED(0)]

    // 1. Skip rt_w (32 B), read GKR_OUT(464) from IN 2
    'SWAP', 32, 'SPLIT', 'TOALTSTACK', 'DROP',
    ...readGkrOut(),
    32, 'SPLIT', 384, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    'TOALTSTACK',                                             // alt: [remPhead, gkr_cl_24] | [SHARED(1), st(0)]

    // 2. 16-Round Deg-9 Zerocheck (`L1_PLONK_64K`)
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(2, 1272, 24), // alpha_air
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

    // 3. 16-Round Deg-2 Shift Sumcheck
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1296, 24), // beta_sh
    ...readAuxOut(),
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
    4, 'ROLL', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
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
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1320, 24), // gamma_col
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1344, 24), // eta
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

    // 5. WHIR Round 0 (`K_w = 5`, `Q0 = 21`, `H = 26`, outs216 offA = 0 -> tw0 at 0, tw1 at 48, tp at 96!)
    th(cfg.foldPow[0]), PLONK64_K_W, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 0, 120),
    1368, th(cfg.queryPow[0]), PLONK64_Q0, PLONK64_TREE0_H, 0, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    4, 'PICK', 72, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    4, 'PICK', 96, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    ...readOuts216(), 96, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', ...pk24To17, // tpOut24 at outs216[96..120]
    FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 6. WHIR Round 1 (`K1 = 4`, `Q1 = 16`, `H = 25`, outs216 offA = 120 -> t10 at 120, t11 at 168!)
    th(cfg.foldPow[1]), PLONK64_K1, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 120, 96),
    1416, th(cfg.queryPow[1]), PLONK64_Q1, PLONK64_TREE1_H, 120, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',

    // 7. WHIR Round 2 (`K2 = 4`, `Q2 = 14`, `H = 23`) + `a_final(6144)` + Final 8-rd SC!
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

  // ROLE_CODE_CORE (TX2 IN 1): [code2(2), AUX_OUT(120)(1), a_final(6144)(0)]
  const roleCodeCore = asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', PLONK64_FINAL_POLY_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AUX_OUT_BYTES, 'NUMEQUALVERIFY',
    'NIP',
    ...readOutEvals(),
    ...readHeadShared(),
    // 1. aux24_w = EVAL_FINAL_MLE(a_final(6144), alphas_fin(192)) * W_FINAL_V
    'DUP', 504, 'SPLIT', 'DROP',                              // zFull(504)
    1, 'PICK', 504, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',     // rZc(384)
    2, 'PICK', 888, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',     // rSh(384)
    3, 'PICK', ...slice24(1320),                              // gammaCol
    4, 'PICK', ...slice24(1296),                              // betaSh
    5, 'PICK', ...slice24(1344),                              // eta
    FN_M21.EVAL_W0_M21, 'INVOKE',
    // + gamma_0 * eq(pow_16(z_ood_0), z1) + tw0.sumW(outs216[24]) + tw1.sumW(outs216[72])
    1368, 120, 24, 72, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    // + gamma_1 * eq(pow_12(z_ood_1), z2) + t10.sumW(outs216[144]) + t11.sumW(outs216[192])
    1416, 216, 144, 192, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    ...readAFinal(),
    4, 'PICK', 312, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',     // alphas_fin(192)
    FN_M21.EVAL_FINAL_MLE, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE', 'TOALTSTACK',

    // 2. sigma_next = HORNER_BLOB_CANON(w_next_eval(384), COLSK(beta_sh))
    1, 'PICK', (L1P_N_COLS_W + L1P_N_COLS_P) * 24, 'SPLIT', 'NIP',
    1, 'PICK', ...slice24(1296), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 3. t_val = EVAL_SHIFT_T(r_zc(384), r_sh(384))
    'DUP', 504, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',
    1, 'PICK', 888, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',
    FN_M21.EVAL_SHIFT_T_15, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 4 & 5. sigma_col_w & sigma_col_p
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

  // ROLE_GKR4 (TX2 IN 2): [blob_gkr4(3), gkr4_bytes(8280)(2), GKR_OUT(464)(1), a_final_tail_chk(480)(0)]
  const roleGkr4 = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    ...readAFinal(), PLONK64_FINAL_POLY_BYTES - GKR_AF_CHK_BYTES, 'SPLIT', 'NIP', 'EQUALVERIFY',
    'DUP', 'SIZE', 'NIP', GKR_OUT_BYTES, 'NUMEQUALVERIFY',
    'TOALTSTACK',
    'SWAP', 'DUP', 'SHA256', meta.gkr4.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',
    initStPre, ...readProofRoot(off.rtWIn0Off), FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    'ROT',
    GFN.GKR4_VERIFY, 'INVOKE',
    'CAT', 'CAT', 'CAT',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  // ROLE_AIR (TX2 IN 3): [blob_air(3), outEvals(1344)(2), AIR_OUT(48)(1), a_final_pref_chk(4800)(0)]
  const roleAir = asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    ...readAFinal(), AIR_AF_CHK_BYTES, 'SPLIT', 'DROP', 'EQUALVERIFY',
    'DUP', 'SIZE', 'NIP', AIR_OUT_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', PLONK_OUT_EVALS_BYTES, 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SHA256', meta.air.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',
    ...readHeadShared(),
    'DUP', 504, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP',         // r_zc(384)
    ...readGkrOut(), 32, 'SPLIT', 'NIP', 384, 'SPLIT',        // r_leaf(384), cl24||lam24
    24, 'SPLIT', 'NIP',
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'TOALTSTACK',
    initStPre, ...readProofRoot(off.rtWIn0Off), FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',
    ...pk17,
    FN_M21.P_PK, 'INVOKE', '1SUB', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'SWAP', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    'NIP', 'SWAP',
    4, 'ROLL', ...slice24(1272),                              // alpha_air at 1272
    'ROT', 'CAT', 'SWAP', 'CAT', 'FROMALTSTACK', 'CAT',
    3, 'ROLL', 'SWAP',
    AIR_ENTRY_ID, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );

  return {readShTx2Body, addShardTx2Body, addOodShTx2Body, whirOodQBody, roleHead, roleCodeCore, roleGkr4, roleAir};
}

// =========================================================================
// Program Compiler (`buildProgramIvc`) & 2-TX Spend Assembler (`buildSpendTxsIvc`)
// =========================================================================

function parseProgHash(progHash) {
  if (!progHash) throw new Error('buildProgramIvc: `progHash` (40 B or 80-char hex) is REQUIRED!');
  const bytes = typeof progHash === 'string'
    ? Uint8Array.from(Buffer.from(progHash.replace(/^0x/i, ''), 'hex'))
    : Uint8Array.from(progHash);
  if (bytes.length !== PROG_HASH_BYTES) throw new Error(`progHash must be ${PROG_HASH_BYTES} B`);
  return bytes;
}

function compactCoreBlob(mappedFull, coreIdMap, hotFreezeOrig, maxCodeLen, label) {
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
  return {blob, rawBytes: mappedFull.length, savedBytes: mappedFull.length - blob.length};
}

export function buildProgramIvc(cfg = PLONK64_PROD_CFG, {
  progHash,
  rtPre = null,
  finalEvalVariant = 'looped16',
  testStaticCtx = null,
} = {}) {
  const progHashBytes = parseProgHash(progHash);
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

  // Build full M21 base defs (with native PACK_FP_256 + FINAL_EVAL_256 + upgraded POW26 + EVAL_W0_PLONK + 2-buf MERKLE_PRUNED!)
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));

  const replaceAll = new Map([
    [FN_M21.POW25, asm(...buildPow26Ops())],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
    [FN_M21.SQZ_Q_VERIFY, asm(...buildSqzQVerifyStrideBody())],
  ]);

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

  // ---- 2. Build TX 2 `code2` (`HEAD + CODE_CORE + GKR4 + L1_PLONK_AIR`) & `rStage2Suf` (with CSV=6 Revert!) ----
  const tx2Unused = new Set([
    FN_M21.SQE, FN_M21.SUBE, HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.UNP_FWD_PK, HFN_M21.UNPF_FAST,
    FN_M21.MK_POW, FN_M21.POW25, FN_M21.MERKLE_PRUNED, FN_M21.PACK_FP_64, FN_M21.PACK_FP, FN_M21.FINAL_EVAL,
    FN_M21.FOLD_T0_BASE_K5, FN_M21.FOLD_EXT_K4, FN_M21.PREP_EQ2, FN_M21.EVAL_EQ_POW_BASE, FN_M21.EQ2_STEP,
    FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.MULF,
  ]);
  const tx2BaseDefs = [];
  for (const d of parsed0.defs) {
    if (tx2Unused.has(d.id)) continue;
    const body = replaceAll.has(d.id) ? replaceAll.get(d.id) : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    tx2BaseDefs.push(asm(body, d.id, 'DEFINE'));
  }
  const scWhirFoldBody = [
    '1SUB', 'TOALTSTACK',
    1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'TOALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
    0, 'SWAP', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT',
  ];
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
  // Compute exact `vaultLen` (constant for any 2-byte `code1Len` in 256..65535; verified below!)
  const makeTx1CommonSuf = (cLen, hC1) => {
    const pC1 = pushPrefix(cLen);
    return asm(
      'TXINPUTCOUNT', TX1_N_INPUTS, 'NUMEQUALVERIFY',
      0, 'INPUTBYTECODE', pC1.length, 'SPLIT', 'SWAP', pC1, 'EQUALVERIFY',
      cLen, 'SPLIT', 'DROP', 'DUP', 'SHA256', hC1, 'EQUALVERIFY',
      -1, 'DEFINE', -1, 'INVOKE',
    );
  };
  const expectedVaultLen = VAULT_PREF.length + makeTx1CommonSuf(5000, new Uint8Array(32)).length;
  const progPrefix = Uint8Array.from([...pushPrefix(PUB96_BYTES), ...progHashBytes]);

  const buildTx2ForTail = (p2shTail) => {
    const tx2Roles = buildTx2Roles(cfg, off, initStPre, meta, p2shTail);
    const tx2ExtraDefs = [
      asm(asm(...scWhirFoldBody), EXTRA.SC_WHIR_FOLD, 'DEFINE'),
      asm(testStaticCtx ? asm(testStaticCtx) : ctxCode(), EXTRA.HFN_CTX, 'DEFINE'),
      asm(asm(...tx2Roles.readShTx2Body), EXTRA.HFN_READ_SH, 'DEFINE'),
      asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
      asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
      asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
      asm(asm(...tx2Roles.addShardTx2Body), EXTRA.HFN_ADD_SHARD, 'DEFINE'),
      asm(asm(...buildVerifyQBody()), EXTRA.HFN_VERIFY_Q, 'DEFINE'),
      asm(asm(...tx2Roles.whirOodQBody), EXTRA.HFN_WHIR_OOD_Q, 'DEFINE'),
      asm(asm(...tx2Roles.addOodShTx2Body), EXTRA.HFN_ADD_OOD_SH, 'DEFINE'),
      asm(tx2Roles.roleHead, EXTRA.ROLE_HEAD, 'DEFINE'),
      asm(tx2Roles.roleCodeCore, EXTRA.ROLE_CODE_CORE, 'DEFINE'),
      asm(tx2Roles.roleGkr4, EXTRA.ROLE_GKR4, 'DEFINE'),
      asm(tx2Roles.roleAir, EXTRA.ROLE_AIR, 'DEFINE'),
    ];
    const tx2FullRaw = Uint8Array.from([
      ...tx2BaseDefs.flatMap((d) => [...d]),
      ...tx2ExtraDefs.flatMap((d) => [...d]),
      ...tx2Dispatch,
    ]);
    const cmp = compactCoreBlob(remapExternalCalls(tx2FullRaw, coreIdMap), coreIdMap, tx2Hot, 9200, 'TX2 CODE_CORE');
    const c2Blob = cmp.blob;
    const hC2 = sha256(c2Blob);
    const pC2 = pushPrefix(c2Blob.length);
    // redeemStage2(commit1, R_VAULT) = 0x20 || commit1(32 B) || push1(vaultLen) || R_VAULT || rStage2Suf
    const suf = asm(
      'ROT', 'IF',
        // PRIMARY BRANCH (TX 2 4-input atomic settlement, selector = 1):
        // Stack: [...tx2Items, commit1(1), R_VAULT(0)]
        'DROP',
        'INPUTINDEX', 'IF', 'DROP', 'ENDIF',                  // IN 0 keeps commit1 on top; IN 1..3 drop commit1
        'TXINPUTCOUNT', TX2_N_INPUTS, 'NUMEQUALVERIFY',
        0, 'UTXOBYTECODE',
        1,
        'BEGIN',
          'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY',
          '1ADD', 'DUP', TX2_N_INPUTS, 'NUMEQUAL',
        'UNTIL', '2DROP',
        0, 'INPUTBYTECODE', progPrefix.length, 'SPLIT', 'DROP', progPrefix, 'EQUALVERIFY',
        1, 'INPUTBYTECODE', pC2.length, 'SPLIT', 'SWAP', pC2, 'EQUALVERIFY',
        c2Blob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', hC2, 'EQUALVERIFY',
        -1, 'DEFINE', -1, 'INVOKE',
      'ELSE',
        // REVERT BRANCH (permissionless after CSV = 6 blocks, selector = 0):
        // Stack: [commit1(1), R_VAULT(0)] -> restores exact Vault BCH + CashToken to R_VAULT!
        'NIP',
        'DEPTH', 1, 'NUMEQUALVERIFY',
        'INPUTINDEX', 'NOT', 'VERIFY',
        'TXINPUTCOUNT', 2, 'LESSTHANOREQUAL', 'VERIFY',
        'TXOUTPUTCOUNT', 'DUP', 2, 'LESSTHANOREQUAL', 'VERIFY',
        2, 'NUMEQUAL', 'IF', 1, 'OUTPUTTOKENCATEGORY', new Uint8Array(0), 'EQUALVERIFY', 'ENDIF',
        STAGE2_REVERT_CSV_BLOCKS, {raw: Uint8Array.of(0xb2)}, 'DROP', // OP_CHECKSEQUENCEVERIFY
        0, 'OUTPUTBYTECODE', 'EQUALVERIFY',
        0, 'OUTPUTVALUE', 0, 'UTXOVALUE', 'NUMEQUALVERIFY',
        0, 'OUTPUTTOKENCATEGORY', 0, 'UTXOTOKENCATEGORY', 'EQUALVERIFY',
        0, 'OUTPUTTOKENCOMMITMENT', 0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY',
        0, 'OUTPUTTOKENAMOUNT', 0, 'UTXOTOKENAMOUNT', 'NUMEQUALVERIFY',
        1,
      'ENDIF',
    );
    const redeemLen = 33 + encLen(expectedVaultLen) + suf.length;
    const exactTail = 1 + encLen(redeemLen); // push(1) (1 B: OP_1) + push(redeemStage2)
    return {code2Cmp: cmp, code2Blob: c2Blob, rStage2Suf: suf, redeemStage2Len: redeemLen, p2shTailBytes: exactTail};
  };
  let tx2Res = buildTx2ForTail(250);
  for (let iter = 0; iter < 4; iter++) {
    const next = buildTx2ForTail(tx2Res.p2shTailBytes);
    const done = next.p2shTailBytes === tx2Res.p2shTailBytes && next.code2Blob.length === tx2Res.code2Blob.length;
    tx2Res = next;
    if (done) break;
  }
  const {code2Cmp, code2Blob, rStage2Suf, redeemStage2Len, p2shTailBytes} = tx2Res;

  // ---- 3. Build TX 1 `code1` (`TX1_HUB + TREE_W + TREE1 + TREE2 + TREE_PRE + DATA`) ----
  // Two-pass fixed point for `tx1CodeLen` (changes only pushPrefix length if crossing 255/65535 -> always 3 B!)
  const tx1Unused = new Set([
    FN_M21.SQE, FN_M21.SUBE, HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.UNP_FWD_PK, HFN_M21.UNPF_FAST,
    FN_M21.OBS, FN_M21.SQZ_EF, FN_M21.CHK_POW, FN_M21.SQZ_Q_VERIFY, FN_M21.SC_DEG9, FN_M21.SC_DEG2,
    FN_M21.EVAL_EQ, FN_M21.EVAL_SHIFT_T_15, FN_M21.EVAL_W0_M21, FN_M21.EVAL_FINAL_MLE,
    HFN_M21.EVAL_EQ_POW_EF, HFN_M21.HORNER_BLOB_CANON, HFN_M21.ONE_M_PK,
  ]);
  const tx1BaseDefs = [];
  for (const d of parsed0.defs) {
    if (tx1Unused.has(d.id)) continue;
    let body = replaceAll.has(d.id) ? replaceAll.get(d.id) : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    if (d.id === FN_M21.MERKLE_PRUNED) body = patchMerklePrunedForTwoBufs(body);
    tx1BaseDefs.push(asm(body, d.id, 'DEFINE'));
  }
  const tx1Hot = [
    FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
    HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
    FN_M21.UNP_F, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
    FN_M21.MERKLE_PRUNED, FN_M21.POW25, FN_M21.MK_POW,
  ];
  const buildTx1ForLen = (estLen) => {
    const r = buildTx1Roles(estLen, rtPreBytes, rStage2Suf);
    const tx1ExtraDefs = [
      asm(asm(...buildFoldT0BaseK3Ops((x) => x)), EXTRA.FOLD_T0_BASE_K3, 'DEFINE'),
      asm(asm(...r.readShTx1Body), EXTRA.HFN_READ_SH, 'DEFINE'),
      asm(asm(...buildUnpackSibs2Body()), EXTRA.HFN_UNPACK_SIBS2, 'DEFINE'),
      asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
      asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
      asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
      asm(asm(...r.tpreFoldBody), EXTRA.HFN_TPRE_FOLD, 'DEFINE'),
      asm(asm(...buildSliceLeavesBody()), EXTRA.HFN_SLICE_LEAVES, 'DEFINE'),
      asm(asm(...buildMerkleVerifyBody()), EXTRA.HFN_MERKLE_VERIFY, 'DEFINE'),
      asm(asm(...buildPushYbiBody()), EXTRA.HFN_PUSH_YBI, 'DEFINE'),
      asm(asm(...buildPairLeavesBody()), EXTRA.HFN_PAIR_LEAVES, 'DEFINE'),
      asm(asm(...buildUnpackColskBody()), EXTRA.HFN_UNPACK_COLSK, 'DEFINE'),
      asm(r.roleTx1Hub, EXTRA.ROLE_HEAD, 'DEFINE'),
      asm(r.roleT01, EXTRA.ROLE_T01, 'DEFINE'),
      asm(r.roleT2, EXTRA.ROLE_T2, 'DEFINE'),
      asm(r.roleData, EXTRA.ROLE_AIR, 'DEFINE'),
    ];
    // TX 1 dispatch: 0 -> HUB (R_VAULT), 1..8 -> enforce IN 0 == R_VAULT then 1..4 -> T01, 7 -> DATA_PF21, 5,6,8 -> T2
    const tx1Dispatch = asm(
      'INPUTINDEX',
      'DUP', 'NOT', 'IF', 'DROP', EXTRA.ROLE_HEAD, 'INVOKE',
      'ELSE',
        // CRITICAL FIX #1: Every R_HELPER input (IN 1..8) strictly binds IN 0 to exact R_VAULT!
        'DUP', 'UTXOBYTECODE', HELPER_PREF.length, 'SPLIT', 'NIP', VAULT_PREF, 'SWAP', 'CAT',
        0, 'UTXOBYTECODE', 'EQUALVERIFY',
        'DUP', 5, 'LESSTHAN', 'IF', 'DROP', EXTRA.ROLE_T01, 'INVOKE',
        'ELSE', 7, 'NUMEQUAL', 'IF', EXTRA.ROLE_AIR, 'INVOKE',
        'ELSE', EXTRA.ROLE_T2, 'INVOKE', 'ENDIF', 'ENDIF',
      'ENDIF',
    );
    const full = Uint8Array.from([
      ...tx1BaseDefs.flatMap((d) => [...d]),
      ...tx1ExtraDefs.flatMap((d) => [...d]),
      ...tx1Dispatch,
    ]);
    return compactCoreBlob(remapExternalCalls(full, coreIdMap), coreIdMap, tx1Hot, 6500, 'TX1 CODE');
  };
  let code1Cmp = buildTx1ForLen(5000);
  if (code1Cmp.blob.length !== 5000) {
    // Recompile with exact code1Len (stabilizes in 1-2 iterations!)
    for (let iter = 0; iter < 4; iter++) {
      const len = code1Cmp.blob.length;
      const next = buildTx1ForLen(len);
      code1Cmp = next;
      if (next.blob.length === len) break;
    }
  }
  const code1Blob = code1Cmp.blob;
  const hCode1 = sha256(code1Blob);
  const rCommonSuf = makeTx1CommonSuf(code1Blob.length, hCode1);

  // CRITICAL FIX #1: Split R_VAULT (ONLY IN 0) vs R_HELPER (ONLY IN 1..8, tokenless)!
  const lockingVault  = Uint8Array.from([...VAULT_PREF, ...rCommonSuf]);
  const lockingHelper = Uint8Array.from([...HELPER_PREF, ...rCommonSuf]);
  if (lockingVault.length !== expectedVaultLen) {
    throw new Error(`lockingVault length drift: ${lockingVault.length} != ${expectedVaultLen}`);
  }
  if (lockingVault.length > 75 || lockingHelper.length > 201) {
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
    off,
  };
}

function splitPadSibs2(sibsBuf, targetA, targetB) {
  const maxTot = targetA + targetB;
  if (sibsBuf.length > maxTot) throw new Error(`sibs ${sibsBuf.length} > ${maxTot}`);
  const full = new Uint8Array(maxTot);
  full.set(sibsBuf, 0);
  return {len2: u16le(sibsBuf.length / 32), sibPadA: full.subarray(0, targetA), sibPadB: full.subarray(targetA, maxTot)};
}
function padExact(buf, len) {
  if (buf.length === len) return buf;
  if (buf.length > len) throw new Error(`leaf chunk ${buf.length} > ${len}`);
  const out = new Uint8Array(len);
  out.set(buf, 0);
  return out;
}

/**
 * Assemble the complete atomic 2-TX (`TX 1 ~80.0 KB` + `TX 2 ~39.0 KB`) BCH-2026 settlement
 * for a real Rust `L1_PLONK_64K` IVC proof (`outer_proof.bin` + `pub_stmt.bin`)!
 */
export function buildSpendTxsIvc(prog, proofBytes, pubStmtBytes, finalOutputs, {
  vaultSats = 1_000_000n,
  helperSats = 20_000n,
  stage2HelperSats = 14_000n,
  tx1Inputs = null,
  allowProgHashMismatch = false,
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

  // SHARED (~1,708 B: 1,464 B prefix + q0(4B) + q1(4B!) + q2(3B))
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
  const airOut = Uint8Array.from(Buffer.concat([encodeEF(parsed.airEval), encodeEF(parsed.leafEqComb)]));

  const unshardedDfsSibs = (treeH, leavesAll, sibAll, qUnique) => {
    const s = shardPrunedMultiproof(treeH, leavesAll.map((l) => [l.idx, l.hash]), sibAll, qUnique);
    return Uint8Array.from(Buffer.concat(s.subSibs));
  };
  const sibsW   = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE0_H, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique), T0_W_SIB_A, T0_W_SIB_B);
  const sibsPre = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE0_H, parsed.t0PLeaves, parsed.sibP, parsed.q0Unique), T0_PRE_SIB_A, T0_PRE_SIB_B);
  const sibsT1  = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique), T1_SIB_A, T1_SIB_B);
  const sibsT2  = splitPadSibs2(unshardedDfsSibs(PLONK64_TREE2_H, parsed.t2Leaves, parsed.sib2, parsed.q2Unique), T2_SIB_TOT, 0);

  const computeOut48 = (wGen, leavesAll, qUnique, gamma, zNext, mNext, lo, hi) => {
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
  };
  const computeOut24Pre = (leavesAll, gamma) => {
    let gp = efSq(gamma), sumS = efZero();
    for (let j = 0; j < leavesAll.length; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      gp = efMul(gp, gamma);
    }
    return encodeEF(sumS);
  };

  const tw0Out48 = computeOut48(W26, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK64_M1, 0, Q0_SPLIT);
  const tw1Out48 = computeOut48(W26, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK64_M1, Q0_SPLIT, parsed.q0Unique.length);
  const tpOut24  = computeOut24Pre(parsed.t0PLeaves, parsed.gamma0);
  const t10Out48 = computeOut48(W25, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK64_M2, 0, Q1_SPLIT);
  const t11Out48 = computeOut48(W25, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK64_M2, Q1_SPLIT, parsed.q1Unique.length);

  const roots96 = Uint8Array.from(Buffer.concat([parsed.rtW, parsed.rt1, parsed.rt2]));
  const outs216 = Uint8Array.from(Buffer.concat([tw0Out48, tw1Out48, tpOut24, t10Out48, t11Out48]));
  const commit1 = sha256(TX1_COMMIT_TAG, roots96, sha256(shared), sha256(parsed.aFinalBytes), outs216);
  const redeemStage2 = Uint8Array.from([
    0x20, ...commit1, ...pushPrefix(prog.lockingVault.length), ...prog.lockingVault, ...prog.rStage2Suf,
  ]);
  if (redeemStage2.length !== prog.redeemStage2Len) {
    throw new Error(`redeemStage2 length drift: ${redeemStage2.length} != ${prog.redeemStage2Len}`);
  }
  const lockingStage2 = Uint8Array.from([0xaa, 0x20, ...sha256(sha256(redeemStage2)), 0x87]); // 35 B P2SH32!

  const concatLeaves = (leavesAll, lo, hi) => Uint8Array.from(Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw)));
  const t0w0L = padExact(concatLeaves(parsed.t0WLeaves, 0, Q0_SPLIT), T0W0_ALL_BYTES);
  const t0w1L = padExact(concatLeaves(parsed.t0WLeaves, Q0_SPLIT, parsed.q0Unique.length), T0W1_ALL_BYTES);
  const t0pL  = padExact(concatLeaves(parsed.t0PLeaves, 0, parsed.q0Unique.length), T0P_ALL_BYTES);
  const t1_0L = padExact(concatLeaves(parsed.t1Leaves, 0, Q1_SPLIT), T1_0_ALL_BYTES);
  const t1_1L = padExact(concatLeaves(parsed.t1Leaves, Q1_SPLIT, parsed.q1Unique.length), T1_1_ALL_BYTES);
  const t2_0L = padExact(concatLeaves(parsed.t2Leaves, 0, Q2_SPLIT1), T2_0_ALL_BYTES);
  const t2_1L = padExact(concatLeaves(parsed.t2Leaves, Q2_SPLIT1, Q2_SPLIT2), T2_1_LA_BYTES + T2_1_LB_BYTES);
  const t2_2L = padExact(concatLeaves(parsed.t2Leaves, Q2_SPLIT2, parsed.q2Unique.length), T2_2_ALL_BYTES);

  // ---- TX 1 (9 inputs: IN 0 = R_VAULT, IN 1..8 = R_HELPER, ~80.0 KB, ALL <= 94.7% opCost!) ----
  const tx1Items = [
    [prog.code1Blob, roots96, shared, t0pL],                                    // 0: TX1_HUB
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
  const tx1SourceOutputs = tx1Unl.map((_, i) => ({
    lockingBytecode: i === 0 ? prog.lockingVault : prog.lockingHelper,
    valueSatoshis: i === 0 ? vaultSats : helperSats,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
  }));
  const tx1Outputs = Array.from({length: TX2_N_INPUTS}, (_, i) => ({
    lockingBytecode: lockingStage2,
    valueSatoshis: i === 0 ? vaultSats : stage2HelperSats,
    ...(i === 0 && tokOut ? {token: tokOut.token} : {}),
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
  const tx1Raw = encodeTransaction(tx1);
  // libauth `outpointTransactionHash` uses UI byte order (reversed by `encodeTransaction` on wire!)
  const tx1TxidUi = hashTransactionUiOrder(tx1Raw);

  // ---- TX 2 (4 inputs spending TX 1's 4 P2SH32 outputs, ~39.0 KB, ALL <= 95.6% opCost, 0 B malleability!) ----
  const aFinalHeadChk = parsed.aFinalBytes.subarray(0, HEAD_AF_CHK_BYTES);
  const aFinalPrefChk = parsed.aFinalBytes.subarray(0, AIR_AF_CHK_BYTES);
  const aFinalTailChk = parsed.aFinalBytes.subarray(PLONK64_FINAL_POLY_BYTES - GKR_AF_CHK_BYTES);
  const tx2Items = [
    [pub96, parsed.proofHead, shared, outs216, aFinalHeadChk],                  // 0: HEAD
    [prog.code2Blob, auxOut, parsed.aFinalBytes],                               // 1: CODE_CORE
    [prog.blobs.gkr4, parsed.gkr4Bytes, gkrOut, aFinalTailChk],                 // 2: GKR4(L=16)
    [prog.blobs.air, parsed.outEvals, airOut, aFinalPrefChk],                   // 3: L1_PLONK_AIR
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
    valueSatoshis: vaultStage2Output.valueSatoshis,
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
  }
  const tx = {version: 2, locktime: 0, inputs, outputs};
  const raw = encodeTransaction(tx);
  return {tx, raw, bytes: raw.length, sourceOutputs};
}
