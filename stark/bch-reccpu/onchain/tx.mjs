// Complete End-to-End 1-Transaction, 10-Input `~94.2 KB` Standard BCH-2026 CashVM Verifier
// for 1-Hop `L0a/L0b (RV32IM) -> On-Chain L1_PLONK (32,768 x 32w + 8p)` (`128.21 b` conservative [BCIKS20] Johnson!):
//   - Outer 2-Tree Batched SHA256-WHIR (`M_w = 20`, `M_pre = 18`, `LB0 = 10`, `K = [5/3, 4, 4]`,
//     `ds = [2, 1]`, `H = [25, 24, 23]`, `Q = [21, 16, 13]`, `M_FINAL = 7` = `128 EFs = 3,072 B`, `pow <= 28`)
//   - Zero-duplication unsharded pruned Merkle multiproofs across ALL 4 trees (`-2,272 B` vs 2-shard!)
//   - Reuses 100% bit-exact Gate 0a `gkr4_cashvm.mjs` (`logLeaves = 15`, `7,344 B` proof)
//   - Full 160-constraint `L1_PLONK` AIR + 4-frac GKR-LogUp leaf (`l1_plonk_air_cashvm.mjs`, on-chain `RC_AT(idx)`)
//   - Immutable universal `RT_PRE` + 100% universal `blob1` (`CODE_CORE`) shared by ALL `L0a`/`L0b` guest ELFs
//   - On-chain `PROG_HASH_GL16` (`40 B`) pinned directly in bare-P2S `R` (`120 B <= 201 B`)
//     + `exit_code == 0` enforced in `ROLE_HEAD` + CashToken NFT+FT `CTX` bound into `PubStmtBytes[96..128]`
//   - `0 B` dummy padding, `0 B` malleability, `sizeConstant: true` (worst-case unsharded `maxSibs` layout!)
//
// Exact 10-Input Layout (every input `<= 9,850 B`, every op-cost `< 90.5%`, total tx `~94.2 KB <= 100,000 B`):
//   IN 0: HEAD             [pub96(96), proofHead(5160), SHARED(1640), T0w0_All(1792)]
//   IN 1: CODE_CORE        [blob1(~6750), AUX_OUT(120), T0p_All(1344)]
//   IN 2: GKR4(L=15)       [blob_gkr4(725), gkr4_bytes(7344), GKR_OUT(440), T1_0_La(1152)]
//   IN 3: L1_PLONK_AIR     [blob_air(3054), outEvals(1344), AIR_OUT(48), a_final(3072), T1_0_Lb(1920)]
//   IN 4: TREE_W_0(7+M)    [OUT48(48), len2_w(2), sibs_w_A(7552), T2_0_La(1920)]
//   IN 5: TREE_W_1(14)     [OUT48(48), sibs_w_B(6240), T0w1_All(3584)]
//   IN 6: TREE1_0(8+M)     [OUT48(48), len2_t1(2), sibs_t1_A(8640), T2_0_Lb(768)]
//   IN 7: TREE1_1(8)+PM    [OUT48(48), len2_pre(2), sibs_pre_A(6720), T1_1_All(3072)]
//   IN 8: TREE2_0(7+M)     [len2_t2(2), sibs_t2_All(8000), sibs_t1_B(1600)]
//   IN 9: TREE2_1(6)+PF    [OUT24(24), sibs_pre_B(7072), T2_1_All(2304)]
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from '../../recursive-rv32im/onchain/lib/asm.mjs';
import {ctxCode} from '../../recursive-whir/onchain/lib/ctx.mjs';
import {
  P, INV_2, sha256, u32le, u16le, encodeEF, efAdd, efMul, efSq, efZero,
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
  L1P_LOG_ROWS, L1P_N_COLS_W, L1P_N_COLS_P, L1P_DEG_ZC,
  PLONK_K_W, PLONK_K1, PLONK_K2, PLONK_M1, PLONK_M2, PLONK_M_FINAL,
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

const B0 = Uint8Array.of(0);
const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
const pk24To17 = [HFN_M21.UNP_PK_CANON, 'INVOKE'];
const INV2_EF24 = encodeEF([INV_2, 0n, 0n]);
const u24le = (n) => Uint8Array.of(n & 0xff, (n >>> 8) & 0xff, (n >>> 16) & 0xff);

// Canonical immutable `RT_PRE` commitments (bit-for-bit identical for `fib`, `rollup`, and ALL `L0a` ELFs!)
export const RT_PRE_PROD_HEX = '0abce185d677cb09ea901376c343e422e150ae16fc044bae018188318015e4ee';
export const RT_PRE_DEV8_HEX = 'f5bd204bd45e381187440955b1c22e1154c81f4bb7ddd788012ecaa8e1a2b5bc';

// Canonical 40-byte `PROG_HASH_GL16` commitments for compiled RV32IM guest ELFs (pinned in bare-P2S `R`!)
export const PROG_HASH_BYTES = 40;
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

// Stage 3B-P2 (8K-row RV32IM + native `SYSCALL_POSEIDON2_COMPRESS` precompile, 256 calls): its own `RT_PRE` and program hashes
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

export const PUB96_BYTES = 96;
export const SHARED_PREF_LEN = 1392; // zFull(480) + rZc(360) + rSh(360) + 8 EFs(192) (rtW/rt1/rt2 from proofHead, betaPre local to IN 0!)
export const AUX_OUT_BYTES = 120;    // aux24_w(24) || sigma_next(24) || t_val(24) || sigma_col_w(24) || sigma_col_p(24)
export const GKR_OUT_BYTES = 440;    // st_after_gkr(32) || r_leaf(360) || gkr_final_claim(24) || lam_final(24)
export const AIR_OUT_BYTES = 48;     // air_eval(24) || leaf_eq_comb(24)
export const GKR4_PROOF_BYTES = gkr4Geometry(L1P_LOG_ROWS).proofBytes; // 7,344 B

// Exact leaf folding splits & mathematical worst-case UNSHARDED pruned Merkle sibling targets:
//   Tree_w   (H=25, Q=21): 431 sibs = 13,792 B = 7,552 B (IN 4) + 6,240 B (IN 5)
//   Tree_pre (H=25, Q=21): 431 sibs = 13,792 B = 6,720 B (IN 7) + 7,072 B (IN 9)
//   Tree1    (H=24, Q=16): 320 sibs = 10,240 B = 8,640 B (IN 6) + 1,600 B (IN 8)
//   Tree2    (H=23, Q=13): 250 sibs =  8,000 B (single chunk on IN 8!)
export const Q0_SPLIT = 7;  // IN 4 folds 7 + verifies all 21 Tree_w Merkle; IN 5 folds 14 (0 Merkle!)
export const Q1_SPLIT = 8;  // IN 6 folds 8 + verifies all 16 Tree1 Merkle; IN 7 folds 8 + verifies all 21 Tree_pre Merkle!
export const Q2_SPLIT = 7;  // IN 8 folds 7 + verifies all 13 Tree2 Merkle; IN 9 folds 6 + folds all 21 Tree_pre leaves!

export const T0_SIB_TOT = maxSibs(PLONK_TREE0_H, PLONK_Q0) * 32; // 13,792 B (431 sibs)
export const T1_SIB_TOT = maxSibs(PLONK_TREE1_H, PLONK_Q1) * 32; // 10,240 B (320 sibs)
export const T2_SIB_TOT = maxSibs(PLONK_TREE2_H, PLONK_Q2) * 32; //  8,000 B (250 sibs)

export const T0_W_SIB_A   = 7552;                    // 236 sibs on IN 4
export const T0_W_SIB_B   = T0_SIB_TOT - T0_W_SIB_A; // 6,240 B (195 sibs) on IN 5
export const T0_PRE_SIB_A = 6720;                    // 210 sibs on IN 7
export const T0_PRE_SIB_B = T0_SIB_TOT - T0_PRE_SIB_A; // 7,072 B (221 sibs) on IN 9
export const T1_SIB_A     = 8640;                    // 270 sibs on IN 6
export const T1_SIB_B     = T1_SIB_TOT - T1_SIB_A;   // 1,600 B (50 sibs) on IN 8

// Fixed leaf chunk sizes (exact leaf boundaries, 0 B malleability!)
const T0W0_ALL_BYTES = Q0_SPLIT * PLONK_LEAF_W_BYTES;              // 1,792 B on IN 0 (last push)
const T0W1_ALL_BYTES = (PLONK_Q0 - Q0_SPLIT) * PLONK_LEAF_W_BYTES; // 3,584 B on IN 5 (last push)
const T0P_ALL_BYTES  = PLONK_Q0 * PLONK_LEAF_PRE_BYTES;            // 1,344 B on IN 1 (last push)
const T1_0_LA_BYTES  = 3 * PLONK_LEAF1_BYTES;                      // 1,152 B on IN 2 (last push)
const T1_0_LB_BYTES  = (Q1_SPLIT - 3) * PLONK_LEAF1_BYTES;         // 1,920 B on IN 3 (last push)
const T1_1_ALL_BYTES = (PLONK_Q1 - Q1_SPLIT) * PLONK_LEAF1_BYTES;  // 3,072 B on IN 7 (last push)
const T2_0_LA_BYTES  = 5 * PLONK_LEAF2_BYTES;                      // 1,920 B on IN 4 (last push)
const T2_0_LB_BYTES  = (Q2_SPLIT - 5) * PLONK_LEAF2_BYTES;         //   768 B on IN 6 (last push)
const T2_1_ALL_BYTES = (PLONK_Q2 - Q2_SPLIT) * PLONK_LEAF2_BYTES;  // 2,304 B on IN 9 (last push)

// Pre-mapping IDs for extra helpers & roles inside `CODE_CORE` (`blob1`)
// After hierarchical mapping: Tier 0 = `0..9`, Tier 2 = `17..57` + `-4..-22`, outlines = `-23..-127`.
// Tier 1 (`10..16`) and `58..127` stay 100% FREE for `blob_gkr4` (`IN 2`) and `blob_air` (`IN 3`)!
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

const encLen = (n) => pushPrefix(n).length + n;
const IN0_TAIL_BYTES = encLen(T0W0_ALL_BYTES); // 1,795 B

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
  // Exact byte offsets of rtW, rt1, rt2 inside `0 INPUTBYTECODE`:
  const rtWIn0Off = phOff;
  const rt1In0Off = phOff + rtWLen + zcLen + shLen + PLONK_K_W * 48 + fp(0);
  const rt2In0Off = phOff + rtWLen + zcLen + shLen + r0Len + PLONK_K1 * 48 + fp(1);
  return {
    pubOff, rtWLen, zcLen, shLen, r0Len, r1Len, r2PreLen, finLen, pheadLen, phHdr, phOff, shStart,
    rtWIn0Off, rt1In0Off, rt2In0Off,
  };
}

// Strict push readers (verify exact pushdata header & length -> 0 B malleability!)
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
const readProofRoot = (offIn0) => [offIn0, EXTRA.HFN_READ_RT, 'INVOKE'];
const slice24 = (offB) => [offB, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP'];

// Helper: `[offIn0(0)] -> [rt32(0)]` (reads 32-byte Merkle root directly from IN 0 proofHead)
function buildReadRtBody() {
  return [0, 'INPUTBYTECODE', 'SWAP', 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP'];
}

// Helper: `[inIdx(2), hdr(1), len(0)] -> [payload(0)]`
function buildReadFirstBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'INPUTBYTECODE',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}

// Helper: `[inIdx(3), tail(2), hdr(1), len(0)] -> [payload(0)]`
function buildReadEndBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',
    'SWAP', 'INPUTBYTECODE', 'SIZE', 'ROT', 'SUB', 'SPLIT', 'NIP',
    'FROMALTSTACK', 'SIZE', 'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK', 'FROMALTSTACK', 'SPLIT', 'DROP',
  ];
}

// Helper: `[acc0, acc1, acc2, inIdx, isW] -> [acc0', acc1', acc2']` (reads OUT48[0..24] if isW==0 else OUT48[24..48])
function buildAddShardBody() {
  return [
    'TOALTSTACK',
    pushPrefix(48), 48, EXTRA.HFN_READ_FIRST, 'INVOKE',
    24, 'SPLIT', 'FROMALTSTACK', 'IF', 'NIP', 'ELSE', 'DROP', 'ENDIF',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.ADDE, 'INVOKE',
  ];
}

// Stride-aware SQZ_Q_VERIFY (4B for H0=25, 3B for H1=24 & H2=23 -> saves 29 B in SHARED!):
// Stack in: [st(5), Q(4), domN(3), stride(2), qUnique(1), map_QB(0)] -> [st'(0)]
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

// Helper: `[st(3), qCount(2), domN(1), stride(0)]` (pops `qStream` from altstack, leaves `qStream'` on altstack) -> `[st'(0)]`
function buildVerifyQBody() {
  return [
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'PICK', 'MUL', 'SPLIT',
    4, 'PICK', 'SPLIT', 'TOALTSTACK',
    FN_M21.SQZ_Q_VERIFY, 'INVOKE',
  ];
}

// Helper: `[qSlice(2), wInv(1), stride(0)]` -> `[qSlice(0)]` (pushes `[-1, ybi_0, ..., ybi_{k-1}]` onto altstack)
function buildPushYbiBody() {
  return [
    'SWAP', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    8, 'PICK',
    'BEGIN',
      8, 'PICK', 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN_M21.POW25, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',
  ];
}

const readPub96    = () => readFirstPush(0, PUB96_BYTES);
const readAuxOut   = () => readFromEnd(1, AUX_OUT_BYTES, encLen(T0P_ALL_BYTES));
const readT0pAll   = () => readLastPush(1, T0P_ALL_BYTES);
const readGkrOut   = () => readFromEnd(2, GKR_OUT_BYTES, encLen(T1_0_LA_BYTES));
const readOutEvals = () => readFromEnd(3, PLONK_OUT_EVALS_BYTES, encLen(AIR_OUT_BYTES) + encLen(PLONK_FINAL_POLY_BYTES) + encLen(T1_0_LB_BYTES));
const readAirOut   = () => readFromEnd(3, AIR_OUT_BYTES, encLen(PLONK_FINAL_POLY_BYTES) + encLen(T1_0_LB_BYTES));
const readAFinal   = () => readFromEnd(3, PLONK_FINAL_POLY_BYTES, encLen(T1_0_LB_BYTES));
const readHeadShared = () => [EXTRA.HFN_READ_SH, 'INVOKE'];

const assertAllZero = [
  'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
];

// Helper: unpack `[len2(4), sibPadA(3), TA(2), sibPadB(1), TB(0)] -> [sibsA(1), sibsB(0)]`
// Verifies exact TA, TB sizes, `len2 * 32 <= TA + TB`, AND all-zero padding tail across BOTH buffers!
// Supports single-buffer mode via `sibPadB = ""`, `TB = 0` (e.g. Tree2).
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

// Helper: `[leaves(3), qSlice(2), leafBytes(1), stride(0)] -> [leavesExact(1), qSlice(0)]`
function buildSliceLeavesBody() {
  return [
    2, 'PICK', 'SIZE', 'NIP', 'SWAP', 'DIV', 'MUL',
    'ROT', 'SWAP', 'SPLIT',
    ...assertAllZero,
    'SWAP',
  ];
}
const sliceExactLeaves = (leafBytes, stride) => [leafBytes, stride, EXTRA.HFN_SLICE_LEAVES, 'INVOKE'];

// Helper: `[sibsA(7), sibsB(6), rt32(5), treeH(4), leavesAll(3), qAll(2), leafBytes(1), stride(0)] -> []`
// Verifies exact zero-padded tail on FULL `leavesAll`, hashes all leaves into `layerBlob` (converting
// 3-byte or 4-byte LE indices to 4-byte `u32le`), and runs 2-buffer unsharded `MERKLE_PRUNED`!
function buildMerkleVerifyBody() {
  return [
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',                       // alt: [leafBytes, stride]
    EXTRA.HFN_SLICE_LEAVES, 'INVOKE',                         // [sibsA(5), sibsB(4), rt32(3), treeH(2), leavesExact(1), qAll(0)]
    new Uint8Array(0), 'ROT', 'ROT',                          // [..., rt32(4), treeH(3), layerBlob=""(2), leavesExact(1), qAll(0)]
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK',                         // [..., layerBlob(4), leavesExact(3), qAll(2), leafBytes(1), stride(0)]
      '2DUP', 'TOALTSTACK', 'TOALTSTACK',
      'ROT', 'SWAP', 'SPLIT', 'TOALTSTACK',                   // alt: [idxRem, leafBytes, stride] | [..., layerBlob(3), leavesExact(2), leafBytes(1), idxBytes(0)]
      B0, 'CAT', 4, 'SPLIT', 'DROP', 'TOALTSTACK',            // alt: [idx4, idxRem, leafBytes, stride] | [..., layerBlob(2), leavesExact(1), leafBytes(0)]
      'SPLIT', 'TOALTSTACK',                                  // alt: [lvsRem, idx4, idxRem, leafBytes, stride] | [..., layerBlob(1), leaf(0)]
      'SHA256', 'FROMALTSTACK', 'FROMALTSTACK',               // [..., layerBlob(3), h(2), lvsRem(1), idx4(0)]
      'ROT', 'CAT', 'ROT', 'SWAP', 'CAT',                     // [..., lvsRem(1), layerBlob'(0)]
      'SWAP', 'FROMALTSTACK',                                 // [..., layerBlob'(2), lvsRem(1), idxRem(0)]
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                   // [sibsA(4), sibsB(3), rt32(2), treeH(1), layerBlob(0)]
    'FROMALTSTACK', 'FROMALTSTACK', '2DROP',
    4, 'ROLL', 4, 'ROLL',
    FN_M21.MERKLE_PRUNED, 'INVOKE',
  ];
}

// Helper: `[leaves(1), leafBytes(0)]` (pops `ybi`s & sentinel `-1` from altstack) -> `["", lv_{k-1}, ybi_{k-1}, ..., lv_0, ybi_0]`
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

// Helper: `[alphasBlob(0)]` -> `[R_0, R_1, R_2, ...]`
function buildUnpackColskBody() {
  return [
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  ];
}

// Helper for ROLE_CODE_CORE:
//   Stack in:  [SH(7), w0(6), w1(5), w2(4), zOodOff(3), zOff(2), inA(1), inB(0)]
//   Stack out: [SH(3), w0'(2), w1'(1), w2'(0)]
function buildAddOodShBody() {
  return [
    'TOALTSTACK', 'TOALTSTACK',                               // alt: [inA, inB] | [SH(5), w0(4), w1(3), w2(2), zOodOff(1), zOff(0)]
    'OVER', 'TOALTSTACK',                                     // alt: [zOodOff, inA, inB]
    5, 'PICK', 'ROT', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // [SH(5), w0(4), w1(3), w2(2), zOff(1), zOod(0)]
    5, 'PICK', 480, 'SPLIT', 'DROP', 'ROT', 'SPLIT', 'NIP',   // zNext = SH[zOff..480]
    HFN_M21.EVAL_EQ_POW_EF, 'INVOKE',                         // [SH(6), w0..w2, eq0..eq2]
    6, 'PICK', 'FROMALTSTACK', 24, 'ADD', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN_M21.UNP_EF, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.ADDE, 'INVOKE',             // [SH(3), w0..w2]
    'FROMALTSTACK', 1, EXTRA.HFN_ADD_SHARD, 'INVOKE',
    'FROMALTSTACK', 1, EXTRA.HFN_ADD_SHARD, 'INVOKE',
  ];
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

// 2-buffer Post-Order DFS `MERKLE_PRUNED`: `[root_32B, height, layer_blob, sibsA, sibsB] -> []`
// Identical to `FN_M21.MERKLE_PRUNED` except `SWAP -> ROT ROT` so `sibsB` chunks beneath `sibsA` on altstack!
function patchMerklePrunedForTwoBufs(origBodyBytes) {
  // Original starts with: `-1 TOALTSTACK "" SWAP BEGIN ...` (bytes: 4f 6b 00 7c 65 ...)
  if (origBodyBytes[0] !== 0x4f || origBodyBytes[1] !== 0x6b || origBodyBytes[2] !== 0x00 || origBodyBytes[3] !== 0x7c) {
    throw new Error('patchMerklePrunedForTwoBufs: unexpected MERKLE_PRUNED prologue');
  }
  // Replace `0x7c` (OP_SWAP) with `0x7b, 0x7b` (OP_ROT, OP_ROT)!
  return Uint8Array.from([0x4f, 0x6b, 0x00, 0x7b, 0x7b, ...origBodyBytes.subarray(4)]);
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

  // 0. Exact stack depth, push lengths, & enforce `exit_code == 0` (`pub96[48..52] == 0x00000000`)!
  ops.push(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0W0_ALL_BYTES, 'NUMEQUALVERIFY', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', PUB96_BYTES, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_PREF_LEN, 'GREATERTHAN', 'VERIFY',
    2, 'ROLL', 48, 'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', new Uint8Array(4), 'EQUALVERIFY', // exit_code == 0!
    // Stack: [proofHead(1), SHARED(0)]
  );

  // 1. Skip rt_w (32 B, read directly from proofHead by IN 2/3/4!), read GKR_OUT (from IN 2) -> set st = st_after_gkr!
  ops.push(
    'SWAP', 32, 'SPLIT', 'TOALTSTACK', 'DROP',                // alt: [remPhead] | [SHARED(0)]
    ...readGkrOut(),                                          // [SHARED(1), GKR_OUT(440)]
    32, 'SPLIT', 360, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // [SHARED(2), st_after_gkr(1), gkr_cl_24(0)]
    'TOALTSTACK',                                             // alt: [remPhead, gkr_cl_24] | [SHARED(1), st(0)]
  );

  // 2. 15-Round Deg-9 Zerocheck (`L1_PLONK` AIR + 4-frac GKR4 Leaf)
  ops.push(
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(2, 1200, 24), // alpha_air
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
    'DUP', ...chkSh(7, 480, 360),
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
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1224, 24), // beta_sh
    ...readAuxOut(),                                          // [SHARED(3), remPhead(2), st(1), AUX_OUT(120)]
    24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',       // [..., aux24_w(4), sig_next(3), t_val(2), sig_col_w(1), sig_col_p(0)]
    4, 'ROLL', 'TOALTSTACK',                                  // alt: [aux24_w]
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',                 // alt: [aux24_w, sig_col_p, sig_col_w, t_val] | [SHARED, remPhead, st, sig_next]
    FN_M21.UNP_EF, 'INVOKE',
    0, L1P_LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',                                 // [SHARED(6), remPhead'(5), st'(4), sh0..sh2, r_sh(0)]
    ...chkSh(6, 840, 360),
    // Read [sigma_shift(24) || sigma_shift_pre(24)] (48 B) & observe!
    4, 'ROLL', 48, 'SPLIT', 'TOALTSTACK',                     // alt: [..., remPhead''] | [SHARED, st', sh0..sh2, sigSh48]
    4, 'ROLL', 'OVER', FN_M21.OBS, 'INVOKE', 'TOALTSTACK',    // alt: [..., remPhead'', st'']
    24, 'SPLIT', 'TOALTSTACK',                                // alt: [..., remPhead'', st'', sigShPre24] | [SHARED, sh0..sh2, sigSh24]
    'DUP', 'TOALTSTACK',                                      // alt: [..., remPhead'', st'', sigShPre24, sigSh24]
    FN_M21.UNP_EF, 'INVOKE',
    // Pop t_val from beneath 4 alt items:
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK', 2, 'ROLL', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN_M21.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // 4. Initial 2-Tree Batched WHIR Claim:
  //    `(sig_col_w + eta * sigSh) + beta_pre * (sig_col_p + eta * sigShPre)`
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK',                           // [SHARED(2), remPhead(1), st(0)]
    FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE', ...chkSh(3, 1248, 24), // gamma_col
    FN_M21.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN_M21.PK_EF, 'INVOKE', ...chkSh(6, 1272, 24), // eta
    ...pk17, 'TOALTSTACK',                                    // alt: [aux24_w, sig_col_p, sig_col_w, sigSh, sigShPre, eta_pk]
    FN_M21.SQZ_EF, 'INVOKE',
    ...pk17,                                                  // [SHARED(3), remPhead(2), st(1), beta_pre_pk(0)]
    'DUP', 'TOALTSTACK',                                      // alt: [aux24_w, sig_col_p, sig_col_w, sigSh, sigShPre, eta_pk, beta_pre_pk]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // [..., beta_pre(6), beta_pre_save(5), eta(4), sigShPre(3), sigSh(2), sigColW(1), sigColP(0)]
    ...pk24To17, 'TOALTSTACK',                                // alt: [aux24_w, sigColP_pk]
    ...pk24To17, 'TOALTSTACK',                                // alt: [aux24_w, sigColP_pk, sigColW_pk]
    ...pk24To17, 2, 'PICK', HFN_M21.MULE_RAW, 'INVOKE',       // eta * sigSh
    'FROMALTSTACK', 'ADD', FN_M21.CANON17, 'INVOKE',          // wPart = sigColW + eta*sigSh
    'TOALTSTACK',                                             // alt: [aux24_w, sigColP_pk, wPart]
    HFN_M21.UNP_PK_CANON, 'INVOKE', FN_M21.MULE_PK, 'INVOKE', // eta * sigShPre (range-checked: every limb < P)
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',     // alt: [aux24_w, wPart] | [..., beta_pre, beta_pre_save, eta*sigShPre, sigColP]
    'ADD', FN_M21.CANON17, 'INVOKE',                          // pPart
    'SWAP', 'TOALTSTACK',                                     // alt: [aux24_w, wPart, beta_pre_save] | [..., beta_pre, pPart]
    HFN_M21.MULE_RAW, 'INVOKE',                               // beta_pre * pPart
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',     // alt: [aux24_w, beta_pre_save] | [..., beta_pre*pPart, wPart]
    'ADD', FN_M21.CANON17, 'INVOKE',
    FN_M21.UNPK_SK, 'INVOKE',                                 // [SHARED(5), remPhead(4), st(3), cl0..cl2] | alt: [aux24_w, beta_pre_pk]
    5, 'PICK', SHARED_PREF_LEN, 'SPLIT', 'NIP', 'TOALTSTACK', // alt: [aux24_w, beta_pre_pk, qStream]
  );

  const verifyNextQ = (qCount, treeH, stride) => [qCount, 1 << treeH, stride, EXTRA.HFN_VERIFY_Q, 'INVOKE'];

  // 5. WHIR Round 0 (`K_w = 5`, fold PoW at `s == 0`, `Q0 = 21`, `H = 25`; `Tree_w = IN 4,5`, `Tree_pre = IN 9`)
  ops.push(
    th(cfg.foldPow[0]), PLONK_K_W, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 0, 120),
    1296, th(cfg.queryPow[0]), PLONK_Q0, 4, 4, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    // Pop beta_pre_pk from beneath [st', remPhead, qStream] on altstack:
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [..., st', remPhead, qStream, beta_pre_pk]
    'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [aux24_w, qStream, remPhead, st'] | [..., beta_pre_pk]
    // + scale_pre * sumS_pre (IN 9 push 0!), where scale_pre = beta_pre * (1 - a0[3]) * (1 - a0[4])!
    4, 'PICK', 72, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',
    4, 'PICK', 96, HFN_M21.GET_PK17, 'INVOKE', HFN_M21.ONE_M_PK, 'INVOKE',
    FN_M21.MULE_PK, 'INVOKE',                                 // scale_pre_pk
    ...readFirstPush(9, 24), ...pk24To17,
    FN_M21.MULE_PK, 'INVOKE', FN_M21.UNPK_SK, 'INVOKE', FN_M21.ADDE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',                           // [SHARED, cl0..cl2, st', remPhead]
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',                          // [SHARED, remPhead, st', cl0..cl2]
  );

  // 6. WHIR Round 1 (`K1 = 4`, fold PoW at `s == 0`, `Q1 = 16`, `H = 24`; `Tree1 = IN 6,7`)
  ops.push(
    th(cfg.foldPow[1]), PLONK_K1, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 120, 96),
    1344, th(cfg.queryPow[1]), PLONK_Q1, 3, 6, EXTRA.HFN_WHIR_OOD_Q, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    4, 'ROLL', 4, 'ROLL', 4, 'ROLL',
  );

  // 7. WHIR Round 2 (`K2 = 4`, fold PoW at `s == 0`, `Q2 = 13`, `H = 23`) + `a_final (3,072 B from IN 3)` + Final 7-rd SC!
  ops.push(
    th(cfg.foldPow[2]), PLONK_K2, EXTRA.SC_WHIR_FOLD, 'INVOKE',
    ...chkSh(6, 216, 96),
    // Observe a_final (3,072 B from IN 3!)
    3, 'ROLL', ...readAFinal(), FN_M21.OBS, 'INVOKE',         // [SHARED(5), remPhead(4), cl0..cl2, st'(0)]
    0, PLONK_M_FINAL, 6, 'ROLL', 3, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN_M21.SC_DEG2, 'INVOKE',                                 // [SHARED(6), remPhead'(5), st'(4), cl0..cl2, alphas_fin(0)]
    ...chkSh(6, 312, 168),
    ...(cfg.queryPow[2] > 0 ? [
      4, 'ROLL', 8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      4, 'ROLL', 'SWAP', th(cfg.queryPow[2]), FN_M21.CHK_POW, 'INVOKE',
    ] : [
      4, 'ROLL', 'SIZE', 'NIP', 'NOT', 'VERIFY',
      3, 'ROLL',
    ]),
    ...verifyNextQ(PLONK_Q2, PLONK_TREE2_H, 3), 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',           // qStream empty!
    FN_M21.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'EQUALVERIFY',                            // whir_claim == aux24_w (verified in IN 1!)
    'DROP',                                                   // drop SHARED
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
    'NIP',                                                    // [AUX_OUT(0)]
    ...readOutEvals(),                                        // [AUX_OUT(1), outEvals(0)]
    ...readHeadShared(),                                      // [AUX_OUT(2), outEvals(1), SH(0)]

    // 1. aux24_w = EVAL_FINAL_MLE(a_final, alphas_fin) * W_FINAL_V
    'DUP', 480, 'SPLIT', 'DROP',                              // zFull (480 B)
    1, 'PICK', 480, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',     // rZc (360 B)
    2, 'PICK', 840, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',     // rSh (360 B)
    3, 'PICK', ...slice24(1248),     // gammaCol
    4, 'PICK', ...slice24(1224),     // betaSh
    5, 'PICK', ...slice24(1272),     // eta
    FN_M21.EVAL_W0_M21, 'INVOKE',                             // [AUX_OUT, outEvals, SH, w0, w1, w2]
    // + gamma_0 * eq(pow_15(z_ood_0), z1) + sumW(IN 4) + sumW(IN 5)
    1296, 120, 4, 5, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    // + gamma_1 * eq(pow_11(z_ood_1), z2) + sumW(IN 6) + sumW(IN 7)
    1344, 216, 6, 7, EXTRA.HFN_ADD_OOD_SH, 'INVOKE',
    ...readAFinal(),                                          // a_final (3,072 B)
    4, 'PICK', 312, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',     // alphas_fin (7 EFs = 168 B)
    FN_M21.EVAL_FINAL_MLE, 'INVOKE',
    FN_M21.MULE, 'INVOKE', FN_M21.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [aux24_w]

    // 2. sigma_next = HORNER_BLOB_CANON(w_next_eval(384B), COLSK(beta_sh))
    1, 'PICK', (L1P_N_COLS_W + L1P_N_COLS_P) * 24, 'SPLIT', 'NIP',
    1, 'PICK', ...slice24(1224), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
    HFN_M21.HORNER_BLOB_CANON, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 3. t_val = EVAL_SHIFT_T_15(r_zc, r_sh)
    'DUP', 480, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    1, 'PICK', 840, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',
    FN_M21.EVAL_SHIFT_T_15, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',

    // 4. sigma_col_w = HORNER_BLOB_CANON(w_eval(768B), COLSK(gamma_col))
    // 5. sigma_col_p = HORNER_BLOB_CANON(p_eval(192B), COLSK(gamma_col))
    'DUP', ...slice24(1248), FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',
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

// ROLE_GKR4 (IN 2): [blob_gkr4(3), gkr4_bytes(7344)(2), GKR_OUT(440)(1), T1_0_La(768)(0)]
function buildRoleGkr4(off, initStPre, gkrMeta) {
  return asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T1_0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', GKR_OUT_BYTES, 'NUMEQUALVERIFY',
    'TOALTSTACK',                                             // alt: [GKR_OUT]
    'SWAP', 'DUP', 'SHA256', gkrMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',   // [gkr4_bytes]
    // st_gkr_init = OBS(initStPre, rt_w)
    initStPre, ...readProofRoot(off.rtWIn0Off), FN_M21.OBS, 'INVOKE',
    // pubStmt128 = pub96 || CTX()
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    'ROT',                                                    // [st_gkr_init, pubStmt128, gkr4_bytes]
    GFN.GKR4_VERIFY, 'INVOKE',                                // [st_final(32), r_leaf(360), final_claim(24), lam_final(24)]
    'CAT', 'CAT', 'CAT',
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// ROLE_AIR (IN 3): [blob_air(4), outEvals(1344)(3), AIR_OUT(48)(2), a_final(3072)(1), T1_0_Lb(1920)(0)]
function buildRoleAir(off, initStPre, airMeta) {
  return asm(
    'DEPTH', 5, 'NUMEQUALVERIFY',
    'SIZE', T1_0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'SIZE', PLONK_FINAL_POLY_BYTES, 'NUMEQUALVERIFY', 'DROP',
    'DUP', 'SIZE', 'NIP', AIR_OUT_BYTES, 'NUMEQUALVERIFY', 'TOALTSTACK', // alt: [AIR_OUT]
    'DUP', 'SIZE', 'NIP', PLONK_OUT_EVALS_BYTES, 'NUMEQUALVERIFY',
    'SWAP', 'DUP', 'SHA256', airMeta.hash, 'EQUALVERIFY',
    SUB_BLOB_LOAD_ID, 'DEFINE', SUB_BLOB_LOAD_ID, 'INVOKE',   // [outEvals(0)]
    // Read SHARED & GKR_OUT
    ...readHeadShared(),                                      // [outEvals(1), SH(0)]
    'DUP', 480, 'SPLIT', 'NIP', 360, 'SPLIT', 'DROP',         // r_zc(360)
    ...readGkrOut(), 32, 'SPLIT', 'NIP', 360, 'SPLIT',        // [outEvals, SH, r_zc, r_leaf, cl24||lam24]
    24, 'SPLIT', 'NIP',                                       // lam_gkr_24
    // Compute lam_air = -lam_gkr = P_PK - lam_gkr
    ...pk24To17, FN_M21.P_PK, 'INVOKE', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'TOALTSTACK',                                             // alt: [AIR_OUT, lam_air_24]
    // Re-squeeze (gamma_lu, beta_lu) from OBS(OBS(initStPre, rt_w), pub96 || CTX())
    initStPre, ...readProofRoot(off.rtWIn0Off), FN_M21.OBS, 'INVOKE',
    ...readPub96(), EXTRA.HFN_CTX, 'INVOKE', 'CAT',
    FN_M21.OBS, 'INVOKE',
    FN_M21.SQZ_EF, 'INVOKE',                                  // [..., st1, g0, g1, g2]
    ...pk17,                                                  // gamma_lu_pk
    // beta_air = -(gamma_lu + 1) = P_PK - 1 - gamma_lu
    FN_M21.P_PK, 'INVOKE', '1SUB', 'SWAP', 'SUB', FN_M21.CANON17, 'INVOKE', HFN_M21.PK17_TO_24, 'INVOKE',
    'SWAP', FN_M21.SQZ_EF, 'INVOKE', FN_M21.PK_EF, 'INVOKE',  // [..., beta_air_24, st2, gamma_air_24 (=beta_lu)]
    'NIP', 'SWAP',                                            // [..., gamma_air_24, beta_air_24]
    // Build chals(96) = alpha_air || gamma_air || beta_air || lam_air
    4, 'ROLL', ...slice24(1200),     // alpha_air_24 (consumed SH!)
    'ROT', 'CAT', 'SWAP', 'CAT', 'FROMALTSTACK', 'CAT',       // [outEvals(3), r_zc(2), r_leaf(1), chals(0)]
    3, 'ROLL', 'SWAP',                                        // [r_zc(3), r_leaf(2), outEvals(1), chals(0)]
    AIR_ENTRY_ID, 'INVOKE',                                   // [out48]
    'FROMALTSTACK', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// ROLE_T01 (IN 4, 5: Tree_w H=25, K=5, M1=15; IN 6, 7: Tree1 H=24, K=4, M2=11; IN 7 also verifies Tree_pre Merkle!)
// IN 4 (TREE_W_0) & IN 6 (TREE1_0) verify the FULL UNSHARDED Merkle multiproof of Tree_w / Tree1!
// IN 7 (TREE1_1+PM) verifies the FULL UNSHARDED Merkle multiproof of Tree_pre against immutable RT_PRE!
// IN 5 (TREE_W_1) verifies ZERO Merkle paths — only folds & sumW its 14 Tree_w leaves!
function buildRoleTreeWAnd1(off, rtPre) {
  const isT0 = ['INPUTINDEX', 6, 'LESSTHAN'];                  // IN 4, 5 -> Tree_w; IN 6, 7 -> Tree1
  const isFirst = ['INPUTINDEX', 2, 'MOD', 'NOT'];             // IN 4, 6 -> first shard + tree Merkle; IN 5, 7 -> second shard!
  const ops = [
    ...readHeadShared(),                                       // [..., SH(0)]
    // Extract full qAll for this tree from SHARED[SHARED_PREF_LEN..] (4B for Tree_w, 3B for Tree1!)
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    ...isT0, 'IF',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'ELSE',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'ENDIF',
    // Stack: [input_items..., SH(1), qAll(0)]
    'TOALTSTACK', 'TOALTSTACK',                                // alt top->bot: [SH, qAll] | stack: [input_items...]

    ...isFirst, 'IF',
      // IN 4: [OUT48(3), len2_w(2), sibs_w_A(1), T2_0_La(0)]
      // IN 6: [OUT48(3), len2_t1(2), sibs_t1_A(1), T2_0_Lb(0)]
      'DEPTH', 4, 'NUMEQUALVERIFY',
      3, 'PICK', 'SIZE', 'NIP', 48, 'NUMEQUALVERIFY',
      ...isT0, 'IF',
        'SIZE', T2_0_LA_BYTES, 'NUMEQUALVERIFY', 'DROP',       // [OUT48, len2_w, sibs_w_A]
        T0_W_SIB_A, ...readFromEnd(5, T0_W_SIB_B, encLen(T0W1_ALL_BYTES)), T0_W_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',                      // [OUT48, sibsA, sibsB]
        ...readLastPush(0, T0W0_ALL_BYTES),                    // leaves0
        'DUP', ...readLastPush(5, T0W1_ALL_BYTES), 'CAT',      // leavesAll
      'ELSE',
        'SIZE', T2_0_LB_BYTES, 'NUMEQUALVERIFY', 'DROP',       // [OUT48, len2_t1, sibs_t1_A]
        T1_SIB_A, ...readLastPush(8, T1_SIB_B), T1_SIB_B,
        EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',                      // [OUT48, sibsA, sibsB]
        ...readLastPush(2, T1_0_LA_BYTES), ...readLastPush(3, T1_0_LB_BYTES), 'CAT', // leaves0
        'DUP', ...readLastPush(7, T1_1_ALL_BYTES), 'CAT',      // leavesAll
      'ENDIF',
      // Stack: [OUT48(4), sibsA(3), sibsB(2), leaves0(1), leavesAll(0)] | alt: [SH, qAll]
      'SWAP', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      ...isT0, 'IF',
        ...readProofRoot(off.rtWIn0Off), PLONK_TREE0_H, 3, 'ROLL', 3, 'ROLL', PLONK_LEAF_W_BYTES, 4,
      'ELSE',
        ...readProofRoot(off.rt1In0Off), PLONK_TREE1_H, 3, 'ROLL', 3, 'ROLL', PLONK_LEAF1_BYTES, 3,
      'ENDIF',
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',                       // [OUT48(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',          // [OUT48(3), leaves0(2), SH(1), qAll(0)]
      ...isT0, 'IF', Q0_SPLIT * 4, 'ELSE', Q1_SPLIT * 3, 'ENDIF', 'SPLIT', 'DROP',
      0, 'TOALTSTACK',
    'ELSE',
      // IN 5 (TREE_W_1):     [OUT48(2), sibs_w_B(1), T0w1_All(0)]
      // IN 7 (TREE1_1 + PM): [OUT48(3), len2_pre(2), sibs_pre_A(1), T1_1_All(0)]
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
        T0_PRE_SIB_A, ...readFromEnd(9, T0_PRE_SIB_B, encLen(T2_1_ALL_BYTES)), T0_PRE_SIB_B,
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
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',                      // [OUT48(3), leavesExact(2), SH(1), qSlice(0)]

    // Common folding & sumW tail (stack: [OUT48(3), leaves(2), SH(1), qSlice(0)] | alt: [lo])
    // gamma & gp = gamma^(lo + 2)
    1, 'PICK', ...isT0, 'IF', 1320, 'ELSE', 1368, 'ENDIF', HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'IF',
      'BEGIN', 'TOALTSTACK', 'OVER', FN_M21.MULE_PK, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL',
    'ENDIF', 'DROP',
    '2DUP', 'TOALTSTACK', 'TOALTSTACK',                       // alt: [gp_S, gamma_S] | stack: [OUT48(5), leaves(4), SH(3), qSlice(2), gamma(1), gp(0)]

    // Single MK_POW(wInvDom, 6) -> [stride, T0..T5, b24] (8 items!)
    ...isT0, 'IF', 4, W30_INV, 'ELSE', 3, W28_INV, 'ENDIF', 6, FN_M21.MK_POW, 'INVOKE',
    -1, 'TOALTSTACK',
    10, 'PICK',                                               // qSlice (depth 2 + 8 = 10!)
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
      'DUP', 'IF', 1, 24, ...isT0, 'ADD', 'LSHIFTNUM', 'SWAP', 'SUB', 'ENDIF',
      FN_M21.POW25, 'INVOKE',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD',
      ...isT0, 'IF', 'DUP', 'MUL', P, 'MOD', 'ENDIF',
      9, 'NUM2BIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    '2DROP', '2DROP', '2DROP', '2DROP',                       // drop [stride, T0..T5, b24]
    'FROMALTSTACK',                                           // uBlob

    // Evaluate sumW using INV_2 odd-M padding trick (`M1=15 -> 16`, `M2=11 -> 12`) then double ONCE!
    // Uses canonical MULE_PK per leaf -> acc lanes < 28*P << 2^135 (0.000000% CANON17 sign-bit overflow!)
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
    4, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',             // OUT48[24..48] == sumW!

    // Pair leaves with ybi & fold -> check sumS against OUT48[0..24]
    'DROP',                                                   // drop qSlice -> [OUT48, leaves, SH]
    ...isT0, 'IF', 120, 'ELSE', 120, 'SPLIT', 'NIP', 96, 'ENDIF', 'SPLIT', 'DROP', 'SWAP',
    384, ...isT0, 7, 'LSHIFTNUM', 'SUB', EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',                           // [..., gamma_S, gp_S]
    ...isT0, 'IF', INV_32, 'ELSE', INV_16, 'ENDIF', 'MUL', FN_M21.CANON17, 'INVOKE', 'SWAP',
    'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',

    'DEPTH', 2, 'SUB', 'ROLL',                                // alphas blob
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

// HFN_TPRE_FOLD (called inside IN 9 BEFORE Tree2 fold):
// Stack in: [OUT24(1), SH(0)] (ONLY these 2 items on main stack!) -> []
// Reads T0p_All(1344) from IN 1, folds ALL 21 base-K3 leaves (using canonical MULE_PK -> 0% overflow!), verifies == OUT24!
function buildTpreFoldBody() {
  return [
    ...readT0pAll(), 'SWAP',                                  // [OUT24(2), leaves(1), SH(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP', // q0All
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',                       // [OUT24(3), leaves(2), SH(1), q0All(0)]
    2, 'ROLL', 'SWAP', ...sliceExactLeaves(PLONK_LEAF_PRE_BYTES, 4),
    'TOALTSTACK', 'SWAP', 'FROMALTSTACK',                     // [OUT24(3), leavesExact(2), SH(1), q0All(0)]

    // Compute gamma_0 & gp = gamma_0^2 * INV_8 -> save on altstack
    1, 'PICK', 1320, HFN_M21.GET_PK17, 'INVOKE',
    'DUP', 'DUP', FN_M21.MULE_PK, 'INVOKE',
    INV_8, 'MUL', FN_M21.CANON17, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK',                               // alt: [gamma_0, gp_scaled]

    // MK_POW(W28_INV, 6) -> ybi = W28_INV^idx onto altstack above sentinel -1
    W28_INV, 4, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    'DROP',                                                   // drop q0All -> [OUT24(2), leaves(1), SH(0)]

    // Slice alphas_0[0..3] (72 B = SHARED[0..72]), pair leaves with ybi!
    72, 'SPLIT', 'DROP', 'SWAP',                              // [OUT24, alphas3(72), leaves]
    PLONK_LEAF_PRE_BYTES, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    0, 'TOALTSTACK',                                          // alt top->bot: [acc=0, gamma_0, gp_scaled]

    // Unpack alphas3 -> [a0_pk, a1_pk, R2_0, R2_1, R2_2] (5 items!)
    'DEPTH', 2, 'SUB', 'ROLL',
    24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    24, 'SPLIT', 'SWAP', HFN_M21.UNP_PK_CANON, 'INVOKE', 'SWAP',
    FN_M21.UNP_EF, 'INVOKE', FN_M21.COLSK, 'INVOKE',

    // Fold all 21 leaves via FOLD_T0_BASE_K3 + canonical MULE_PK (acc < 21*P << 2^135!)
    'BEGIN',
      6, 'ROLL', 6, 'ROLL',
      EXTRA.FOLD_T0_BASE_K3, 'INVOKE',
      FN_M21.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [..., folded(3), acc(2), gamma(1), gp(0)]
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

// ROLE_T2 (IN 8: Tree2_0 H=23, K2=4, 7 leaves + UNSHARDED 13-leaf Merkle; IN 9: Tree2_1 6 leaves + 21 Tree_pre folds!)
function buildRoleTree2(off) {
  const leafBytes = PLONK_LEAF2_BYTES;
  const isT20 = ['INPUTINDEX', 8, 'NUMEQUAL'];
  const ops = [
    ...readHeadShared(),
    // Extract full q2All (3B stride!) from SHARED
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', PLONK_Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', PLONK_Q1, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 3, 'MUL', 'SPLIT', 'DROP',
    'TOALTSTACK', 'TOALTSTACK',                               // alt top->bot: [SH, q2All]

    ...isT20, 'IF',
      // IN 8: [len2_t2(2), sibs_t2_All(8000)(1), sibs_t1_B(1600)(0)]
      'DEPTH', 3, 'NUMEQUALVERIFY',
      'SIZE', T1_SIB_B, 'NUMEQUALVERIFY', 'DROP',
      T2_SIB_TOT, new Uint8Array(0), 0,
      EXTRA.HFN_UNPACK_SIBS2, 'INVOKE',                       // [sibsA(1), ""(0)]
      ...readLastPush(4, T2_0_LA_BYTES), ...readLastPush(6, T2_0_LB_BYTES), 'CAT', // leaves0 (7 lvs: 5 IN4 + 2 IN6)
      'DUP', ...readLastPush(9, T2_1_ALL_BYTES), 'CAT',       // leavesAll (13 lvs = leaves0 || T2_1_All)
      'SWAP', 'TOALTSTACK',                                   // alt: [leaves0, SH, q2All] | [sibsA(2), ""(1), leavesAll(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [sibsA, "", leavesAll, leaves0, SH, q2All]
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [leaves0, SH, q2All] | [sibsA(3), ""(2), leavesAll(1), q2All(0)]
      ...readProofRoot(off.rt2In0Off), PLONK_TREE2_H,
      3, 'ROLL', 3, 'ROLL', leafBytes, 3,
      EXTRA.HFN_MERKLE_VERIFY, 'INVOKE',                      // []
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [leaves0(2), SH(1), q2All(0)]
      Q2_SPLIT * 3, 'SPLIT', 'DROP',                          // q2_0
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(leafBytes, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',                   // [leavesExact(2), SH(1), q2(0)]
    'ELSE',
      // IN 9: [tpOut24(24)(2), sibs_pre_B(7072)(1), T2_1_All(2304)(0)]
      'DEPTH', 3, 'NUMEQUALVERIFY',
      2, 'PICK', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
      'DUP', 'SIZE', 'NIP', T2_1_ALL_BYTES, 'NUMEQUALVERIFY',
      'SWAP', 'SIZE', T0_PRE_SIB_B, 'NUMEQUALVERIFY', 'DROP', // [tpOut24(1), T2_1_All(0)]
      // Save T2_1_All on altstack, copy SH, fold all 21 Tree_pre leaves & verify == tpOut24!
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', // alt: [T2_1_All, SH, q2All] | [tpOut24(1), SH(0)]
      EXTRA.HFN_TPRE_FOLD, 'INVOKE',                          // [] (verified tpOut24!)
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [T2_1_All(2), SH(1), q2All(0)]
      Q2_SPLIT * 3, 'SPLIT', 'NIP',                           // q2_1
      'SIZE', 0, 'GREATERTHAN', 'VERIFY',
      2, 'ROLL', 'SWAP', ...sliceExactLeaves(leafBytes, 3),
      'TOALTSTACK', 'SWAP', 'FROMALTSTACK',                   // [leavesExact(2), SH(1), q2(0)]
    'ENDIF',

    // Common fold + FINAL_EVAL(128) tail: [leavesExact(2), SH(1), q2(0)]
    1, 'PICK', 216, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK', // alphas_2 (96 B = SHARED[216..312])
    W27_INV, 3, EXTRA.HFN_PUSH_YBI, 'INVOKE',
    2, 'PICK', leafBytes, EXTRA.HFN_PAIR_LEAVES, 'INVOKE',
    'FROMALTSTACK',                                           // alphas_2 (96 B)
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

function parseProgHash(progHash) {
  if (!progHash) {
    throw new Error(
      'buildProgram: `progHash` (40-byte PROG_HASH_GL16 or 80-char hex) is REQUIRED to pin the allowed RISC-V ELF in locking script R!',
    );
  }
  const bytes = typeof progHash === 'string'
    ? Uint8Array.from(Buffer.from(progHash.replace(/^0x/i, ''), 'hex'))
    : Uint8Array.from(progHash);
  if (bytes.length !== PROG_HASH_BYTES) {
    throw new Error(`buildProgram: progHash must be ${PROG_HASH_BYTES} bytes (got ${bytes.length})`);
  }
  return bytes;
}

/**
 * `pinnedStatement` (optional, 96 B = `PubStmtBytes[0..96]`): also fix the program's public inputs
 * and outputs (their hash), entry point and exit code in `R`. Without it `R` fixes only the program,
 * and the application must check the inputs and outputs itself.
 */
export function buildProgram(cfg = PLONK_PROD_CFG, {
  progHash,
  pinnedStatement = null,
  rtPre = null,
  finalEvalVariant = 'looped8',
  compact = true,
  maxCodeLen = 9600,
  testStaticCtx = null,
} = {}) {
  const progHashBytes = parseProgHash(progHash);
  const isDev8 = cfg.foldPow[0] === 8 && cfg.queryPow[0] === 8;
  const rtPreBytes = rtPre
    ? (typeof rtPre === 'string' ? Uint8Array.from(Buffer.from(rtPre, 'hex')) : Uint8Array.from(rtPre))
    : Uint8Array.from(Buffer.from(isDev8 ? RT_PRE_DEV8_HEX : RT_PRE_PROD_HEX, 'hex'));
  if (rtPreBytes.length !== 32) throw new Error('buildProgram: rtPre must be 32 bytes');

  const off = headOffsetsPlonk(cfg);
  const initStPre = sha256(sha256(domainHeaderPlonk(cfg)), B0, rtPreBytes);

  // 1. Build base WHIR defs & swap in L1_PLONK-specific PACK_FP(128), FINAL_EVAL(128), EVAL_W0_PLONK, 2-buf MERKLE_PRUNED, FOLD_T0_BASE_K3!
  const coreRaw0 = buildCoreDefsM21({finalEvalVariant: 'looped16'});
  const recOpsRaw0 = buildRecCoreOpsDefsM21();
  const parsed0 = parseProgramDefs(Uint8Array.from([...coreRaw0, ...recOpsRaw0]));

  const replaceMap = new Map([
    [FN_M21.PACK_FP, asm(...buildPackFp128Ops(FN_M21.PACK_FP_64))],
    [FN_M21.FINAL_EVAL, asm(...buildFinalEval128Ops((x) => x, finalEvalVariant))],
    [FN_M21.EVAL_W0_M21, asm(...buildEvalW0PlonkOps((x) => x))],
    [FN_M21.SQZ_Q_VERIFY, asm(...buildSqzQVerifyStrideBody())],
  ]);
  const unusedBaseIds = new Set([FN_M21.SQE, FN_M21.SUBE, HFN_M21.SUB_PK, HFN_M21.ADD_PK, HFN_M21.UNP_FWD_PK, HFN_M21.UNPF_FAST]);
  const baseDefsArr = [];
  for (const d of parsed0.defs) {
    if (unusedBaseIds.has(d.id)) continue;
    let body = replaceMap.has(d.id)
      ? replaceMap.get(d.id)
      : Uint8Array.from(d.body.flatMap((t) => [...t.bytes]));
    if (d.id === FN_M21.MERKLE_PRUNED) {
      body = patchMerklePrunedForTwoBufs(body);
    }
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

  // 4. Build `SC_WHIR_FOLD`, `HFN_CTX`, `HFN_READ_SH`, `HFN_UNPACK_SIBS2`, all 7 roles, and 11-input dispatch!
  // SC_WHIR_FOLD: [remPhead(6), st(5), cl0(4), cl1(3), cl2(2), th(1), K(0)] -> [remPhead'(5), st'(4), cl0'..cl2', alphas(0)]
  const scWhirFoldBody = asm(
    '1SUB', 'TOALTSTACK',                                     // alt: [K-1] | [remPhead(5), st(4), cl0..cl2, th(0)]
    1, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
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
    asm(asm(...buildUnpackSibs2Body()), EXTRA.HFN_UNPACK_SIBS2, 'DEFINE'),
    asm(asm(...buildSliceLeavesBody()), EXTRA.HFN_SLICE_LEAVES, 'DEFINE'),
    asm(asm(...buildMerkleVerifyBody()), EXTRA.HFN_MERKLE_VERIFY, 'DEFINE'),
    asm(asm(...buildReadEndBody()), EXTRA.HFN_READ_END, 'DEFINE'),
    asm(asm(...buildReadFirstBody()), EXTRA.HFN_READ_FIRST, 'DEFINE'),
    asm(asm(...buildAddShardBody()), EXTRA.HFN_ADD_SHARD, 'DEFINE'),
    asm(asm(...buildVerifyQBody()), EXTRA.HFN_VERIFY_Q, 'DEFINE'),
    asm(asm(...buildPushYbiBody()), EXTRA.HFN_PUSH_YBI, 'DEFINE'),
    asm(asm(...buildReadRtBody()), EXTRA.HFN_READ_RT, 'DEFINE'),
    asm(asm(...buildWhirOodQBody()), EXTRA.HFN_WHIR_OOD_Q, 'DEFINE'),
    asm(asm(...buildPairLeavesBody()), EXTRA.HFN_PAIR_LEAVES, 'DEFINE'),
    asm(asm(...buildUnpackColskBody()), EXTRA.HFN_UNPACK_COLSK, 'DEFINE'),
    asm(asm(...buildAddOodShBody()), EXTRA.HFN_ADD_OOD_SH, 'DEFINE'),
    asm(asm(...buildTpreFoldBody()), EXTRA.HFN_TPRE_FOLD, 'DEFINE'),
    asm(buildRoleHead(cfg, off), EXTRA.ROLE_HEAD, 'DEFINE'),
    asm(buildRoleCodeCore(), EXTRA.ROLE_CODE_CORE, 'DEFINE'),
    asm(buildRoleGkr4(off, initStPre, meta.gkr4), EXTRA.ROLE_GKR4, 'DEFINE'),
    asm(buildRoleAir(off, initStPre, meta.air), EXTRA.ROLE_AIR, 'DEFINE'),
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
    // Freeze ONLY the innermost high-frequency hot kernels (incl. POW25 & MK_POW to save -808k ops!);
    // allow cold/moderate functions (roles, FINAL_EVAL, FOLD_EXT_K4, FOLD_T0_BASE_K5, etc.) to outline cleanly!
    const hotFreezeOrig = [
      FN_M21.MULE_PK, FN_M21.CANON17, FN_M21.P_PK, HFN_M21.MULE_RAW,
      HFN_M21.UNP_PK_CANON, HFN_M21.PK17_TO_24, FN_M21.UNPK_SK, FN_M21.COLSK,
      FN_M21.UNP_F, FN_M21.OBS, FN_M21.PAIRK, FN_M21.QUAD_STEP, FN_M21.EQ2_STEP,
      FN_M21.MERKLE_PRUNED, FN_M21.POW25, FN_M21.MK_POW,
    ];
    const frozenOrigIds = new Set(hotFreezeOrig.map((id) => coreIdMap.get(id)).filter((x) => x !== undefined));
    const res = compactProgramV2(mappedFull, {
      pinnedIds,
      globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
      localOneBytePool: [], // outlined helpers in CODE_CORE get negative Tier-2 IDs (-27..-127)!
      frozenOrigIds,
      mode: 'size',
      minSave: 2,
      maxOutlines: 220,
      skipLoops: false,
    });
    // Relocate any outlined helpers to negative Tier-2 (-27..-127) so 10..127 stay 100% clean!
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
  const pinned = pinnedStatement === null ? progHashBytes : Uint8Array.from(pinnedStatement);
  if (pinnedStatement !== null) {
    if (pinned.length !== PUB96_BYTES) throw new Error(`buildProgram: pinnedStatement must be ${PUB96_BYTES} bytes (got ${pinned.length})`);
    if (Buffer.compare(pinned.subarray(0, PROG_HASH_BYTES), progHashBytes) !== 0) throw new Error('buildProgram: pinnedStatement is for a different program than progHash');
  }
  const progPrefix = Uint8Array.from([...pushPrefix(PUB96_BYTES), ...pinned]); // [0x4c, 0x60, PROG_HASH_GL16(40B) or all 96 B]

  // Single 120 B <= 201 B bare-P2S locking bytecode R shared by ALL 10 inputs:
  //   1. Fixes TXINPUTCOUNT == 10 and identical locking bytecode R across all 10 inputs.
  //   2. Pins the exact 40-byte `PROG_HASH_GL16` at IN 0 push 0 (`0x4c 0x60 || PROG_HASH_GL16`),
  //      keeping `blob1` (`h0`) 100% universal across EVERY RV32IM guest program!
  //   3. Authenticates universal `blob1` (`CODE_CORE`) at IN 1 push 0 via `SHA256 == h0` and invokes it.
  const locking = asm(
    'TXINPUTCOUNT', N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    0, 'INPUTBYTECODE', progPrefix.length, 'SPLIT', 'DROP', progPrefix, 'EQUALVERIFY',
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
    rawCoreLen: mappedFull.length,
    compactStats,
    off,
    h0,
    coreIdMap,
  };
}

function splitPadSibs2(sibsBuf, targetA, targetB) {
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

function padExact(buf, len) {
  if (buf.length === len) return buf;
  if (buf.length > len) throw new Error(`leaf chunk ${buf.length} > ${len}`);
  const out = new Uint8Array(len);
  out.set(buf, 0);
  return out;
}

/**
 * Build the complete 11-input `<= 96 KB` standard BCH-2026 spending transaction
 * for a REAL exported Rust `L1_PLONK` proof (`outer_proof.bin` + `pub_stmt.bin`)!
 */
export function buildSpendTx(prog, proofBytes, pubStmtBytes, outputs, {allowProgHashMismatch = false} = {}) {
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

  // SHARED (1,616 B = 1,392 B prefix + 224 B qStream: 4B q0Unique + 3B q1Unique/q2Unique!)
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

  // Build single UNSHARDED post-order DFS Merkle sibling stream for each of the 4 trees!
  const unshardedDfsSibs = (treeH, leavesAll, sibAll, qUnique) => {
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const s = shardPrunedMultiproof(treeH, allPairs, sibAll, qUnique);
    return Uint8Array.from(Buffer.concat(s.subSibs));
  };

  const sibsW   = splitPadSibs2(unshardedDfsSibs(PLONK_TREE0_H, parsed.t0WLeaves, parsed.sibW, parsed.q0Unique), T0_W_SIB_A, T0_W_SIB_B);
  const sibsPre = splitPadSibs2(unshardedDfsSibs(PLONK_TREE0_H, parsed.t0PLeaves, parsed.sibP, parsed.q0Unique), T0_PRE_SIB_A, T0_PRE_SIB_B);
  const sibsT1  = splitPadSibs2(unshardedDfsSibs(PLONK_TREE1_H, parsed.t1Leaves, parsed.sib1, parsed.q1Unique), T1_SIB_A, T1_SIB_B);
  const sibsT2  = splitPadSibs2(unshardedDfsSibs(PLONK_TREE2_H, parsed.t2Leaves, parsed.sib2, parsed.q2Unique), T2_SIB_TOT, 0);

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
    let gp = efSq(gamma);
    let sumS = efZero();
    for (let j = 0; j < leavesAll.length; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      gp = efMul(gp, gamma);
    }
    return encodeEF(sumS);
  };

  const tw0Out48 = computeOut48(W25, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, 0, Q0_SPLIT);
  const tw1Out48 = computeOut48(W25, parsed.t0WLeaves, parsed.q0Unique, parsed.gamma0, parsed.z1, PLONK_M1, Q0_SPLIT, parsed.q0Unique.length);
  const tpOut24  = computeOut24Pre(parsed.t0PLeaves, parsed.gamma0);
  const t10Out48 = computeOut48(W24, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, 0, Q1_SPLIT);
  const t11Out48 = computeOut48(W24, parsed.t1Leaves, parsed.q1Unique, parsed.gamma1, parsed.z2, PLONK_M2, Q1_SPLIT, parsed.q1Unique.length);

  const concatLeaves = (leavesAll, lo, hi) => Uint8Array.from(Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw)));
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
