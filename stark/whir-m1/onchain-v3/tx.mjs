// Complete End-to-End 1-Transaction BCH-2026 CashVM Verifier for WHIR-M1 v2 (131.51-bit Johnson soundness, Full ZK).
//
// 6-Input Single-Transaction, Single-Code-Blob P2S Covenant (every input locked by identical ~70 B P2S locking bytecode R):
//   In 0 (HEAD):     Statement NF + CTX introspection (<2^56) + M3 domain-separated Transcript + M1 rejection-sampled SQZ_EF
//                    + all 11 PoWs + 11-rd Deg-5 row-blinded Zerocheck + 11-rd Deg-2 Shift SC + WHIR R0/R1/Final sumchecks
//                    + SHARED state + O(1) SQZ_Q_VERIFY(Q0=21, Q1=15) + terminal verification
//   In 1 (CODE):     Single compacted CODE blob + verifies AUX72 = F_FIN_V || AIR_V || W0_V
//                    (EVAL_FINAL_MLE + all 51 Poseidon2 M1 AIR constraints + EVAL_W0 M0=16 analytic weight & spread Libra masks)
//   In 2 (TREE-0p0): Tree 0 left shard (11q pruned SHA-256 Merkle h=21 + Base-Field iFFT32 fold + inline EQ_POW11 -> PV0||PW0)
//   In 3 (TREE-0p1): Tree 0 right shard (10q pruned SHA-256 Merkle h=21 + Base-Field iFFT32 fold + inline EQ_POW11 -> PV1||PW1)
//   In 4 (TREE-1p0): Tree 1 left shard (8q pruned SHA-256 Merkle h=21 + k1=4 PAIRK fold * u^127 == FINAL_EVAL(a_rev, u=ybi^16))
//   In 5 (TREE-1p1): Tree 1 right shard (7q pruned SHA-256 Merkle h=21 + k1=4 PAIRK fold * u^127 == FINAL_EVAL(a_rev, u=ybi^16))
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, W26_INV, W25_INV, G1_INV,
} from './lib/kernels.mjs';
import {buildHeadDefs, HFN, RC_INIT, RC_FINAL, RC_INT, MATRIX_DIAG_8, M4, IV_NF} from './lib/head_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u64le, u32le, encodeEF, efAdd, efMul, efSub, efSq, efScale, readEF,
  parseWhirProof, shardPrunedMultiproof, Transcript, domainHeader,
  LOG_ROWS_BLIND, K0, K1, Q0, Q1, TREE0_H, TREE1_H, M_FINAL,
} from './lib/js_ref.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 6;
const Q0_SPLIT = 11; // 11 + 10 = 21
const Q1_SPLIT = 8;  // 8 + 7 = 15
const SHARED_PREF_LEN = 1160;

// Exact constant-size checked zero-pad targets: SIBS.SIZE + PAD.SIZE == PAD_TARGETS[inIdx].
// Set to the EXACT mathematical maximum sibling bytes for h=21 (0 B active op-cost padding!):
//   11q: 192*32=6144, 10q: 176*32=5632, 8q: 144*32=4608, 7q: 127*32=4064.
// Note: when SIBS == max_sibs, PAD is 0 B (OP_0 = 1 B); for smaller SIBS, PAD pads to constant size (0 B malleable!).
export const PAD_TARGETS = {
  2: 6144, // TREE-0p0 (11q, exact math max 192 sibs)
  3: 5632, // TREE-0p1 (10q, exact math max 176 sibs)
  4: 4608, // TREE-1p0 (8q,  exact math max 144 sibs)
  5: 4064, // TREE-1p1 (7q,  exact math max 127 sibs)
};

const ROLE_HEAD = 60;
const ROLE_CODE = 61;
const ROLE_T0 = 62;
const ROLE_T1 = 63;

function headOffsets(foldPow, queryPow) {
  const pheadLen = 32 + 24 + LOG_ROWS_BLIND * 120 + 600 + 24 + LOG_ROWS_BLIND * 48 + 48
    + K0 * (48 + (foldPow[0] > 0 ? 8 : 0)) + 32 + 24 + (queryPow[0] > 0 ? 8 : 0);
  const ptailLen = K1 * (48 + (foldPow[1] > 0 ? 8 : 0)) + 3072 + M_FINAL * 48 + (queryPow[1] > 0 ? 8 : 0);
  const nfOff = 1;
  const phHdr = pushPrefix(pheadLen);
  const phOff = 33 + phHdr.length;
  const ptHdr = pushPrefix(ptailLen);
  const ptOff = phOff + pheadLen + ptHdr.length;
  const shStart = ptOff + ptailLen;
  const fpOffInTail = K1 * (48 + (foldPow[1] > 0 ? 8 : 0));
  const outerOffInHead = 32 + 24 + LOG_ROWS_BLIND * 120; // 1376 (s:192, u:192, sn:192, v_g_zc:24)
  return {pheadLen, ptailLen, nfOff, phHdr, phOff, ptHdr, ptOff, shStart, fpOffInTail, outerOffInHead};
}

// Read Input 0's `SHARED` blob (checked PUSHDATA2 header + exact remaining length!)
function readHeadShared(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];
}

// Read 48B first push from input `inIdx` (checked 0x30 header)
const readPush48 = (inIdx) => [
  inIdx, 'INPUTBYTECODE', 1, 'SPLIT', 'SWAP', Uint8Array.of(48), 'EQUALVERIFY', 48, 'SPLIT', 'DROP',
];

// Read `len`-byte 2nd push from input `inIdx` after a fixed first push of length `firstLen`
const readSecondPush = (inIdx, firstLen, len) => {
  const skip = pushPrefix(firstLen).length + firstLen;
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', skip, 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

// Role 60 (HEAD): verifies NF, CTX (<2^56), domain-separated transcript, 11 PoWs, 11-rd ZC/SH, R0/R1/Fin SC, SHARED, SQZ_Q_VERIFY, terminal eq
function buildRoleHead(rootLanes, cfg, codeLen, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootLanes.map(u64le));
  const INIT_ST = sha256(domainHeader(cfg));
  const ops = [];

  // Unlocking stack on entry: [NF, PHEAD, PTAIL, SHARED]
  ops.push('DEPTH', 4, 'NUMEQUALVERIFY');
  ops.push(
    3, 'PICK', 'SIZE', 32, 'NUMEQUALVERIFY',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.ptailLen, 'NUMEQUALVERIFY',
  );

  // Compute CTXB (<2^56 per lane by construction) + absorb 0x00||ROOT||NF||CTXB, rt0, h_zc
  ops.push(
    {raw: ctxCode()},
    INIT_ST, B0, 'CAT', ROOT_BYTES, 'CAT', 5, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    3, 'ROLL', 32, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), 10,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                         // alt: [alpha_airB, tau_240B]
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau, rho_zcB]
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    LOG_ROWS_BLIND, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG5, 'INVOKE',
    5, 'ROLL', 600, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // Check 11-rd row-blinded Zerocheck terminal:
    //   zc_claim == (1 - r_zc[10]) * EVAL_EQ(tau, r_zc[0..10]) * AIR_V + rho_zc * v_g_zc
    'FROMALTSTACK', 'FROMALTSTACK',
    5, 'PICK', 240, 'SPLIT', 'TOALTSTACK',                 // [..., tau_240B, r_zc_240B] | alt: [alpha_airB, r10B]
    FN.EVAL_EQ, 'INVOKE',
    1, 0, 0, 'FROMALTSTACK', FN.UNP_EF, 'INVOKE', FN.SUBE, 'INVOKE', // 1 - r10
    FN.MULE, 'INVOKE',
    ...readSecondPush(1, codeLen, 72), 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    3, 'ROLL', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // Outer Shift Sumcheck (11 rounds deg 2)
  ops.push(
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, rho_shB]
    // sh_target = sum_{j=0}^7 beta_sh^j * sn_eval[j] via fast 17B-slot HORNER_PK (out600 already <P checked!)
    3, 'PICK', 384, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', 8,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    0, LOG_ROWS_BLIND, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 48, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    9, 'PICK', 4, 'PICK', FN.EVAL_NEXT, 'INVOKE',
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // Combine outer claims into initial WHIR claim
  ops.push(
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB, etaB]
    // sigma_loc = sum_{c=0}^{15} gamma_col^c * [s_eval||u_eval][c] via fast 17B-slot HORNER_PK!
    5, 'PICK', 384, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', 16,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    13, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    14, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    11, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 7, 'ROLL', 'DROP',
  );

  // WHIR Round 0 (k0 = 5 rounds + PoW)
  ops.push(
    th(foldPow[0]), K0,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 32, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [..., z_oodB]
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    ...(queryPow[0] > 0 ? ['SWAP', 8, 'SPLIT', 'ROT', 'ROT', th(queryPow[0]), FN.CHK_POW, 'INVOKE'] : []),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'DUP', Uint8Array.of(2, Math.ceil(Q0 / 8) - 1), 'CAT', 'SHA256',
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_air, beta, gamma_col, eta, z_ood, gamma1]
    // Add gamma1 * y_ood + PV0 (In 2 push0[0..24]) + PV1 (In 3 push0[0..24])
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    ...readPush48(2), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readPush48(3), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.ADDE, 'INVOKE',
  );

  // WHIR Round 1 (k1 = 4 rounds + PoW) + Final Poly + Final 7-round Sumcheck
  ops.push(
    th(foldPow[1]), K1,
    13, 'ROLL',
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 3072, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    'ROT', 'DROP',
    0, M_FINAL, 3, 'ROLL', 3, 'ROLL',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...(queryPow[1] > 0 ? [
      5, 'ROLL', 8, 'SPLIT',
      'SWAP', 6, 'ROLL', 'SWAP', th(queryPow[1]), FN.CHK_POW, 'INVOKE',
    ] : [
      5, 'ROLL', 5, 'ROLL',
    ]),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
  );

  // Verify SHARED[0..1160] prefix + SQZ_Q_VERIFY(Q0=21, Q1=15) on SHARED[1160..]!
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    17, 'PICK', 15, 'PICK', 'CAT',
    6, 'PICK', 'CAT',
    12, 'PICK', 'CAT',
    8, 'PICK', 'CAT',
    14, 'PICK', 'CAT',
    17, 'PICK', 'CAT',
    16, 'PICK', 'CAT',
    1, 'PICK', 'CAT',
    3, 'PICK', 'CAT',
    2, 'PICK', 'CAT',
    4, 'PICK', 'CAT',
    13, 'PICK', 'CAT',
    7, 'PICK', 'CAT',                                      // exact 1160 B prefix!
    19, 'PICK', SHARED_PREF_LEN, 'SPLIT',
    'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK',                                        // sh_q_tail = u8(u0)||q0(4u0)||pos0(21)||u8(u1)||q1(4u1)||pos1(15)
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    Q0, 'SPLIT', 'TOALTSTACK',
    14, 'PICK', Q0, 1 << TREE0_H, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    Q1, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    8, 'PICK', Q1, 1 << TREE1_H, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
  );

  // Terminal WHIR check:
  //   cl_end == (W0_V + gamma1*EVAL_EQ_POW11_EF(z_ood, r1_full) + PW0 + PW1) * F_FIN_V
  ops.push(
    4, 'PICK', FN.UNP_EF, 'INVOKE',
    21, 'PICK', 176, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',
    FN.EVAL_EQ_POW11_EF, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    ...readPush48(2), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readPush48(3), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readSecondPush(1, codeLen, 72),
    'DUP', 48, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    3, 'ROLL', 'TOALTSTACK',
    FN.ADDE, 'INVOKE',
    'FROMALTSTACK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    FN.PK_EF, 'INVOKE',
    11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

// Role 61 (CODE): verifies AUX72 = F_FIN_V(24) || AIR_V(24) || W0_V(24)
function buildRoleCode(off) {
  const ops = [
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DEPTH', 2, 'SUB', 'PICK', 'SIZE', 72, 'NUMEQUALVERIFY',
    ...readHeadShared(off),                                // [..., AUX72(1), SHARED(0)]
    // 1. Check F_FIN_V (AUX72[0..24]) == EVAL_FINAL_MLE(finalPoly, alpha_fin):
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    1, 'PICK', 272, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN.EVAL_FINAL_MLE, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 2. Check AIR_V (AUX72[24..48]) == EVAL_AIR(r_zc[0..10], s, u, sn, NF, alpha_air):
    'DUP', 472, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',      // r_zc[0..10]
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    192, 'SPLIT', 192, 'SPLIT', 192, 'SPLIT', 'DROP',      // s, u, sn
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', // NF
    5, 'PICK', 1000, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // alpha_air(3)
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 3. Check W0_V (AUX72[48..72]) == EVAL_W0(z_full_384B, r_zc_264B, r_prime_264B, gamma_col, beta_sh, eta):
    'DUP', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    1, 'PICK', 176, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP', 'CAT', // z_full (384 B)
    1, 'PICK', 472, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',  // r_zc (264 B)
    2, 'PICK', 736, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',  // r_prime (264 B)
    3, 'PICK', 1024, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',  // gamma_col
    4, 'PICK', 1048, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',  // beta_sh
    5, 'PICK', 1072, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',  // eta
    FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 48, 'SPLIT', 'NIP', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 62 (TREE-0p0 / TREE-0p1): shared by In 2 (left 11q) and In 3 (right u0-11q)!
// Merkle-first (h=21) + ONE shared MK_POW(W26_INV, 7) for BOTH z=W21^idx (T1..T6 + 1 sq!) & ybi=W26_INV^idx (T0..T5!) + EQ_POW11!
function buildRoleTree0(off) {
  const splitBytes = 4 * Q0_SPLIT; // 44 B
  const t0Size = 1 << TREE0_H;     // 2097152
  const ops = [
    // Entry stack: [PVPW(3), LEAVES(2), SIBS(1), PAD(0)]
    'DEPTH', 4, 'NUMEQUALVERIFY',
    0, 'INPUTINDEX', 3, 'NUMEQUAL', 'IF', PAD_TARGETS[3], 'ELSE', PAD_TARGETS[2], 'ENDIF',
    3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    // Remaining stack: [PVPW(2), LEAVES(1), SIBS(0)]
    'DEPTH', '1SUB', 'PICK', 'SIZE', 48, 'NUMEQUALVERIFY', // PVPW_48B (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // LEAVES   (bottom[1])
    'DEPTH', 3, 'SUB', 'PICK',                             // SIBS     (bottom[2])
    ...readHeadShared(off),                                // [..., PVPW(3), LEAVES(2), SIBS(1), SHARED(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 3, 'NUMEQUAL', 'IF', splitBytes, 'SPLIT', 'NIP', 'ELSE', splitBytes, 'SPLIT', 'DROP', 'ENDIF',
    // 1. Merkle-first: hash LEAVES (272B) -> layer, verify MERKLE_PRUNED(rt0, 21, layer, SIBS)!
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 272, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 32, 'SPLIT', 'DROP', TREE0_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // 2. Compute gpB (gamma1^2 for In 2, gamma1^{11+2} = gamma1^{13} for In 3) and G0..G2 = COLSK(gamma1):
    1, 'PICK', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',     // [..., g(5..3), g2(2..0)]
    'INPUTINDEX', 3, 'NUMEQUAL', 'IF',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',   // [..., g, g2, g4]
      FN.MULE, 'INVOKE',                                   // [..., g, g6]
      FN.SQE, 'INVOKE',                                    // [..., g, g12]
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',  // [..., g, g13]
    'ENDIF',
    FN.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.COLSK, 'INVOKE',
    // Stack: [..., PVPW(8), LEAVES(7), SIBS(6), SHARED(5), q0_shard(4), gpB(3), G0(2), G1(1), G2(0)]
    // 3. ONE shared MK_POW(W26_INV, 6) -> [T0(5)..T5(0)] (20-bit POW5 + 1-bit MSB trick, 1 fewer table & lookup!):
    //    - z_i = W21^{idx} = (-1)^{e>>20} * (W26_INV^{16*(e & (2^20-1))})^2 using T1..T5!
    //    - DROP T5 -> ybi_i = W26_INV^{idx} = (-2^57)^{idx>>20} * W26_INV^{idx & (2^20-1)} using T0..T4!
    W26_INV, 6, FN.MK_POW, 'INVOKE',                       // [..., q0_shard(10), gpB(9), G(8..6), T0(5)..T5(0)]
    -1, 'TOALTSTACK',
    10, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', t0Size, 'SWAP', 'SUB', t0Size, 'MOD',
      'DUP', 20, 'RSHIFTNUM', 'TOALTSTACK',                // alt: [..., q_rem', hi]
      1048576, 'MOD', FN.POW6, 'INVOKE', 'DUP', 'MUL', P, 'MOD',
      'FROMALTSTACK', 'IF', P, 'SWAP', 'SUB', 'ENDIF',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',                                               // drop q_rem="" AND T5 -> T0..T4 at 4..0!
    -1, 'TOALTSTACK',                                      // alt: [-1, z_0..z_{n-1}, -1]
    9, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 20, 'RSHIFTNUM', 'TOALTSTACK',
      1048576, 'MOD', FN.POW6, 'INVOKE',
      'FROMALTSTACK', 'IF', 57, 'LSHIFTNUM', P, 'MOD', P, 'SWAP', 'SUB', 'ENDIF',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // drop q_rem + T0..T4 -> alt: [-1, z_0..z_{n-1}, -1, ybi_0..ybi_{n-1}]
    2, 'PICK', 'TOALTSTACK', 1, 'PICK', 'TOALTSTACK', 'DUP', 'TOALTSTACK',
    5, 'PICK', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP', 'TOALTSTACK',
    new Uint8Array(0), 8, 'PICK',
    'BEGIN',
      272, 'SPLIT', 'SWAP', 256, 'SPLIT', 'DROP', 'SWAP',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'ROT', 3, 'ROLL',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    // 4. Loop 1 backwards: FOLD_T0_BASE + direct 17B-slot Horner pv_pk (hoisted INV_32!)
    0, 'TOALTSTACK',
    'BEGIN',
      16, 'ROLL',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      FN.FOLD_T0_BASE, 'INVOKE',
      16, 'PICK', 16, 'PICK', 16, 'PICK', 'FROMALTSTACK',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      16, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP',
    FN.UNPK_SK, 'INVOKE', INV_32, FN.MULF, 'INVOKE',
    6, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
    // 5. Loop 2 backwards: EQ_POW11_EVAL + direct 17B-slot Horner pw_pk
    6, 'PICK', 176, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP', FN.EQ_POW11_PRECOMP, 'INVOKE',
    // Stack: [..., gpB(32), G0(31), G1(30), G2(29), pvB(28), C0..C3(27..0)]
    0, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      FN.EQ_POW11_EVAL, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',    // eq_pk (G0 at depth 32!)
      32, 'PICK', 32, 'PICK', 32, 'PICK', 'FROMALTSTACK',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN',
      'ROT', 'ROT', 'TOALTSTACK', 'TOALTSTACK',
    'UNTIL',
    ...Array.from({length: 14}, () => '2DROP'),            // drop C0..C3 (28 items)
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP',
    FN.UNPK_SK, 'INVOKE',
    7, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
    'CAT',
    9, 'PICK', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 63 (TREE-1p0 / TREE-1p1): shared by In 4 (left 8q) and In 5 (right u1-8q)!
// Merkle-first (h=21) + POW6(W25_INV) + k1=4 FOLD_T1_HOISTED (384B leaf + 16B salt) + FINAL_EVAL(u = ybi^16)!
function buildRoleTree1(off) {
  const splitBytes = 4 * Q1_SPLIT; // 32 B
  const ops = [
    // Entry stack: [LEAVES(2), SIBS(1), PAD(0)]
    'DEPTH', 3, 'NUMEQUALVERIFY',
    0, 'INPUTINDEX', 5, 'NUMEQUAL', 'IF', PAD_TARGETS[5], 'ELSE', PAD_TARGETS[4], 'ENDIF',
    3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    // Remaining stack: [LEAVES(1), SIBS(0)]
    'DEPTH', '1SUB', 'PICK',                               // LEAVES (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // SIBS   (bottom[1])
    ...readHeadShared(off),                                // [..., LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q1_shard from SHARED[1160..]: skip 1 + 4*u0 + Q0, read 1 + 4*u1!
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', Q0, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 5, 'NUMEQUAL', 'IF', splitBytes, 'SPLIT', 'NIP', 'ELSE', splitBytes, 'SPLIT', 'DROP', 'ENDIF',
    // 1. Merkle-first: hash LEAVES (400B) -> layer, verify MERKLE_PRUNED(rt1, 21, layer, SIBS)!
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 400, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 440, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', TREE1_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // 2. Stash alphas1_96B on altstack, precompute ybi_0..ybi_{n-1} via 5-table POW5(W25_INV) + bit-20 shift (-2^18 mod P):
    1, 'PICK', 176, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK', // alt: [alphas1_96B]
    -1, 'TOALTSTACK',
    W25_INV, 5, FN.MK_POW, 'INVOKE',                       // [..., q1_shard(5), T0..T4(4..0)]
    5, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM',
      'DUP', 20, 'RSHIFTNUM', 'TOALTSTACK',
      1048576, 'MOD', FN.POW6, 'INVOKE',
      'FROMALTSTACK', 'IF', 18, 'LSHIFTNUM', P, 'MOD', P, 'SWAP', 'SUB', 'ENDIF',
      G1_INV, 'MUL', P, 'MOD',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // drop q_rem + T0..T4
    // Pair ["", leaf384_{n-1}, ybi_{n-1}, ..., leaf384_0, ybi_0] onto MAIN stack!
    new Uint8Array(0), 4, 'PICK',
    'BEGIN',
      'SIZE', 400, 'SUB', 'SPLIT', 384, 'SPLIT', 'DROP',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    // Precompute 12 COLSK items for alphas1 (4 EFs) right above [leaf384_i, ybi_i] pairs:
    'FROMALTSTACK',
    ...[0, 1, 2, 3].flatMap((s) => [
      ...(s < 3 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 3 ? [3, 'ROLL'] : []),
    ]),
    // Stack: [..., "", leaf384_{n-1}, ybi_{n-1}, ..., leaf384_0, ybi_0, 12_p(11..0)]
    -1, 'TOALTSTACK',
    'BEGIN',
      13, 'ROLL', 13, 'ROLL',
      // u_i = ybi_i^16 (4 squarings for k1=4!)
      'DUP', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',
      FN.FOLD_T1_HOISTED, 'INVOKE',
      'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      12, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP', // drop 12_p (12) + "" sentinel (1) = 13 items!
    // 3. PACK_FP(a_final) ONCE -> verify u^127 * v_p == FINAL_EVAL(a_rev, u) for all queries!
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',
      FN.FINAL_EVAL, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      6, 'ROLL', FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

/**
 * Compile the complete 6-input single-code-blob BCH-2026 P2S verifier program.
 */
export function buildProgram(rootLanes, cfg, {compact = true, extraFrozen = [33, 34, 35, 36, 37, 38, 40, 53, 55], hotMinBytes = 12, hotMinTokens = 5, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const headDefs = buildHeadDefs(rootLanes);
  const rCode = buildRoleCode(off);
  const rT0 = buildRoleTree0(off);
  const rT1 = buildRoleTree1(off);

  // Dispatch: In 0 -> 60 (HEAD), In 1 -> 61 (CODE), In 2,3 -> 62 (T0), In 4,5 -> 63 (T1)
  const dispatch = asm(
    'INPUTINDEX', 'DUP', 1, 'GREATERTHAN', 'IF',
      1, 'RSHIFTNUM', 61, 'ADD',
    'ELSE',
      60, 'ADD',
    'ENDIF', 'INVOKE',
  );
  const pinnedIds = new Set([ROLE_HEAD, ROLE_CODE, ROLE_T0, ROLE_T1]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.PAIRK, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.SC_DEG2, FN.SC_DEG5, FN.EVAL_NEXT, FN.SQZ_Q_VERIFY, FN.P_PK,
    32, 39,
    ...extraFrozen,
  ]);
  const hotOrigIds = new Set([
    FN.MK_POW, FN.POW6, FN.EQ_POW11_EVAL, FN.PACK_FP, FN.FINAL_EVAL,
    FN.EXPAND_EQ, FN.EXPAND_POW, FN.MERKLE_PRUNED,
    FN.T0_FOLD4, FN.FOLD_T0_BASE, FN.FOLD_T1_HOISTED, FN.EVAL_FINAL_MLE,
    ROLE_HEAD, ROLE_T0, ROLE_T1,
  ]);

  let codeLen = 9500;
  let codeBlob, rawCodeLen = 0, compactStats = null;
  for (let iter = 0; iter < 5; iter++) {
    const rHead = buildRoleHead(rootLanes, cfg, codeLen, off);
    const roleDefs = [
      asm(rHead, ROLE_HEAD, 'DEFINE'),
      asm(rCode, ROLE_CODE, 'DEFINE'),
      asm(rT0, ROLE_T0, 'DEFINE'),
      asm(rT1, ROLE_T1, 'DEFINE'),
    ];
    const rawBlob = Uint8Array.from([
      ...coreDefs, ...headDefs,
      ...roleDefs.flatMap((d) => [...d]),
      ...dispatch,
    ]);
    rawCodeLen = rawBlob.length;
    if (compact) {
      compactStats = compactProgram(rawBlob, {pinnedIds, frozenOrigIds, hotOrigIds, maxOutlines: 180, minSave: 2, hotMinBytes, hotMinTokens});
      codeBlob = compactStats.bytecode;
    } else {
      codeBlob = rawBlob;
    }
    if (codeBlob.length === codeLen) break;
    codeLen = codeBlob.length;
  }

  if (codeBlob.length > maxCodeLen) {
    throw new Error(`Single CODE blob ${codeBlob.length} B > ${maxCodeLen} B standard unlocking limit!`);
  }

  const h0 = sha256(codeBlob);
  const p0 = pushPrefix(codeBlob.length);

  // Single ultra-compact P2S locking bytecode R (~70 B, shared by ALL 6 inputs!):
  const locking = asm(
    'TXINPUTCOUNT', N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', p0.length, 'SPLIT', 'SWAP', p0, 'EQUALVERIFY',
    codeBlob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h0, 'EQUALVERIFY',
    -1, 'DEFINE', -1, 'INVOKE',
  );

  if (locking.length > 201) {
    throw new Error(`P2S locking bytecode ${locking.length} B > 201 B standard limit!`);
  }
  return {locking, codeBlob, rawCodeLen, compactStats, off, h0};
}

/**
 * Compute all cross-input witness values and build the 6-input BCH-2026 spending transaction
 * (sized using patched libauth when available so BCHN OP_DEFINE costs are 100% included!).
 */
export function buildSpendTx(prog, proofBytes, pubIn, outputs, cfg) {
  const parsed = parseWhirProof(proofBytes, pubIn, cfg);
  const nfBytes = Buffer.concat(pubIn.nf.map(u64le));
  const meta = replayMeta(proofBytes, pubIn, cfg);

  const pos0 = Uint8Array.from(meta.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(meta.q1Raw.map((x) => parsed.q1Unique.indexOf(x)));

  const shared = Buffer.concat([
    parsed.rt0,
    ...parsed.alphas0.map(encodeEF),
    encodeEF(parsed.gamma1),
    ...parsed.r1Full.map(encodeEF),
    parsed.rt1,
    ...meta.rZc.map(encodeEF),
    ...meta.rPrime.map(encodeEF),
    encodeEF(meta.alphaAir),
    encodeEF(meta.gammaCol),
    encodeEF(meta.betaSh),
    encodeEF(meta.eta),
    meta.stQ0,
    meta.stQ1,
    Uint8Array.of(parsed.q0Unique.length),
    ...parsed.q0Unique.map(u32le),
    pos0,
    Uint8Array.of(parsed.q1Unique.length),
    ...parsed.q1Unique.map(u32le),
    pos1,
  ]);

  const aux72 = Buffer.concat([
    encodeEF(meta.fFinV),
    encodeEF(meta.airV),
    encodeEF(meta.w0V),
  ]);

  const p0 = parsed.t0Partial(0, Q0_SPLIT);
  const p1 = parsed.t0Partial(Q0_SPLIT, parsed.q0Unique.length);
  const pvpw0 = Buffer.concat([p0.pvBytes, p0.pwBytes]);
  const pvpw1 = Buffer.concat([p1.pvBytes, p1.pwBytes]);

  // Shard Tree 0 (11 + rem) and Tree 1 (8 + rem) pruned multiproofs
  const all0 = parsed.t0Leaves.map((l) => [l.idx, l.hash]);
  const s0a = shardPrunedMultiproof(TREE0_H, all0, parsed.sib0, parsed.q0Unique.slice(0, Q0_SPLIT));
  const s0b = shardPrunedMultiproof(TREE0_H, all0, parsed.sib0, parsed.q0Unique.slice(Q0_SPLIT));
  const l0a = Buffer.concat(parsed.t0Leaves.slice(0, Q0_SPLIT).map((l) => l.raw));
  const l0b = Buffer.concat(parsed.t0Leaves.slice(Q0_SPLIT).map((l) => l.raw));

  const all1 = parsed.t1Leaves.map((l) => [l.idx, l.hash]);
  const s1a = shardPrunedMultiproof(TREE1_H, all1, parsed.sib1, parsed.q1Unique.slice(0, Q1_SPLIT));
  const s1b = shardPrunedMultiproof(TREE1_H, all1, parsed.sib1, parsed.q1Unique.slice(Q1_SPLIT));
  const l1a = Buffer.concat(parsed.t1Leaves.slice(0, Q1_SPLIT).map((l) => l.raw));
  const l1b = Buffer.concat(parsed.t1Leaves.slice(Q1_SPLIT).map((l) => l.raw));

  const s0aBytes = Buffer.concat(s0a.subSibs);
  const s0bBytes = Buffer.concat(s0b.subSibs);
  const s1aBytes = Buffer.concat(s1a.subSibs);
  const s1bBytes = Buffer.concat(s1b.subSibs);

  const pad2 = new Uint8Array(Math.max(0, PAD_TARGETS[2] - s0aBytes.length));
  const pad3 = new Uint8Array(Math.max(0, PAD_TARGETS[3] - s0bBytes.length));
  const pad4 = new Uint8Array(Math.max(0, PAD_TARGETS[4] - s1aBytes.length));
  const pad5 = new Uint8Array(Math.max(0, PAD_TARGETS[5] - s1bBytes.length));

  const itemsWithPad = [
    [nfBytes, parsed.proofHead, parsed.proofTail, shared], // 0: HEAD
    [prog.codeBlob, aux72],                                // 1: CODE
    [pvpw0, l0a, s0aBytes, pad2],                          // 2: TREE-0p0
    [pvpw1, l0b, s0bBytes, pad3],                          // 3: TREE-0p1
    [l1a, s1aBytes, pad4],                                 // 4: TREE-1p0
    [l1b, s1bBytes, pad5],                                 // 5: TREE-1p1
  ];
  const pads = [
    0,
    0,
    pad2.length + pushPrefix(pad2.length).length,
    pad3.length + pushPrefix(pad3.length).length,
    pad4.length + pushPrefix(pad4.length).length,
    pad5.length + pushPrefix(pad5.length).length,
  ];

  const unl = itemsWithPad.map((its) => pushes(its));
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
      outpointTransactionHash: new Uint8Array(32).fill(0x50 + i),
      outpointIndex: i,
      sequenceNumber: 0,
      unlockingBytecode: u,
    })),
    outputs,
  };
  const tx = {transaction, sourceOutputs, unl, txBytes: encodeTransaction(transaction).length};
  return {...tx, pads, items: itemsWithPad, parsed, shared};
}

function replayMeta(proofBytes, pubIn, cfg) {
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };
  const tr = new Transcript(cfg);
  tr.observe(Buffer.concat([...pubIn.root.map(u64le), ...pubIn.nf.map(u64le), ...pubIn.ctx.map(u64le)]));
  tr.observe(take(32)); // rt0
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < 10; i++) tr.squeezeEF(); // tau
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(120)); rZc.push(tr.squeezeEF()); }
  const out600 = take(600); tr.observe(out600);
  const sEval = Array.from({length: 8}, (_, i) => readEF(out600, 24 * i));
  const uEval = Array.from({length: 8}, (_, i) => readEF(out600, 192 + 24 * i));
  const snEval = Array.from({length: 8}, (_, i) => readEF(out600, 384 + 24 * i));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rPrime = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(48)); rPrime.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sh48
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (cfg.foldPow[0] > 0) tr.verifyPow(cfg.foldPow[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  tr.observe(take(32)); // rt1
  const zOod = tr.squeezeEF();
  tr.observe(take(24)); // y_ood
  if (cfg.queryPow[0] > 0) tr.verifyPow(cfg.queryPow[0], take(8));
  const stQ0 = Uint8Array.from(tr.st);
  const q0Raw = squeezeRaw(stQ0, Q0, (1 << TREE0_H) - 1);
  tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const gamma1 = tr.squeezeEF();
  const alphas1 = [];
  for (let j = 0; j < K1; j++) {
    tr.observe(take(48));
    if (cfg.foldPow[1] > 0) tr.verifyPow(cfg.foldPow[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const fpoly = take(3072); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (cfg.queryPow[1] > 0) tr.verifyPow(cfg.queryPow[1], take(8));
  const stQ1 = Uint8Array.from(tr.st);
  const q1Raw = squeezeRaw(stQ1, Q1, (1 << TREE1_H) - 1);

  let buf = Array.from({length: 128}, (_, i) => readEF(fpoly, 24 * i));
  for (let b = 0; b < M_FINAL; b++) {
    const next = [];
    for (let i = 0; i < buf.length / 2; i++) next.push(efAdd(buf[2 * i], efMul(alphaFin[b], buf[2 * i + 1])));
    buf = next;
  }
  const fFinV = buf[0];

  const r1Full = [...alphas1, ...alphaFin];
  let oodEq = [1n, 0n, 0n], cur = zOod;
  for (const a of r1Full) {
    oodEq = efMul(oodEq, efAdd(efMul(cur, a), efMul(efSub([1n, 0n, 0n], cur), efSub([1n, 0n, 0n], a))));
    cur = efSq(cur);
  }
  const oodW = efMul(gamma1, oodEq);

  let pV = [1n, 0n, 0n], sV = [0n, 0n, 0n];
  for (let k = 0; k < 10; k++) {
    const x = rZc[k], y = rPrime[k];
    const eq1 = efAdd(efMul(x, y), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], y)));
    const sNext = efAdd(efMul(sV, eq1), efMul(pV, efMul(efSub([1n, 0n, 0n], x), y)));
    const pNext = efMul(pV, efMul(x, efSub([1n, 0n, 0n], y)));
    sV = sNext; pV = pNext;
  }
  const eq10 = evalEqJS([rZc[10]], [rPrime[10]]);
  const nextV = efMul(efAdd(sV, pV), eq10);
  const airV = evalAirJS(rZc.slice(0, 10), sEval, uEval, snEval, pubIn.root, pubIn.nf, alphaAir);
  const zFull = [...alphas0, ...r1Full];
  const w0V = evalW0JS(zFull, rZc, rPrime, gammaCol, betaSh, eta);

  return {rZc, rPrime, alphaAir, gammaCol, betaSh, eta, zOod, stQ0, stQ1, q0Raw, q1Raw, fFinV, oodW, nextV, airV, w0V};
}

function squeezeRaw(st, count, mask) {
  const raw = [];
  let blk = 0;
  while (raw.length < count) {
    const h = sha256(st, Uint8Array.of(2, blk++));
    for (let j = 0; j < 8 && raw.length < count; j++) {
      raw.push(new DataView(h.buffer, h.byteOffset + 4 * j, 4).getUint32(0, true) & mask);
    }
  }
  return raw;
}

function evalEqJS(a, b) {
  return a.reduce((ac, x, i) => efMul(ac, efAdd(efMul(x, b[i]), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], b[i])))), [1n, 0n, 0n]);
}

function evalAirJS(r, s, u, sn, root, nf, alpha) {
  let eq5 = [[1n, 0n, 0n]];
  for (let b = 0; b < 5; b++) eq5 = [...eq5.map((v) => efMul(v, efSub([1n, 0n, 0n], r[b]))), ...eq5.map((v) => efMul(v, r[b]))];
  const L = eq5[0], C = eq5[31];
  let F = [0n, 0n, 0n], Pt = [0n, 0n, 0n];
  for (const i of [1, 2, 3, 4, 27, 28, 29, 30]) F = efAdd(F, eq5[i]);
  for (let i = 5; i <= 26; i++) Pt = efAdd(Pt, eq5[i]);
  let z = [1n, 0n, 0n], ls = [1n, 0n, 0n];
  for (let i = 5; i < 10; i++) { z = efMul(z, efSub([1n, 0n, 0n], r[i])); ls = efMul(ls, r[i]); }
  const isFirst = efMul(L, z), isLast = efMul(C, ls), cNotLast = efMul(C, efSub([1n, 0n, 0n], ls)), cZ = efMul(C, z);
  const rc = Array.from({length: 8}, () => [0n, 0n, 0n]);
  for (let ri = 0; ri < 4; ri++) {
    for (let i = 0; i < 8; i++) {
      rc[i] = efAdd(rc[i], efAdd(efScale(eq5[1 + ri], RC_INIT[ri][i]), efScale(eq5[27 + ri], RC_FINAL[ri][i])));
    }
  }
  for (let ri = 0; ri < 22; ri++) rc[0] = efAdd(rc[0], efScale(eq5[5 + ri], RC_INT[ri]));
  const x = s.map((si, i) => efAdd(si, rc[i]));
  const u2x = u.map((ui, i) => efMul(efSq(ui), x[i]));
  let acc = [0n, 0n, 0n];
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };
  const sig0 = efAdd(F, Pt);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? sig0 : F, efSub(u[i], efMul(efSq(x[i]), x[i]))));
  const tm = efAdd(Pt, L), th = efAdd(tm, C);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? L : i <= 4 ? tm : th, u[i]));
  const omc = efSub([1n, 0n, 0n], C);
  let ptSum = u2x[0];
  for (let i = 1; i < 8; i++) ptSum = efAdd(ptSum, s[i]);
  for (let j = 0; j < 8; j++) {
    let meF = [0n, 0n, 0n], meL = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      meF = efAdd(meF, efScale(u2x[i], m));
      meL = efAdd(meL, efScale(s[i], m));
    }
    const miJ = efAdd(efScale(j === 0 ? u2x[0] : s[j], MATRIX_DIAG_8[j]), ptSum);
    const rhs = efAdd(efMul(F, meF), efAdd(efMul(Pt, miJ), efMul(L, meL)));
    push(efSub(efMul(omc, sn[j]), rhs));
  }
  for (let j = 0; j < 8; j++) {
    const wj = j < 4 ? efAdd(s[j], efMul(u[4], efSub(u[j], s[j]))) : efAdd(u[j - 4], efMul(u[4], efSub(s[j - 4], u[j - 4])));
    push(efMul(cNotLast, efSub(sn[j], wj)));
  }
  push(efMul(efMul(C, u[4]), efSub(u[4], [1n, 0n, 0n])));
  push(efMul(cZ, u[4]));
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSub(s[4 + k], [IV_NF[k], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(cZ, efSub(s[j], [nf[j], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(isLast, efSub(s[j], [root[j], 0n, 0n])));
  for (let i = 0; i < 5; i++) push(efMul(isLast, u[i]));
  return acc;
}

function evalW0JS(z, rv, rpv, gm, bt, et) {
  let cwg = [1n, 0n, 0n], gp = gm;
  for (let b = 0; b < 4; b++) { cwg = efMul(cwg, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(gp, z[12 + b]))); gp = efSq(gp); }
  let cwb = efSub([1n, 0n, 0n], z[15]), bp = bt;
  for (let b = 0; b < 3; b++) { cwb = efMul(cwb, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(bp, z[12 + b]))); bp = efSq(bp); }
  const wit = efMul(efSub([1n, 0n, 0n], z[0]), efAdd(efMul(evalEqJS(rv, z.slice(1, 12)), cwg), efMul(et, efMul(evalEqJS(rpv, z.slice(1, 12)), cwb))));
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) eq6 = [...eq6.map((v) => efMul(v, efSub([1n, 0n, 0n], z[5 + b]))), ...eq6.map((v) => efMul(v, z[5 + b]))];
  const et2 = efSq(et), et3 = efMul(et2, et), et4 = efMul(et3, et), et5 = efMul(et4, et);
  let zcA = efMul(eq6[0], efAdd(efScale(et2, 2048n), et3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { let pw = rv[i]; for (let d = 1; d <= 5; d++) { zcA = efAdd(zcA, efMul(eq6[k++], efAdd(efScale(et2, 1024n), efMul(et3, pw)))); pw = efMul(pw, rv[i]); } }
  let shA = efMul(eq6[0], efAdd(efScale(et4, 2048n), et5));
  k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, rpv[i])))); shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, efSq(rpv[i]))))); }
  const lane = efAdd(efMul(efSub([1n, 0n, 0n], z[12]), efSub([1n, 0n, 0n], z[13])), efAdd(efMul([0n, 1n, 0n], efMul(z[12], efSub([1n, 0n, 0n], z[13]))), efMul([0n, 0n, 1n], efMul(efSub([1n, 0n, 0n], z[12]), z[13]))));
  let mp = efAdd(efMul(efSub([1n, 0n, 0n], z[11]), zcA), efMul(z[11], shA));
  for (const zi of [1, 2, 3, 4, 14, 15]) mp = efMul(mp, efSub([1n, 0n, 0n], z[zi]));
  mp = efMul(mp, efMul(z[0], lane));
  return efAdd(wit, mp);
}
