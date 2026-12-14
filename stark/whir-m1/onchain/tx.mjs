// Complete End-to-End 1-Transaction BCH-2026 CashVM Verifier for WHIR-M1 (130.64-bit Johnson soundness).
//
// 6-Input Single-Transaction, Single-Code-Blob P2S Covenant (every input locked by identical ~71 B P2S locking bytecode R):
//   In 0 (HEAD):     Statement NF + CTX introspection + Transcript + all 10 PoWs + Deg-5 Zerocheck + Deg-2 Shift SC
//                    + WHIR R0/R1/Final sumchecks + SHARED state + O(1) SQZ_Q_VERIFY(Q0, Q1) + terminal verification
//   In 1 (CODE):     Single compacted CODE blob (~8.5-9.5 KB) + verifies AUX72 = F_FIN_V || AIR_V || W0_V
//                    (EVAL_FINAL_MLE + all 51 Poseidon2 M1 AIR constraints + EVAL_W0 analytic weight & Libra masks)
//   In 2 (TREE-0p0): Tree 0 left shard (12q pruned SHA-256 Merkle + Base-Field iFFT32 fold + inline EQ_POW10 -> PV0||PW0)
//   In 3 (TREE-0p1): Tree 0 right shard (11q pruned SHA-256 Merkle + Base-Field iFFT32 fold + inline EQ_POW10 -> PV1||PW1)
//   In 4 (TREE-1p0): Tree 1 left shard (8q pruned SHA-256 Merkle + k1=3 PAIRK fold * u^127 == FINAL_EVAL(a_rev, u=ybi^8))
//   In 5 (TREE-1p1): Tree 1 right shard (8q pruned SHA-256 Merkle + k1=3 PAIRK fold * u^127 == FINAL_EVAL(a_rev, u=ybi^8))
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHL, INV_32, W24_INV, W23_INV, G1_INV,
} from './lib/kernels.mjs';
import {buildHeadDefs, RC_INIT, RC_FINAL, RC_INT, MATRIX_DIAG_8, M4, IV_NF} from './lib/head_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u64le, u32le, encodeEF, efAdd, efMul, efSub, efSq, efScale, readEF,
  parseWhirProof, shardPrunedMultiproof, Transcript,
} from './lib/js_ref.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';

const B0 = Uint8Array.of(0);
const INIT_ST = sha256(Buffer.from('whir-m1-v1'));
export const N_INPUTS = 6;

const ROLE_HEAD = 60;
const ROLE_CODE = 61;
const ROLE_T0 = 62;
const ROLE_T1 = 63;

function headOffsets(foldPow, queryPow) {
  const pheadLen = 32 + 24 + 1200 + 600 + 24 + 480 + 48 + 5 * (48 + (foldPow[0] > 0 ? 8 : 0)) + 32 + 24 + (queryPow[0] > 0 ? 8 : 0);
  const ptailLen = 3 * (48 + (foldPow[1] > 0 ? 8 : 0)) + 3072 + 7 * 48 + (queryPow[1] > 0 ? 8 : 0);
  const nfOff = 1;
  const phHdr = pushPrefix(pheadLen);
  const phOff = 33 + phHdr.length;
  const ptHdr = pushPrefix(ptailLen);
  const ptOff = phOff + pheadLen + ptHdr.length;
  const shStart = ptOff + ptailLen;
  const fpOffInTail = 3 * (48 + (foldPow[1] > 0 ? 8 : 0));
  const outerOffInHead = 32 + 24 + 1200; // 1256 (s:192, u:192, sn:192, v_g_zc:24)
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

// Role 60 (HEAD): verifies NF, CTX, transcript, 10 PoWs, ZC/SH/R0/R1/Fin sumchecks, SHARED, SQZ_Q_VERIFY(Q0,Q1), terminal check
function buildRoleHead(rootLanes, cfg, codeLen, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootLanes.map(u64le));
  const ops = [];

  // Unlocking stack on entry: [NF, PHEAD, PTAIL, SHARED]
  ops.push('DEPTH', 4, 'NUMEQUALVERIFY');
  ops.push(
    3, 'PICK', 'SIZE', 32, 'NUMEQUALVERIFY',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.ptailLen, 'NUMEQUALVERIFY',
  );

  // Compute CTXB from real outputs + absorb ROOT || NF || CTXB || rt0 || h_zc
  ops.push(
    {raw: ctxCode()},
    INIT_ST, ROOT_BYTES, 'CAT', 5, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    3, 'ROLL', 32, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), 10,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                         // alt: [alpha_airB, tau_240B]
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau, rho_zcB]
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    10, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG5, 'INVOKE',
    5, 'ROLL', 600, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    // Check Zerocheck terminal against AIR_V = In 1 AUX72[24..48]!
    'FROMALTSTACK', 'FROMALTSTACK',
    5, 'PICK', FN.EVAL_EQ10, 'INVOKE',
    ...readSecondPush(1, codeLen, 72), 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    3, 'ROLL', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  // Outer Shift Sumcheck (10 rounds deg 2)
  ops.push(
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, rho_shB]
    0, 0, 0, 6, 'PICK', 384, 'SPLIT', 'NIP', 192, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN.UNP_EF, 'INVOKE',
    'BEGIN',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.MULE, 'INVOKE',
      6, 'ROLL', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      3, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    0, 10, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 48, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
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
    0, 0, 0, 8, 'PICK', 384, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    FN.UNP_EF, 'INVOKE',
    'BEGIN',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.MULE, 'INVOKE',
      6, 'ROLL', 'SIZE', 24, 'SUB', 'SPLIT',
      'SWAP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK', 3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      3, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', FN.UNP_EF, 'INVOKE',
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

  // WHIR Round 0 (5 rounds + PoW)
  ops.push(
    th(foldPow[0]), 5,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 32, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [..., z_oodB]
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',
    ...(queryPow[0] > 0 ? ['SWAP', 8, 'SPLIT', 'ROT', 'ROT', th(queryPow[0]), FN.CHK_POW, 'INVOKE'] : []),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'DUP', Uint8Array.of(2, 2), 'CAT', 'SHA256',
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_air, beta, gamma_col, eta, z_ood, gamma1]
    // Add gamma1 * y_ood + PV0 (In 2 push0[0..24]) + PV1 (In 3 push0[0..24])
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    ...readPush48(2), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...readPush48(3), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.ADDE, 'INVOKE',
  );

  // WHIR Round 1 (3 rounds + PoW) + Final Poly + Final 7-round Sumcheck
  ops.push(
    th(foldPow[1]), 3,
    13, 'ROLL',
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 3072, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
    'ROT', 'DROP',
    0, 7, 3, 'ROLL', 3, 'ROLL',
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

  // Verify SHARED[0..1088] prefix + SQZ_Q_VERIFY(Q0, Q1) on SHARED[1088..]!
  // Stack: [NF(13), SHARED(12), rt0(11), r_zc(10), r_prime(9), alphas0(8), rt1(7), st_q0(6), alphas1(5), cl_end(4..2), af(1), st_q1(0)]
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // Top 6: [gamma1(5), z_ood(4), eta(3), gamma_col(2), beta_sh(1), alpha_air(0)]
    // 17=rt0, 14=alphas0, 5=gamma1, 11=alphas1, 7=af, 13=rt1, 16=r_zc, 15=r_prime, 0=alpha_air, 2=gamma_col, 1=beta_sh, 3=eta, 12=st_q0, 6=st_q1, 18=SHARED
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
    7, 'PICK', 'CAT',                                      // exact 1088 B prefix!
    19, 'PICK', 1088, 'SPLIT',                             // [..., prefix, sh_pref, sh_q_tail]
    'TOALTSTACK', 'EQUALVERIFY',                           // alt: [sh_q_tail]
    // Verify Q0 & Q1 from st_q0 (depth 12) & st_q1 (depth 6) against sh_q_tail!
    'FROMALTSTACK',                                        // sh_q_tail = u8(u0)||q0(4u0)||pos0(23)||u8(u1)||q1(4u1)||pos1(16)
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', // [..., q0_blob, rem1]
    23, 'SPLIT', 'TOALTSTACK',                             // [..., q0_blob, pos0_23B] | alt: [rem2]
    14, 'PICK', 23, 1 << 19, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
    'FROMALTSTACK',                                        // rem2 = u8(u1)||q1(4u1)||pos1(16)
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', // [..., q1_blob, rem3]
    16, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',           // exact end of SHARED! [..., q1_blob, pos1_16B]
    8, 'PICK', 16, 1 << 20, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
  );

  // Terminal WHIR check:
  //   cl_end == (W0_V + gamma1*EVAL_EQ_POW10_EF(z_ood, r1_full) + PW0 + PW1) * F_FIN_V
  // Depths right now: 0=alpha_air, 1=beta_sh, 2=gamma_col, 3=eta, 4=z_ood, 5=gamma1, 6=st_q1, 7=af, 8..10=cl_end, ..., 18=SHARED
  ops.push(
    4, 'PICK', FN.UNP_EF, 'INVOKE',
    21, 'PICK', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',
    FN.EVAL_EQ_POW10_EF, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // ood_w(3)
    ...readPush48(2), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + PW0
    ...readPush48(3), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + PW1
    ...readSecondPush(1, codeLen, 72),                     // AUX72 = F_FIN_V(24) || AIR_V(24) || W0_V(24)
    'DUP', 48, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',        // [..., sum(3), AUX72, W0_V(3)]
    3, 'ROLL', 'TOALTSTACK',                               // alt: [AUX72]
    FN.ADDE, 'INVOKE',                                     // + W0_V
    'FROMALTSTACK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', // * F_FIN_V
    FN.PK_EF, 'INVOKE',
    11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

// Role 61 (CODE): verifies AUX72 = F_FIN_V(24) || AIR_V(24) || W0_V(24)
function buildRoleCode(off) {
  const ops = [
    'DEPTH', 2, 'SUB', 'PICK', 'SIZE', 72, 'NUMEQUALVERIFY', // AUX72 (bottom[1])
    ...readHeadShared(off),                                // [..., AUX72(1), SHARED(0)]
    // 1. Check F_FIN_V (AUX72[0..24]) == EVAL_FINAL_MLE(finalPoly, alpha_fin):
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    1, 'PICK', 248, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN.EVAL_FINAL_MLE, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 2. Check AIR_V (AUX72[24..48]) == EVAL_AIR(r_zc, s, u, sn, NF, alpha_air):
    'DUP', 448, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',      // r_zc
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    192, 'SPLIT', 192, 'SPLIT', 192, 'SPLIT', 'DROP',      // s, u, sn
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', // NF
    5, 'PICK', 928, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // alpha_air(3)
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 3. Check W0_V (AUX72[48..72]) == EVAL_W0(z_full, r_zc, r_prime, gamma_col, beta_sh, eta):
    'DUP', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    1, 'PICK', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP', 'CAT', // z_full
    1, 'PICK', 448, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',  // r_zc
    2, 'PICK', 688, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',  // r_prime
    3, 'PICK', 952, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // gamma_col
    4, 'PICK', 976, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // beta_sh
    5, 'PICK', 1000, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',  // eta
    FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 48, 'SPLIT', 'NIP', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 62 (TREE-0p0 / TREE-0p1): shared by In 2 (left 12q) and In 3 (right u0-12q)!
// Merkle-first + ONE shared MK_POW(W24_INV, 6) for BOTH ybi (T0..T4) & z=W19^idx (T1..T5!) + direct Horner PV & PW!
function buildRoleTree0(off) {
  const ops = [
    'DEPTH', '1SUB', 'PICK', 'SIZE', 48, 'NUMEQUALVERIFY', // PVPW_48B (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // LEAVES   (bottom[1])
    'DEPTH', 3, 'SUB', 'PICK',                             // SIBS     (bottom[2])
    ...readHeadShared(off),                                // [..., PVPW(3), LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q0_shard from SHARED[1088..]:
    'DUP', 1088, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 3, 'NUMEQUAL', 'IF', 48, 'SPLIT', 'NIP', 'ELSE', 48, 'SPLIT', 'DROP', 'ENDIF',
    // 1. Merkle-first: hash LEAVES -> layer, verify MERKLE_PRUNED(rt0, 19, layer, SIBS)!
    // Stack: [..., PVPW(4), LEAVES(3), SIBS(2), SHARED(1), q0_shard(0)]
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 272, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                // all leaves consumed
    2, 'PICK', 32, 'SPLIT', 'DROP', 19, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // Stack: [..., PVPW(4), LEAVES(3), SIBS(2), SHARED(1), q0_shard(0)] | alt: [] (EMPTY!)
    // 2. Compute gpB (gamma1^2 or gamma1^14) and G0..G2 = COLSK(gamma1):
    1, 'PICK', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
    'INPUTINDEX', 3, 'NUMEQUAL', 'IF',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE',
    'ENDIF',
    FN.PK_EF, 'INVOKE',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.COLSK, 'INVOKE',
    // Stack: [..., PVPW(8), LEAVES(7), SIBS(6), SHARED(5), q0_shard(4), gpB(3), G0(2), G1(1), G2(0)]
    // 3. ONE shared MK_POW(W24_INV, 6) -> [T0..T5]:
    //    - First precompute z_i = W19^{idx} = W24_INV^{16 * (2*((2^19-idx)%2^19))} using T1..T5!
    //    - Then DROP T5 and precompute ybi_i = W24_INV^{idx} using T0..T4!
    W24_INV, 6, FN.MK_POW, 'INVOKE',                       // [..., q0_shard(10), gpB(9), G(8..6), T0(5)..T5(0)]
    -1, 'TOALTSTACK',                                      // alt: [-1]
    10, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 524288, 'SWAP', 'SUB', 524288, 'MOD', 1, 'LSHIFTNUM',
      FN.POW5, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',                                               // drop q_rem="" AND drop T5! Now T0..T4 are at 4..0!
    -1, 'TOALTSTACK',                                      // alt: [-1, z_0..z_{n-1}, -1]
    9, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW5, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // alt: [-1, z_0..z_{n-1}, -1, ybi_0..ybi_{n-1}]
    // Stash G0, G1, G2, alphas0_120B temporarily while splitting LEAVES -> ["", leaf256_0..leaf256_{n-1}]:
    2, 'PICK', 'TOALTSTACK', 1, 'PICK', 'TOALTSTACK', 'DUP', 'TOALTSTACK',
    5, 'PICK', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP', 'TOALTSTACK',
    new Uint8Array(0), 8, 'PICK',
    'BEGIN',
      272, 'SPLIT', 'SWAP', 256, 'SPLIT', 'DROP', 'SWAP',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'ROT', 3, 'ROLL',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
    // 4. Loop 1 backwards (n-1 down to 0): FOLD_T0_BASE + direct 17B-slot Horner pv_pk (hoisted INV_32!)
    0, 'TOALTSTACK',                                       // alt: [-1, z_0..z_{n-1}, -1, ybi_0..ybi_{n-1}, pv_pk=0]
    'BEGIN',
      16, 'ROLL',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // ybi_i
      FN.FOLD_T0_BASE, 'INVOKE',
      16, 'PICK', 16, 'PICK', 16, 'PICK', 'FROMALTSTACK',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      16, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP',                // pv_pk (drop -1) | alt: [-1, z_0..z_{n-1}]
    FN.UNPK_SK, 'INVOKE', INV_32, FN.MULF, 'INVOKE',
    6, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', // pvB on MAIN stack!
    // Stack: [..., PVPW(9), LEAVES(8), SIBS(7), SHARED(6), q0_shard(5), gpB(4), G0(3), G1(2), G2(1), pvB(0)]
    // 5. Loop 2 backwards (n-1 down to 0): EQ_POW10_EVAL + direct 17B-slot Horner pw_pk (using precomputed z_i!)
    6, 'PICK', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP', FN.EQ_POW10_PRECOMP, 'INVOKE',
    // Stack: [..., gpB(28), G0(27), G1(26), G2(25), pvB(24), C0..C3(23..0)] | alt: [-1, z_0..z_{n-1}]
    0, 'TOALTSTACK',                                       // alt: [-1, z_0..z_{n-1}, pw_pk=0]
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // z_i
      FN.EQ_POW10_EVAL, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',    // eq_pk (depth of G0 is 28!)
      28, 'PICK', 28, 'PICK', 28, 'PICK', 'FROMALTSTACK',
      FN.MUL_COL17_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN',
      'ROT', 'ROT', 'TOALTSTACK', 'TOALTSTACK',
    'UNTIL',
    ...Array.from({length: 12}, () => '2DROP'),            // drop C0..C3 (24 items) -> [..., gpB(4), G(3..1), pvB(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP',                // pw_pk (drop -1 sentinel)
    FN.UNPK_SK, 'INVOKE',
    7, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', // pwB (gpB at 5+2=7!)
    'CAT',                                                 // pvB || pwB (PVPW at depth 9!)
    9, 'PICK', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 63 (TREE-1p0 / TREE-1p1): shared by In 4 (left 8q) and In 5 (right u1-8q)!
// Merkle-first + zero-squaring POW5 + altstack (v2, v1, v0, u) eliminates uvs pack/unpack!
function buildRoleTree1(off) {
  const ops = [
    'DEPTH', '1SUB', 'PICK',                               // LEAVES (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // SIBS   (bottom[1])
    ...readHeadShared(off),                                // [..., LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q1_shard from SHARED[1088..]: skip 1 + 4*u0 + 23, read 1 + 4*u1!
    'DUP', 1088, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 23, 'ADD', 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 5, 'NUMEQUAL', 'IF', 32, 'SPLIT', 'NIP', 'ELSE', 32, 'SPLIT', 'DROP', 'ENDIF',
    // 1. Merkle-first: hash LEAVES -> layer, verify MERKLE_PRUNED(rt1, 20, layer, SIBS)!
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 208, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 416, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', 20, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // Stack: [..., LEAVES(3), SIBS(2), SHARED(1), q1_shard(0)] | alt: [] (EMPTY!)
    // 2. Stash alphas1_72B on altstack, then precompute ybi_0..ybi_{n-1} onto altstack via POW5(W23_INV):
    1, 'PICK', 176, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', 'TOALTSTACK', // alt: [alphas1_72B]
    -1, 'TOALTSTACK',                                      // alt: [alphas1_72B, -1]
    W23_INV, 5, FN.MK_POW, 'INVOKE',                       // [..., LEAVES(8), SIBS(7), SHARED(6), q1_shard(5), T0..T4(4..0)]
    5, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW5, 'INVOKE', G1_INV, 'MUL', P, 'MOD',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // alt: [alphas1_72B, -1, ybi_0..ybi_{n-1}]
    // Pair ["", leaf192_{n-1}, ybi_{n-1}, ..., leaf192_0, ybi_0] onto MAIN stack!
    new Uint8Array(0), 4, 'PICK',                          // [..., LEAVES, SIBS, SHARED, q1_shard, "", L_rem]
    'BEGIN',
      'SIZE', 208, 'SUB', 'SPLIT', 192, 'SPLIT', 'DROP',   // [..., L', leaf192_i]
      'FROMALTSTACK',                                      // [..., L', leaf192_i, ybi_i]
      'ROT', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                        // drop L'="", drop -1 -> alt: [alphas1_72B]
    // Precompute 9 COLSK items for alphas1 right above [leaf192_i, ybi_i] pairs:
    'FROMALTSTACK',
    ...[0, 1, 2].flatMap((s) => [
      ...(s < 2 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 2 ? [3, 'ROLL'] : []),
    ]),
    // Stack: [..., "", leaf192_{n-1}, ybi_{n-1}, ..., leaf192_0, ybi_0, 9_p(8..0)] | alt: [] (EMPTY!)
    -1, 'TOALTSTACK',                                      // alt: [-1]
    'BEGIN',
      10, 'ROLL', 10, 'ROLL',                              // [..., 9_p, leaf192_i, ybi_i]
      'DUP', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK', // alt: [..., u_i]
      FN.FOLD_T1_HOISTED, 'INVOKE',                        // [..., 9_p, v0, v1, v2]
      'FROMALTSTACK',                                      // [..., 9_p, v0, v1, v2, u_i]
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK', // alt: [..., v2, v1, v0, u_i]
      9, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP',           // drop 9_p (9) + "" sentinel (1) = 10 items!
    // 3. PACK_FP(a_final) ONCE -> [a_127_pk..a_0_pk], then verify u^127 * v_p == FINAL_EVAL(a_rev, u) for all queries!
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',                                      // u
      FN.FINAL_EVAL, 'INVOKE',                             // [..., b0..b127, u^127, e0, e1, e2]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',      // [..., u^127, e0, e1, e2, v0, v1, v2]
      6, 'ROLL', FN.MULF, 'INVOKE',                        // [..., e0, e1, e2, w0, w1, w2]
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',                                // drop -1
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

/**
 * Compile the complete 6-input single-code-blob BCH-2026 P2S verifier program.
 */
export function buildProgram(rootLanes, cfg, {compact = true, extraFrozen = [], hotMinBytes = 18, hotMinTokens = 7, maxCodeLen = 9900} = {}) {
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
    FN.MULE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF,
    FN.PAIRK, FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.T0_FOLD3, FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG5, FN.EVAL_NEXT, FN.SQZ_Q_VERIFY, FN.P_PK,
    32, 39,
    ...extraFrozen,
  ]);
  const hotOrigIds = new Set([
    FN.MK_POW, FN.POW5, FN.EQ_POW10_EVAL, FN.PACK_FP, FN.FINAL_EVAL,
    FN.EXPAND_EQ, FN.EXPAND_POW,
    FN.FOLD_T0_BASE, FN.FOLD_T1_HOISTED, FN.EVAL_FINAL_MLE,
    ROLE_T0, ROLE_T1,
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

  // Single ultra-compact P2S locking bytecode R (~71 B, shared by ALL 6 inputs!):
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

  const p0 = parsed.t0Partial(0, 12);
  const p1 = parsed.t0Partial(12, parsed.q0Unique.length);
  const pvpw0 = Buffer.concat([p0.pvBytes, p0.pwBytes]);
  const pvpw1 = Buffer.concat([p1.pvBytes, p1.pwBytes]);

  // Shard Tree 0 (12 + rem) and Tree 1 (8 + rem) pruned multiproofs
  const all0 = parsed.t0Leaves.map((l) => [l.idx, l.hash]);
  const s0a = shardPrunedMultiproof(19, all0, parsed.sib0, parsed.q0Unique.slice(0, 12));
  const s0b = shardPrunedMultiproof(19, all0, parsed.sib0, parsed.q0Unique.slice(12));
  const l0a = Buffer.concat(parsed.t0Leaves.slice(0, 12).map((l) => l.raw));
  const l0b = Buffer.concat(parsed.t0Leaves.slice(12).map((l) => l.raw));

  const all1 = parsed.t1Leaves.map((l) => [l.idx, l.hash]);
  const s1a = shardPrunedMultiproof(20, all1, parsed.sib1, parsed.q1Unique.slice(0, 8));
  const s1b = shardPrunedMultiproof(20, all1, parsed.sib1, parsed.q1Unique.slice(8));
  const l1a = Buffer.concat(parsed.t1Leaves.slice(0, 8).map((l) => l.raw));
  const l1b = Buffer.concat(parsed.t1Leaves.slice(8).map((l) => l.raw));

  const baseItems = [
    [nfBytes, parsed.proofHead, parsed.proofTail, shared], // 0: HEAD
    [prog.codeBlob, aux72],                                // 1: CODE
    [pvpw0, l0a, Buffer.concat(s0a.subSibs)],              // 2: TREE-0p0
    [pvpw1, l0b, Buffer.concat(s0b.subSibs)],              // 3: TREE-0p1
    [l1a, Buffer.concat(s1a.subSibs)],                     // 4: TREE-1p0
    [l1b, Buffer.concat(s1b.subSibs)],                     // 5: TREE-1p1
  ];

  const makeTx = (itemsList) => {
    const unl = itemsList.map((its) => pushes(its));
    const sourceOutputs = unl.map((_, i) => ({
      lockingBytecode: prog.locking,
      valueSatoshis: i === 0 ? 1_000_000n : 2_000n,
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
    return {transaction, sourceOutputs, unl, txBytes: encodeTransaction(transaction).length};
  };

  // Size using stock BCHN op-cost (patched libauth when available!)
  const sizingVm = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
  const pads = new Array(N_INPUTS).fill(0);
  const itemsWithPad = baseItems.map((its) => [...its]);
  let tx = makeTx(itemsWithPad);
  for (let pass = 0; pass < 3; pass++) {
    let changed = false;
    for (let i = 0; i < N_INPUTS; i++) {
      const r = evaluate(sizingVm, null, null, {inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
      if (!r.accepted) {
        throw new Error(`Input ${i} failed on ${sizingVm} during sizing: ${r.error} (op=${r.opCost}, stackLen=${r.stackLen})`);
      }
      const curUnlock = tx.unl[i].length;
      const curBud = (41 + curUnlock) * 800;
      if (r.opCost > curBud) {
        const extra = Math.ceil((r.opCost - curBud + 1600) / 795);
        const curPadRaw = itemsWithPad[i].length > baseItems[i].length ? itemsWithPad[i][itemsWithPad[i].length - 1].length : 0;
        const newPadRaw = Math.max(1, curPadRaw + extra);
        if (itemsWithPad[i].length > baseItems[i].length) {
          itemsWithPad[i][itemsWithPad[i].length - 1] = new Uint8Array(newPadRaw);
        } else {
          if (i === 0) throw new Error(`HEAD (Input 0) exceeded budget: op=${r.opCost}, unlock=${curUnlock} B`);
          itemsWithPad[i].push(new Uint8Array(newPadRaw));
        }
        pads[i] = newPadRaw + pushPrefix(newPadRaw).length;
        changed = true;
      }
    }
    tx = makeTx(itemsWithPad);
    if (!changed) break;
  }
  return {...tx, pads, items: itemsWithPad, parsed, shared};
}

function replayMeta(proofBytes, pubIn, cfg) {
  const proof = Uint8Array.from(proofBytes);
  let pos = 0;
  const take = (n) => { const s = proof.subarray(pos, pos + n); pos += n; return s; };
  const tr = new Transcript();
  tr.observe(Buffer.concat([...pubIn.root.map(u64le), ...pubIn.nf.map(u64le), ...pubIn.ctx.map(u64le)]));
  tr.observe(take(32)); // rt0
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < 10; i++) tr.squeezeEF(); // tau
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < 10; i++) { tr.observe(take(120)); rZc.push(tr.squeezeEF()); }
  const out600 = take(600); tr.observe(out600);
  const sEval = Array.from({length: 8}, (_, i) => readEF(out600, 24 * i));
  const uEval = Array.from({length: 8}, (_, i) => readEF(out600, 192 + 24 * i));
  const snEval = Array.from({length: 8}, (_, i) => readEF(out600, 384 + 24 * i));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rPrime = [];
  for (let i = 0; i < 10; i++) { tr.observe(take(48)); rPrime.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sh48
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  const alphas0 = [];
  for (let j = 0; j < 5; j++) {
    tr.observe(take(48));
    if (cfg.foldPow[0] > 0) tr.verifyPow(cfg.foldPow[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  tr.observe(take(32)); // rt1
  const zOod = tr.squeezeEF();
  tr.observe(take(24)); // y_ood
  if (cfg.queryPow[0] > 0) tr.verifyPow(cfg.queryPow[0], take(8));
  const stQ0 = Uint8Array.from(tr.st);
  const q0Raw = squeezeRaw(stQ0, 23, (1 << 19) - 1);
  tr.squeezeQueries(23, (1 << 19) - 1);
  const gamma1 = tr.squeezeEF();
  const alphas1 = [];
  for (let j = 0; j < 3; j++) {
    tr.observe(take(48));
    if (cfg.foldPow[1] > 0) tr.verifyPow(cfg.foldPow[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const fpoly = take(3072); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < 7; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (cfg.queryPow[1] > 0) tr.verifyPow(cfg.queryPow[1], take(8));
  const stQ1 = Uint8Array.from(tr.st);
  const q1Raw = squeezeRaw(stQ1, 16, (1 << 20) - 1);

  let buf = Array.from({length: 128}, (_, i) => readEF(fpoly, 24 * i));
  for (let b = 0; b < 7; b++) {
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
  const nextV = efAdd(sV, pV);
  const airV = evalAirJS(rZc, sEval, uEval, snEval, pubIn.root, pubIn.nf, alphaAir);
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
  for (let b = 0; b < 4; b++) { cwg = efMul(cwg, efAdd(efSub([1n, 0n, 0n], z[10 + b]), efMul(gp, z[10 + b]))); gp = efSq(gp); }
  let cwb = efSub([1n, 0n, 0n], z[13]), bp = bt;
  for (let b = 0; b < 3; b++) { cwb = efMul(cwb, efAdd(efSub([1n, 0n, 0n], z[10 + b]), efMul(bp, z[10 + b]))); bp = efSq(bp); }
  const wit = efMul(efSub([1n, 0n, 0n], z[14]), efAdd(efMul(evalEqJS(rv, z.slice(0, 10)), cwg), efMul(et, efMul(evalEqJS(rpv, z.slice(0, 10)), cwb))));
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) eq6 = [...eq6.map((v) => efMul(v, efSub([1n, 0n, 0n], z[b]))), ...eq6.map((v) => efMul(v, z[b]))];
  const et2 = efSq(et), et3 = efMul(et2, et), et4 = efMul(et3, et), et5 = efMul(et4, et);
  let zcA = efMul(eq6[0], efAdd(efScale(et2, 1024n), et3));
  let k = 1;
  for (let i = 0; i < 10; i++) { let pw = rv[i]; for (let d = 1; d <= 5; d++) { zcA = efAdd(zcA, efMul(eq6[k++], efAdd(efScale(et2, 512n), efMul(et3, pw)))); pw = efMul(pw, rv[i]); } }
  let shA = efMul(eq6[0], efAdd(efScale(et4, 1024n), et5));
  k = 1;
  for (let i = 0; i < 10; i++) { shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 512n), efMul(et5, rpv[i])))); shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 512n), efMul(et5, efSq(rpv[i]))))); }
  const lane = efAdd(efMul(efSub([1n, 0n, 0n], z[10]), efSub([1n, 0n, 0n], z[11])), efAdd(efMul([0n, 1n, 0n], efMul(z[10], efSub([1n, 0n, 0n], z[11]))), efMul([0n, 0n, 1n], efMul(efSub([1n, 0n, 0n], z[10]), z[11]))));
  let mp = efAdd(efMul(efSub([1n, 0n, 0n], z[6]), zcA), efMul(z[6], shA));
  for (const zi of [7, 8, 9, 12, 13]) mp = efMul(mp, efSub([1n, 0n, 0n], z[zi]));
  mp = efMul(mp, efMul(z[14], lane));
  return efAdd(wit, mp);
}
