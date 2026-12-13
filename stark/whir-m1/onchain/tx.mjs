// Complete End-to-End 1-Transaction BCH-2026 CashVM Verifier for WHIR-M1 (130.64-bit Johnson soundness).
//
// 9-Input Single-Transaction P2S Covenant (every input locked by identical <=201 B P2S locking bytecode R):
//   In 0 (HEAD):     Statement NF + CTX introspection + Transcript + all 10 PoWs + Deg-5 Zerocheck + Deg-2 Shift SC
//                    + WHIR R0/R1/Final sumchecks + SHARED state binding + terminal verification
//   In 1 (CODE0):    CORE_DEFS + verifies F_FIN_V (EVAL_FINAL_MLE), OOD_W (EVAL_EQ_POW10_EF), NEXT_V (EVAL_NEXT)
//   In 2 (CODE1):    HEAD_DEFS + all 9 Role bodies + verifies AIR_V (51-constraint Poseidon2-Gl-8 M1 AIR)
//   In 3 (AUX_W0):   verifies W0_V (EVAL_W0 analytic weight + Libra masks)
//   In 4 (AUX_EQ):   verifies SQZ_Q_SORTED(Q0, Q1) + PW_ALL (all 23 Tree-0 EQ_POW10 shift weights)
//   In 5 (TREE-0p0): verifies Tree 0 left shard (12q pruned SHA-256 Merkle + k0=5 PAIRK base-first fold -> PV0)
//   In 6 (TREE-0p1): verifies Tree 0 right shard (11q pruned SHA-256 Merkle + k0=5 PAIRK base-first fold -> PV1)
//   In 7 (TREE-1p0): verifies Tree 1 left shard (8q pruned SHA-256 Merkle + k1=3 PAIRK fold == 128-coeff FINAL_EVAL)
//   In 8 (TREE-1p1): verifies Tree 1 right shard (8q pruned SHA-256 Merkle + k1=3 PAIRK fold == 128-coeff FINAL_EVAL)
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode, ctxOf} from './lib/ctx.mjs';
import {
  buildCoreDefs, FN, SHK, W24_INV, W23_INV, W19, W20, G1_INV, G1_8, makePow16Table,
} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {
  P, sha256, u64le, u32le, encodeEF, efAdd, efMul, efSub, efSq, efScale, readEF,
  parseWhirProof, shardPrunedMultiproof,
} from './lib/js_ref.mjs';
import {evaluate} from './lib/vm.mjs';

const B0 = Uint8Array.of(0);
const INIT_ST = sha256(Buffer.from('whir-m1-v1'));
const N_INPUTS = 9;

// Fixed push-offset constants for Input 0 (HEAD):
//   push(NF:32B) -> [0..33] (1B hdr + 32B)
//   push(PROOF_HEAD:2752B) -> [33..2788] (3B hdr + 2752B)  [for prod pows]
//   push(PROOF_TAIL:3584B) -> [2788..6375] (3B hdr + 3584B)
//   push(SHARED:var) -> [6375..]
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

// Helper: script that reads Input 0's `SHARED` blob (with checked PUSHDATA2 header!)
function readHeadShared(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    // Check PUSHDATA2 (0x4d) + 2-byte LE length == remaining bytes!
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];
}

// Helper: slice [start..start+len] from blob at top of stack (consumes blob)
const sliceTop = (start, len) => [
  ...(start > 0 ? [start, 'SPLIT', 'NIP'] : []),
  ...(len !== null ? [len, 'SPLIT', 'DROP'] : []),
];

// Helper: read 24B first push from input `inIdx` (checked 0x18 header)
const readPush24 = (inIdx) => [
  inIdx, 'INPUTBYTECODE', 1, 'SPLIT', 'SWAP', Uint8Array.of(24), 'EQUALVERIFY', 24, 'SPLIT', 'DROP',
];

// Helper: read `len`-byte 2nd push from input `inIdx` after a fixed first push of length `firstLen`
const readSecondPush = (inIdx, firstLen, len) => {
  const skip = pushPrefix(firstLen).length + firstLen;
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', skip, 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

// Build Role 0 (HEAD): verifies statement, CTX, transcript, all 10 PoWs, ZC/SH/R0/R1/Fin sumchecks, SHARED, and terminal check!
function buildRoleHead(rootLanes, cfg, code0Len, code1Len, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootLanes.map(u64le));
  const ops = [];

  // Unlocking stack on entry: [NF, PHEAD, PTAIL, SHARED] (+ optional pad if any -> require exact 4 items!)
  ops.push('DEPTH', 4, 'NUMEQUALVERIFY');
  // Check NF (32B, 4 canonical lanes < P), PHEAD len, PTAIL len
  ops.push(
    3, 'PICK', 'SIZE', 32, 'NUMEQUALVERIFY',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', off.ptailLen, 'NUMEQUALVERIFY',
  );
  // Compute CTXB (32B) from real transaction outputs via ctxCode()!
  // Reorder bottom to: [NF, PTAIL, SHARED, PHEAD, st]
  ops.push(
    {raw: ctxCode()},                                      // [NF, PHEAD, PTAIL, SHARED, CTXB]
    INIT_ST, ROOT_BYTES, 'CAT', 5, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256', // [NF, PHEAD, PTAIL, SHARED, st]
    // Pop rt0 (32B) from PHEAD (depth 3):
    3, 'ROLL', 32, 'SPLIT',                                // [NF, PTAIL, SHARED, st, rt0, PHEAD']
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [NF, PTAIL, SHARED, rt0, PHEAD', st']
    // Pop h_zc (24B) from PHEAD':
    'SWAP', 24, 'SPLIT',                                   // [NF, PTAIL, SHARED, rt0, st', h_zcB, PHEAD'']
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [NF, PTAIL, SHARED, rt0, h_zcB, PHEAD'', st'']
    // Squeeze alpha_air -> alt; tau (240B) -> alt; rho_zc -> alt
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), 10,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                         // alt: [alpha_airB, tau_240B]
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau, rho_zcB]
    // zc_claim = rho_zc * h_zc
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // [..., rt0, h_zcB, PHEAD'', st', zc_cl(3)]
    // 10-round Deg-5 Outer Zerocheck
    10, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG5, 'INVOKE',                                  // [..., rt0, h_zcB, PHEAD''', st', zc_cl(3), r_zc]
    // Pop 600B outer_evals from PHEAD''' (depth 5), observe, verify canonical!
    5, 'ROLL', 600, 'SPLIT',                               // [..., rt0, h_zcB, st', zc_cl(3), r_zc, out600B, PHEAD4]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., rt0, h_zcB, zc_cl(3), r_zc, out600B, PHEAD4, st'']
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    // Check Zerocheck terminal using AIR_V from Input 2 (CODE1, 2nd push = 24B)!
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., r_zc, out600B, PHEAD4, st'', rho_zcB, tau]  (alpha_airB stays on alt!)
    5, 'PICK', FN.EVAL_EQ10, 'INVOKE',                     // consumes tau -> eq_tau_r(3)
    ...readSecondPush(2, code1Len, 24), FN.UNP_EF, 'INVOKE', // AIR_V(3) verified by CODE1!
    FN.MULE, 'INVOKE',                                     // [..., r_zc, out600B, PHEAD4, st'', rho_zcB, (eq*air)(3)]
    3, 'ROLL', FN.UNP_EF, 'INVOKE',                        // rho_zc(3)
    8, 'PICK', 576, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',   // v_g_zc(3)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE', // [..., zc_cl(3), r_zc, out600B, PHEAD4, st'', exp_zcB]
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [NF, PTAIL, SHARED, rt0, h_zcB, r_zc, out600B, PHEAD4, st''] | alt: [alpha_airB]
  );

  // Outer Shift Sumcheck (10 rounds deg 2)
  ops.push(
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',                     // [..., out600B, h_shB, PHEAD5, st''']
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
    FN.SC_DEG2, 'INVOKE',                                  // [..., r_zc, out600B, h_shB, PHEAD6, st', sh_cl(3), r_prime]
    5, 'ROLL', 48, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., r_zc, out600B, h_shB, sh_cl(3), r_prime, sh48B, PHEAD7, st'']
    // Check Shift Sumcheck terminal directly with EVAL_NEXT(r_zc, r_prime) (fits in HEAD's spare budget!)
    // Depths: 0=st'', 1=PHEAD7, 2=sh48B, 3=r_prime, 4..6=sh_cl, 7=h_shB, 8=out600B, 9=r_zc
    9, 'PICK', 4, 'PICK', FN.EVAL_NEXT, 'INVOKE',          // next_v(3)
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',   // sigma_shift(3)
    FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',                   // consumes rho_shB! alt: [alpha_airB, beta_shB]
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',    // v_g_sh(3)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [NF, PTAIL, SHARED, rt0, h_zcB, r_zc, out600B, h_shB, r_prime, sh48B, PHEAD7, st''] | alt: [alpha_airB, beta_shB]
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
    // Stack: [NF, PTAIL, SHARED, rt0, r_zc, r_prime, PHEAD7, st, whir_cl(3)]
  );

  // WHIR Round 0 (5 rounds + PoW)
  ops.push(
    th(foldPow[0]), 5,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',                                  // [..., rt0, r_zc, r_prime, PHEAD8, st', whir_cl(3), alphas0]
    5, 'ROLL', 32, 'SPLIT',
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., r_prime, whir_cl(3), alphas0, rt1, PHEAD9, st'']
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [..., z_oodB]
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', 'CAT', 'SHA256',
    ...(queryPow[0] > 0 ? ['SWAP', 8, 'SPLIT', 'ROT', 'ROT', th(queryPow[0]), FN.CHK_POW, 'INVOKE'] : []),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                // PHEAD empty!
    // Save st_q0 (32B) on stack, advance st5 = SHA256(st_q0 || 0x02 || 0x02) (last block of Q0=23 = blk 2!), squeeze gamma1!
    'DUP', Uint8Array.of(2, 2), 'CAT', 'SHA256',           // [..., whir_cl(3), alphas0, rt1, y_oodB, st_q0, st5]
    FN.SQZ_EF, 'INVOKE',                                   // [..., whir_cl(3), alphas0, rt1, y_oodB, st_q0, st6, gamma1(3)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_air, beta, gamma_col, eta, z_ood, gamma1]
    // Add gamma1 * y_ood + PV0 (In 5) + PV1 (In 6) to whir_cl!
    // Depths: 0..2=gamma1, 3=st6, 4=st_q0, 5=y_oodB, 6=rt1, 7=alphas0, 8..10=whir_cl
    5, 'ROLL', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // consumes y_oodB!
    ...readPush24(5), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + PV0 (verified by TREE-0p0)
    ...readPush24(6), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + PV1 (verified by TREE-0p1)
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.ADDE, 'INVOKE',    // [NF, PTAIL, SHARED, rt0, r_zc, r_prime, alphas0, rt1, st_q0, st6, whir_cl'(3)]
  );

  // WHIR Round 1 (3 rounds + PoW) + Final Poly + Final 7-round Sumcheck!
  // Depth of PTAIL right now: 0..2=whir_cl, 3=st6, 4=st_q0, 5=rt1, 6=alphas0, 7=r_prime, 8=r_zc, 9=rt0, 10=SHARED, 11=PTAIL!
  ops.push(
    th(foldPow[1]), 3,
    13, 'ROLL',                                            // PTAIL (was 11, +2=13)
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',            // st6, whir_cl(3)
    FN.SC_DEG2, 'INVOKE',                                  // [..., st_q0, PTAIL1, st7, whir_cl'(3), alphas1]
    5, 'ROLL', 3072, 'SPLIT',                              // [..., st_q0, st7, whir_cl'(3), alphas1, fpoly, PTAIL2]
    6, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',                 // [..., st_q0, whir_cl'(3), alphas1, fpoly, PTAIL2, st8]
    // Drop fpoly (depth 2) — CODE0 & TREE-1 read it directly from 0 INPUTBYTECODE and HEAD just observed it!
    'ROT', 'DROP',                                         // [..., st_q0, whir_cl'(3), alphas1, PTAIL2, st8]
    // Wait: trace before `ROT DROP`: [..., a1(3), fp(2), P2(1), st8(0)] -> ROT moves fp(2) to top -> DROP drops fp!
    // Stack now: [..., st_q0(6), cl0(5), cl1(4), cl2(3), a1(2), P2(1), st8(0)]
    0, 7, 3, 'ROLL', 3, 'ROLL',                            // [..., st_q0, cl(3), a1, 0, 7, P2, st8]
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL',                       // [..., st_q0, a1, 0, 7, P2, st8, cl(3)]
    FN.SC_DEG2, 'INVOKE',                                  // [..., st_q0, alphas1, PTAIL3, st9, cl_end(3), af]
    ...(queryPow[1] > 0 ? [
      5, 'ROLL', 8, 'SPLIT',
      'SWAP', 6, 'ROLL', 'SWAP', th(queryPow[1]), FN.CHK_POW, 'INVOKE',
    ] : [
      5, 'ROLL', 5, 'ROLL',
    ]),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',                // PTAIL empty! Top is st_q1!
    // Stack now (bottom -> top):
    //   NF, SHARED, rt0, r_zc, r_prime, alphas0, rt1, st_q0, alphas1, cl_end(3), af, st_q1
    //   alt (bot -> top): [alpha_air, beta_sh, gamma_col, eta, z_ood, gamma1]
  );

  // Verify SHARED prefix (exact 1,112 bytes: rt0 || alphas0 || gamma1 || alphas1 || af || rt1 || r_zc || r_prime || alpha_air || gamma_col || beta_sh || eta || z_ood || st_q0 || st_q1)!
  // (The trailing q0_blob + q1_blob in SHARED are verified by Input 4 AUX_EQ against st_q0 & st_q1!)
  // Depths right now:
  //   0=st_q1, 1=af, 2..4=cl_end, 5=alphas1, 6=st_q0, 7=rt1, 8=alphas0, 9=r_prime, 10=r_zc, 11=rt0, 12=SHARED, 13=NF
  ops.push(
    // Pop all 6 altstack items onto stack? Pop in reverse: gamma1, z_ood, eta, gamma_col, beta_sh, alpha_air
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // Top 6: [gamma1(5), z_ood(4), eta(3), gamma_col(2), beta_sh(1), alpha_air(0)]
    // Build prefix = rt0 || alphas0 || gamma1 || alphas1 || af || rt1 || r_zc || r_prime || alpha_air || gamma_col || beta_sh || eta || z_ood || st_q0 || st_q1:
    // Depths with 6 alt items on top (+6):
    //   17=rt0, 14=alphas0, 5=gamma1, 11=alphas1, 7=af, 13=rt1, 16=r_zc, 15=r_prime, 0=alpha_air, 2=gamma_col, 1=beta_sh, 3=eta, 4=z_ood, 12=st_q0, 6=st_q1, 18=SHARED
    17, 'PICK', 15, 'PICK', 'CAT',                         // rt0 || a0 (+1)
    6, 'PICK', 'CAT',                                      // || gamma1
    12, 'PICK', 'CAT',                                     // || a1
    8, 'PICK', 'CAT',                                      // || af
    14, 'PICK', 'CAT',                                     // || rt1
    17, 'PICK', 'CAT',                                     // || r_zc
    16, 'PICK', 'CAT',                                     // || r_prime
    1, 'PICK', 'CAT',                                      // || alpha_air
    3, 'PICK', 'CAT',                                      // || gamma_col
    2, 'PICK', 'CAT',                                      // || beta_sh
    4, 'PICK', 'CAT',                                      // || eta
    5, 'PICK', 'CAT',                                      // || z_ood
    13, 'PICK', 'CAT',                                     // || st_q0
    7, 'PICK', 'CAT',                                      // || st_q1 (exact 1112 B!)
    19, 'PICK', 1112, 'SPLIT', 'DROP', 'EQUALVERIFY',
  );

  // Terminal WHIR check: cl_end == (W0_V [In 3] + gamma1*EVAL_EQ_POW10_EF(z_ood, r1_full) + PW_ALL [In 4]) * F_FIN_V [In 1 AUX0(24B)]!
  // Depths right now (with 6 alt items on top):
  //   0=alpha_air, 1=beta_sh, 2=gamma_col, 3=eta, 4=z_ood, 5=gamma1, 6=st_q1, 7=af, 8..10=cl_end, 11=alphas1, ...
  //   r1_full = SHARED[176..416] (SHARED is at depth 18!)
  ops.push(
    4, 'PICK', FN.UNP_EF, 'INVOKE',                        // z_ood(3) (+3)
    21, 'PICK', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP', // r1_full (+4)
    FN.EVAL_EQ_POW10_EF, 'INVOKE',                         // eq_ood(3) (+3)
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // ood_w = gamma1 * eq_ood (gamma1 at 5+3=8!)
    ...readPush24(3), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + W0_V (In 3)
    ...readPush24(4), FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE', // + PW_ALL (In 4)
    ...readSecondPush(1, code0Len, 24), FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', // * F_FIN_V (In 1, 24B!)
    FN.PK_EF, 'INVOKE',                                    // [exp_endB] -> cl_end at 9, 10, 11!
    11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

// Build Role 1 (CODE0): verifies F_FIN_V (24B, 2nd push) AND SQZ_Q_SORTED(Q0, Q1) match SHARED[1112..]!
function buildRoleCode0(off) {
  const ops = [
    'DEPTH', 2, 'SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // F_FIN_V (24B)
    ...readHeadShared(off),                                // [..., F_FIN_V, SHARED]
    // 1. Check SHARED[1112..] == u8(u0) || q0_blob || u8(u1) || q1_blob from st_q0 & st_q1!
    'DUP', 1048, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    23, 1 << 19, FN.SQZ_Q_SORTED, 'INVOKE', 'NIP',
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 1, 'NUM2BIN', 'SWAP', 'CAT',
    1, 'PICK', 1080, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
    16, 1 << 20, FN.SQZ_Q_SORTED, 'INVOKE', 'NIP',
    'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', 1, 'NUM2BIN', 'SWAP', 'CAT', 'CAT',
    1, 'PICK', 1112, 'SPLIT', 'NIP', 'EQUALVERIFY',
    // 2. Check F_FIN_V == EVAL_FINAL_MLE(finalPoly, af):
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    1, 'PICK', 176 + 72, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN.EVAL_FINAL_MLE, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'ROLL', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Build Role 2 (CODE1): verifies AIR_V (24B, 2nd push) == EVAL_AIR(r_zc, s, u, sn, NF, alpha_air)
function buildRoleCode1(off) {
  const ops = [
    'DEPTH', 2, 'SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // AIR_V
    ...readHeadShared(off),                                // [..., AIR_V, SHARED]
    // Read r_zc (SHARED[448..688]), s/u/sn (PHEAD[1256..1832]), NF (In0[1..33]), alpha_air (SHARED[928..952])
    'DUP', 448, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',      // r_zc
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    192, 'SPLIT', 192, 'SPLIT', 192, 'SPLIT', 'DROP',      // s, u, sn
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', // NF
    5, 'PICK', 928, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // alpha_air(3)
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'ROLL', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Build Role 3 (AUX_W0): verifies W0_V (24B, 1st push) == EVAL_W0(z_full, r_zc, r_prime, gamma_col, beta_sh, eta)
function buildRoleAuxW0(off) {
  const ops = [
    'DEPTH', '1SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // W0_V (bottom-most push)
    ...readHeadShared(off),                                // [..., W0_V, SHARED]
    // z_full = alphas0(32..152) || r1_full(176..416)
    'DUP', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    1, 'PICK', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP', 'CAT', // z_full
    1, 'PICK', 448, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',  // r_zc
    2, 'PICK', 688, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',  // r_prime
    3, 'PICK', 952, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // gamma_col
    4, 'PICK', 976, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // beta_sh
    5, 'PICK', 1000, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',  // eta
    FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'ROLL', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Build Role 4 (AUX_EQ): verifies PW_ALL == sum gamma1^(r+2)*EQ_POW10(W19^q0[r], r1_full)
// (Q0/Q1 sorting is verified by CODE0, so AUX_EQ runs purely on CORE_DEFS without loading CODE1!)
function buildRoleAuxEq(off) {
  const TBL_W19 = makePow16Table(W19);
  const ops = [
    'DEPTH', '1SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // PW_ALL
    ...readHeadShared(off),                                // [..., PW_ALL, SHARED]
    // Extract q0_blob from SHARED[1112..] (verified by CODE0!)
    'DUP', 1112, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'DROP',
    'TOALTSTACK',                                          // alt: [q0_blob]
    // Compute PW_ALL = sum_{r=0}^{u0-1} gamma1^(r+2) * EQ_POW10(W19^q0[r], r1_full)!
    // Keep [r1_full, gamma1(3), gp(3), acc(3), q0_rem]
    'DUP', 176, 'SPLIT', 'NIP', 240, 'SPLIT', 'DROP',      // r1_full
    1, 'PICK', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // gamma1(3)
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',     // gp = gamma1^2 (3)
    0, 0, 0, 'FROMALTSTACK',                               // [..., PW_ALL, SHARED, r1_full, gam(3), gp(3), acc(3), q0_rem]
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',      // [..., r1_full(10), gam(3), gp(3), acc(3), idx] | alt: [q0_rem']
      TBL_W19, 'SWAP', FN.POW_F, 'INVOKE',                 // z_r
      10, 'PICK', FN.EQ_POW10, 'INVOKE',                   // [..., r1_full, gam(3), gp(3), acc(3), eq(3)]
      // acc += gp * eq (gp at depths 8,7,6):
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',                                   // [..., r1_full, gam(3), gp(3), acc'(3)]
      // gp = gp * gamma1 (gp at 5,4,3; gam at 8,7,6):
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                     // [..., r1_full, gam(3), acc'(3), gp(3)]
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE',  // [..., r1_full, gam(3), acc'(3), gp'(3)]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                     // [..., r1_full, gam(3), gp'(3), acc'(3)]
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', FN.PK_EF, 'INVOKE',                            // [..., PW_ALL, SHARED, r1_full, gam(3), gp(3), computed_PW]
    // PW_ALL is at depth 9 (0=comp, 1..3=gp, 4..6=gam, 7=r1_full, 8=SHARED, 9=PW_ALL)!
    9, 'PICK', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Build Tree 0 shard role (isRight = false -> first 12 queries, true -> remaining u0-12 queries)
function buildRoleTree0(off, isRight) {
  const TBL_W24_INV = makePow16Table(W24_INV);
  const ops = [
    // Unlocking stack: [PV_24B, LEAVES_blob, SIBS_blob] (+ optional pad) -> read first 3 pushes from bottom!
    'DEPTH', '1SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // PV
    'DEPTH', 3, 'SUB', 'PICK',                             // LEAVES (depth-2 before PV, now depth-3!)
    'DEPTH', 5, 'SUB', 'PICK',                             // SIBS   (depth-3 before PV+LEAVES, now depth-5!)
    ...readHeadShared(off),                                // [..., PV, LEAVES, SIBS, SHARED]
    // Extract q0_slice: SHARED[1112] = u0, SHARED[1113..1113+4*u0] = q0_blob
    'DUP', 1112, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'DROP', // q0_blob
    ...(isRight ? [48, 'SPLIT', 'NIP'] : [48, 'SPLIT', 'DROP']), // q0_shard (12*4=48B or rem!)
    // Precompute pa0 + COLSK(alphas0[1..4]) ONCE from SHARED[32..152]!
    // Stack before precomp: [..., PV(4), LEAVES(3), SIBS(2), SHARED(1), q0_shard(0)]
    1, 'PICK', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'ADD', 'SWAP', // [..., pa0, a1..4_96B]
    ...[1, 2, 3, 4].flatMap((s) => [
      ...(s < 4 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 4 ? [3, 'ROLL'] : []),
    ]),
    // Now stack has: [..., PV, LEAVES, SIBS, SHARED, q0_shard, pa0, R1(3), R2(3), R3(3), R4(3)] (13 precomp items on top!)
    // Compute initial gp = gamma1^(isRight ? 14 : 2), keep gamma1(3), acc=(0,0,0), layer="", leaves_rem, q0_rem on ALT/MAIN!
    // Wait: FOLD_T0_HOISTED expects the 13 precomp items directly underneath [leaf_256B, ybi]!
    // So keep [gamma1(3), gp(3), acc(3), layer="", leaves_rem, q0_rem] on ALTSTACK? No — push them BELOW the 13 precomp items!
    // Even simpler: compute [gamma1(3), gp(3)] FIRST, BEFORE the 13 precomp items, AND keep `layer=""`, `acc=(0,0,0)`, `leaves_rem`, `q0_rem` on ALTSTACK!
    'DROP', // redo cleanly in optimal order below!
  ];
  ops.length = 0;

  ops.push(
    'DEPTH', '1SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // PV     (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // LEAVES (bottom[1])
    'DEPTH', 3, 'SUB', 'PICK',                             // SIBS   (bottom[2])
    ...readHeadShared(off),                                // [..., PV, LEAVES, SIBS, SHARED]
    // Extract rt0 (SHARED[0..32]), q0_shard, gamma1(3), gp(3), acc=(0,0,0)
    'DUP', 32, 'SPLIT', 'DROP',                            // rt0
    1, 'PICK', 1112, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'DROP',
    ...(isRight ? [48, 'SPLIT', 'NIP'] : [48, 'SPLIT', 'DROP']), // q0_shard
    // Save [layer="", q0_shard, LEAVES] on altstack (top = q0_shard? No: top = LEAVES, then q0_shard, then layer!)
    new Uint8Array(0), 'TOALTSTACK',                       // alt: [layer=""]
    'TOALTSTACK',                                          // alt: [layer, q0_shard]
    3, 'PICK', 'TOALTSTACK',                               // alt: [layer, q0_shard, LEAVES]
    // Compute gamma1(3) and gp = gamma1^(2 or 14) on stack!
    // Stack: [..., PV(4), LEAVES(3), SIBS(2), SHARED(1), rt0(0)]
    1, 'PICK', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // gamma1(3)
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',     // gamma1^2
    ...(isRight ? [
      // gamma1^14 = (gamma1^2)^7 = g2 * g4 * g8!
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',   // g4
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',   // g8
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE',                // g14!
    ] : []),
    0, 0, 0,                                               // acc(3) = (0,0,0)
    // Now push the 13 precomputed alpha0 items directly on TOP!
    // Depths: 0..2=acc, 3..5=gp, 6..8=gamma1, 9=rt0, 10=SHARED
    10, 'PICK', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'ADD', 'SWAP',
    ...[1, 2, 3, 4].flatMap((s) => [
      ...(s < 4 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 4 ? [3, 'ROLL'] : []),
    ]),
    // Stack top: [gamma1(3), gp(3), acc(3), 13_precomp] | alt (top->bot): [LEAVES_rem, q0_rem, layer]
    'BEGIN',
      // Pop LEAVES_rem (272B -> leaf272B), q0_rem (4B -> idx4B), update layer += idx4B || SHA256(leaf272B)!
      'FROMALTSTACK', 272, 'SPLIT',                        // [..., 13_p, leaf272, LEAVES'] | alt: [layer, q0_rem]
      'FROMALTSTACK', 4, 'SPLIT',                          // [..., 13_p, leaf272, LEAVES', idx4B, q0'] | alt: [layer]
      'FROMALTSTACK',                                      // [..., 13_p, leaf272, LEAVES', idx4B, q0', layer]
      2, 'PICK', 'CAT', 4, 'PICK', 'SHA256', 'CAT',        // layer' = layer || idx4B || SHA256(leaf272)
      'TOALTSTACK',                                        // alt: [layer']
      'TOALTSTACK',                                        // alt: [layer', q0']
      'ROT', 'TOALTSTACK',                                 // [..., 13_p, leaf272, idx4B] | alt: [layer', q0', LEAVES']
      // Wait: check `ROT` on [leaf272, LEAVES', idx4B]: ROT pulls leaf272!
      // Instead: `SWAP TOALTSTACK` puts LEAVES' onto altstack! Let's fix:
      'DROP',
    'UNTIL',
  );
  // Cleanly replace the loop above with exact SWAP/TOALTSTACK!
  ops.splice(ops.length - 16);
  ops.push(
    'BEGIN',
      'FROMALTSTACK', 272, 'SPLIT',                        // [..., 13_p, leaf272, LEAVES']
      'FROMALTSTACK', 4, 'SPLIT',                          // [..., 13_p, leaf272, LEAVES', idx4B, q0']
      'FROMALTSTACK',                                      // [..., 13_p, leaf272, LEAVES', idx4B, q0', layer]
      2, 'PICK', 'CAT', 4, 'PICK', 'SHA256', 'CAT',        // layer'
      'TOALTSTACK', 'TOALTSTACK',                          // [..., 13_p, leaf272, LEAVES', idx4B] | alt: [layer', q0']
      'SWAP', 'TOALTSTACK',                                // [..., 13_p, leaf272, idx4B] | alt: [layer', q0', LEAVES']
      // Compute ybi = POW_F(TBL_W24_INV, idx) and fold leaf272[0..256]!
      B0, 'CAT', 'BIN2NUM', TBL_W24_INV, 'SWAP', FN.POW_F, 'INVOKE', // [..., 13_p, leaf272, ybi]
      'SWAP', 256, 'SPLIT', 'DROP', 'SWAP',                // [..., 13_p, leaf256, ybi]
      FN.FOLD_T0_HOISTED, 'INVOKE',                        // [..., gam(3), gp(3), acc(3), 13_p, v_r(3)]
      // Update acc += gp * v_r, gp *= gamma1!
      // Depths: 0..2=v_r, 3..15=13_p, 16..18=acc, 19..21=gp, 22..24=gamma1
      21, 'PICK', 21, 'PICK', 21, 'PICK', FN.MULE, 'INVOKE', // gp * v_r (3)
      // Wait: updating acc & gp UNDER 13_p requires rolling 13_p — easier: keep acc & gp on TOP of altstack?
      // Check! If we put acc(3) and gp(3) into ONE 48B item (PK_EF(acc)||PK_EF(gp)) right on altstack,
      // OR just keep `gp_v` (24B) packed? No — rolling acc & gp is only 6 items? No, 13_p would shift!
      // EVEN BETTER: push `v_r` (24B) onto a `vs_blob` on altstack, finish all 12 folds, DROP 13_p ONCE,
      // THEN run ONE tiny 12-iteration loop to compute `sum gp * v_r`!!
      // WHOA!! ZERO DEEP ROLLS! CLEANER AND FASTER!!
      'DROP',
    'UNTIL',
  );
  // Rewrite the whole Role Tree 0 body using `vs_blob` (super clean, shallow stack!):
  ops.length = 0;
  ops.push(
    'DEPTH', '1SUB', 'PICK', 'SIZE', 24, 'NUMEQUALVERIFY', // PV     (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // LEAVES (bottom[1])
    'DEPTH', 3, 'SUB', 'PICK',                             // SIBS   (bottom[2])
    ...readHeadShared(off),                                // [..., PV(3), LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q0_shard
    'DUP', 1112, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'DROP',
    ...(isRight ? [48, 'SPLIT', 'NIP'] : [48, 'SPLIT', 'DROP']), // [..., PV, LEAVES, SIBS, SHARED, q0_shard]
    // Stash [vs="", layer="", q0_shard, LEAVES] on altstack (top = LEAVES)
    new Uint8Array(0), 'TOALTSTACK',                       // alt: [vs=""]
    new Uint8Array(0), 'TOALTSTACK',                       // alt: [vs, layer=""]
    'TOALTSTACK',                                          // alt: [vs, layer, q0_shard]
    2, 'PICK', 'TOALTSTACK',                               // alt: [vs, layer, q0_shard, LEAVES]
    // Precompute 13 alpha0 items on top of stack!
    'DUP', 32, 'SPLIT', 'NIP', 120, 'SPLIT', 'DROP',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'ADD', 'SWAP',
    ...[1, 2, 3, 4].flatMap((s) => [
      ...(s < 4 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 4 ? [3, 'ROLL'] : []),
    ]),
    // Loop over all leaves in shard!
    'BEGIN',
      'FROMALTSTACK', 272, 'SPLIT',                        // [..., 13_p, leaf272, LEAVES']
      'FROMALTSTACK', 4, 'SPLIT',                          // [..., 13_p, leaf272, LEAVES', idx4B, q0']
      'FROMALTSTACK',                                      // [..., 13_p, leaf272, LEAVES', idx4B, q0', layer]
      2, 'PICK', 'CAT', 4, 'PICK', 'SHA256', 'CAT',        // layer'
      'TOALTSTACK', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',    // [..., 13_p, leaf272, idx4B] | alt: [vs, layer', q0', LEAVES']
      B0, 'CAT', 'BIN2NUM', TBL_W24_INV, 'SWAP', FN.POW_F, 'INVOKE',
      'SWAP', 256, 'SPLIT', 'DROP', 'SWAP',
      FN.FOLD_T0_HOISTED, 'INVOKE', FN.PK_EF, 'INVOKE',    // [..., 13_p, v_rB]
      // Append v_rB to vs (4th item on altstack): pop 3, append, re-push 3!
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [..., 13_p, v_rB, L', q0', layer', vs]
      4, 'ROLL', 'CAT', 'TOALTSTACK',                      // alt: [vs']
      'TOALTSTACK', 'TOALTSTACK',                          // alt: [vs', layer', q0']
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',   // alt: [vs', layer', q0', L'] | top: done
    'UNTIL',
    // Drop 13 precomp items!
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    // Stack: [..., PV(3), LEAVES(2), SIBS(1), SHARED(0)] | alt (top->bot): [L'="", q0'="", layer, vs]
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',        // all leaves consumed
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',        // all q0_shard consumed
    // 1. Verify MERKLE_PRUNED(rt0, 19, layer, SIBS)!
    'DUP', 32, 'SPLIT', 'DROP', 19, 'FROMALTSTACK', 4, 'PICK', // [..., PV, LEAVES, SIBS, SHARED, rt0, 19, layer, SIBS]
    FN.MERKLE_PRUNED, 'INVOKE',
    // 2. Verify PV == sum gamma1^(r+2) * v_r using vs from altstack!
    'DUP', 152, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // gamma1(3)
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',     // g2
    ...(isRight ? [
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',   // g4
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',   // g8
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE',                // g14
    ] : []),
    0, 0, 0, 'FROMALTSTACK',                               // [..., PV, LEAVES, SIBS, SHARED, gam(3), gp(3), acc(3), vs_rem]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE',      // [..., gam(3), gp(3), acc(3), v_r(3)] | alt: [vs']
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE',  // gp * v_r
      FN.ADDE, 'INVOKE',                                   // [..., gam(3), gp(3), acc'(3)]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                     // [..., gam(3), acc'(3), gp(3)]
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.MULE, 'INVOKE',  // [..., gam(3), acc'(3), gp'(3)]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                     // [..., gam(3), gp'(3), acc'(3)]
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', FN.PK_EF, 'INVOKE',                            // [..., PV, LEAVES, SIBS, SHARED, gam(3), gp(3), computed_PV]
    // PV is at depth 10 (0=comp, 1..3=gp, 4..6=gam, 7=SHARED, 8=SIBS, 9=LEAVES, 10=PV)!
    10, 'PICK', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

// Build Tree 1 shard role (isRight = false -> first 8 queries, true -> remaining u1-8 queries)
function buildRoleTree1(off, isRight) {
  const TBL_W23_INV = makePow16Table(W23_INV);
  const TBL_W20 = makePow16Table(W20);
  const ops = [
    // Unlocking stack: [LEAVES_blob, SIBS_blob] (+ optional pad)
    'DEPTH', '1SUB', 'PICK',                               // LEAVES (bottom[0])
    'DEPTH', 2, 'SUB', 'PICK',                             // SIBS   (bottom[1])
    ...readHeadShared(off),                                // [..., LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q1_shard from SHARED[1112..]: skip 1 + 4*u0, read 1 + 4*u1!
    'DUP', 1112, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'NIP', // starts at u8(u1) || q1
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 4, 'MUL', 'SPLIT', 'DROP', // q1_blob
    ...(isRight ? [32, 'SPLIT', 'NIP'] : [32, 'SPLIT', 'DROP']), // q1_shard (8*4=32B or rem!)
    // Keep a copy of q1_shard for FINAL_EVAL loop!
    'DUP', 'TOALTSTACK',                                   // alt: [q1_for_fp]
    new Uint8Array(0), 'TOALTSTACK',                       // alt: [q1_for_fp, vs=""]
    new Uint8Array(0), 'TOALTSTACK',                       // alt: [q1_for_fp, vs, layer=""]
    'TOALTSTACK',                                          // alt: [q1_for_fp, vs, layer, q1_rem]
    2, 'PICK', 'TOALTSTACK',                               // alt: [q1_for_fp, vs, layer, q1_rem, LEAVES]
    // Precompute 9 COLSK items for alphas1 (SHARED[176..248])!
    'DUP', 176, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP',
    ...[0, 1, 2].flatMap((s) => [
      ...(s < 2 ? [24, 'SPLIT', 'SWAP'] : []),
      FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      ...(s < 2 ? [3, 'ROLL'] : []),
    ]),
    // Loop over all leaves in shard: hash -> layer, fold -> vs!
    'BEGIN',
      'FROMALTSTACK', 208, 'SPLIT',                        // [..., 9_p, leaf208, LEAVES']
      'FROMALTSTACK', 4, 'SPLIT',                          // [..., 9_p, leaf208, LEAVES', idx4B, q1']
      'FROMALTSTACK',                                      // [..., 9_p, leaf208, LEAVES', idx4B, q1', layer]
      2, 'PICK', 'CAT', 4, 'PICK', 'SHA256', 'CAT',        // layer'
      'TOALTSTACK', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',    // [..., 9_p, leaf208, idx4B] | alt: [q1_fp, vs, layer', q1', L']
      B0, 'CAT', 'BIN2NUM', TBL_W23_INV, 'SWAP', FN.POW_F, 'INVOKE', G1_INV, 'MUL', P, 'MOD',
      'SWAP', 192, 'SPLIT', 'DROP', 'SWAP',
      FN.FOLD_T1_HOISTED, 'INVOKE', FN.PK_EF, 'INVOKE',    // [..., 9_p, v_pB]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // L', q1', layer', vs
      4, 'ROLL', 'CAT', 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    // Drop 9 precomp items!
    '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    // 1. Verify MERKLE_PRUNED(rt1, 20, layer, SIBS)!
    'DUP', 416, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', 20, 'FROMALTSTACK', 4, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // 2. PACK_FP(finalPoly) ONCE, then verify FINAL_EVAL(z_p) == v_p for every query in shard!
    // alt (top->bot): [vs, q1_for_fp]
    0, 'INPUTBYTECODE', off.ptOff + off.fpOffInTail, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',                                  // [..., c0_pk .. c127_pk]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',           // [..., c0..c127, v_pB] | alt: [q1_fp, vs']
      'FROMALTSTACK', 'FROMALTSTACK', 4, 'SPLIT',          // [..., c0..c127, v_pB, vs', idx4B, q1_fp']
      'TOALTSTACK', 'SWAP', 'TOALTSTACK',                  // [..., c0..c127, v_pB, idx4B] | alt: [q1_fp', vs']
      B0, 'CAT', 'BIN2NUM', TBL_W20, 'SWAP', FN.POW_F, 'INVOKE', G1_8, 'MUL', P, 'MOD',
      // Stack: [..., c0..c127, v_pB, z_p] -> stash v_pB on altstack so c0..c127 is right below z_p!
      'SWAP', 'TOALTSTACK',
      FN.FINAL_EVAL, 'INVOKE', FN.PK_EF, 'INVOKE',         // [..., c0..c127, fp_evalB]
      'FROMALTSTACK', 'EQUALVERIFY',                       // == v_pB!
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

/**
 * Compile the complete 9-input BCH-2026 P2S verifier program for given `rootLanes` and `cfg`.
 */
export function buildProgram(rootLanes, cfg) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const headDefs = buildHeadDefs(rootLanes);

  // CODE0 blob: CORE_DEFS + Roles 4..8 (AUX_EQ, TREE-0p0, TREE-0p1, TREE-1p0, TREE-1p1)!
  // Inputs 4..8 NEVER load CODE1 — saving ~1.1M op-cost on every one of those 5 inputs!
  const r4 = buildRoleAuxEq(off);
  const r5 = buildRoleTree0(off, false);
  const r6 = buildRoleTree0(off, true);
  const r7 = buildRoleTree1(off, false);
  const r8 = buildRoleTree1(off, true);
  const treeRoleDefs = [r4, r5, r6, r7, r8].flatMap((body, idx) => [...asm(body, 64 + idx, 'DEFINE')]);
  const code0Blob = Uint8Array.from([...coreDefs, ...treeRoleDefs]);
  const code0Len = code0Blob.length;

  // CODE1 blob: HEAD_DEFS + Roles 0..3 (HEAD, CODE0, CODE1, AUX_W0) + dispatch!
  let code1Len = 6800;
  let code1Blob;
  for (let iter = 0; iter < 4; iter++) {
    const r0 = buildRoleHead(rootLanes, cfg, code0Len, code1Len, off);
    const r1 = buildRoleCode0(off);
    const r2 = buildRoleCode1(off);
    const r3 = buildRoleAuxW0(off);
    const headRoleDefs = [r0, r1, r2, r3].flatMap((body, idx) => [...asm(body, 60 + idx, 'DEFINE')]);
    const dispatch = asm(60, 'INPUTINDEX', 'ADD', 'INVOKE');
    code1Blob = Uint8Array.from([...headDefs, ...headRoleDefs, ...dispatch]);
    if (code1Blob.length === code1Len) break;
    code1Len = code1Blob.length;
  }

  const h0 = sha256(code0Blob);
  const h1 = sha256(code1Blob);
  const p0 = pushPrefix(code0Blob.length);
  const p1 = pushPrefix(code1Blob.length);

  // Single P2S locking bytecode R (shared by ALL 9 inputs, <= 201 B!):
  // Inputs 4..8 load ONLY CODE0 and invoke role 60+INPUTINDEX directly; Inputs 0..3 also load CODE1!
  const locking = asm(
    'TXINPUTCOUNT', N_INPUTS, 'NUMEQUALVERIFY',
    0,
    'BEGIN',
      'DUP', 'UTXOBYTECODE', 'ACTIVEBYTECODE', 'EQUALVERIFY',
      '1ADD', 'DUP', N_INPUTS, 'NUMEQUAL',
    'UNTIL', 'DROP',
    1, 'INPUTBYTECODE', p0.length, 'SPLIT', 'SWAP', p0, 'EQUALVERIFY',
    code0Blob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h0, 'EQUALVERIFY',
    90, 'DEFINE', 90, 'INVOKE',
    'INPUTINDEX', 4, 'GREATERTHANOREQUAL', 'IF',
      60, 'INPUTINDEX', 'ADD', 'INVOKE',
    'ELSE',
      2, 'INPUTBYTECODE', p1.length, 'SPLIT', 'SWAP', p1, 'EQUALVERIFY',
      code1Blob.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', h1, 'EQUALVERIFY',
      91, 'DEFINE', 91, 'INVOKE',
    'ENDIF',
  );

  if (locking.length > 201) {
    throw new Error(`P2S locking bytecode ${locking.length} B > 201 B standard limit!`);
  }
  return {locking, code0Blob, code1Blob, off, h0, h1};
}

/**
 * Compute all cross-input witness values (SHARED, AUX0, AIR_V, W0_V, PW_ALL, PV0, PV1)
 * and build the complete 9-input BCH-2026 spending transaction (with auto-sized minimal op-cost padding).
 */
export function buildSpendTx(prog, proofBytes, pubIn, outputs, cfg) {
  const parsed = parseWhirProof(proofBytes, pubIn, cfg);
  const nfBytes = Buffer.concat(pubIn.nf.map(u64le));

  // Replay transcript slightly to capture st_q0, st_q1, r_zc, r_prime, alpha_air, gamma_col, beta_sh, eta, z_ood, and cross-input EFs
  const meta = replayMeta(proofBytes, pubIn, cfg);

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
    encodeEF(meta.zOod),
    meta.stQ0,
    meta.stQ1,
    Uint8Array.of(parsed.q0Unique.length),
    ...parsed.q0Unique.map(u32le),
    Uint8Array.of(parsed.q1Unique.length),
    ...parsed.q1Unique.map(u32le),
  ]);

  const aux0 = encodeEF(meta.fFinV);
  const airVBytes = encodeEF(meta.airV);
  const w0VBytes = encodeEF(meta.w0V);

  const p0 = parsed.t0Partial(0, 12);
  const p1 = parsed.t0Partial(12, parsed.q0Unique.length);
  const pwAll = efAdd(p0.pw, p1.pw);
  const pwAllBytes = encodeEF(pwAll);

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

  // Initial unpadded input push lists (inputs 0..8)
  const baseItems = [
    [nfBytes, parsed.proofHead, parsed.proofTail, shared],         // 0: HEAD
    [prog.code0Blob, aux0],                                        // 1: CODE0
    [prog.code1Blob, airVBytes],                                   // 2: CODE1
    [w0VBytes],                                                    // 3: AUX_W0
    [pwAllBytes],                                                  // 4: AUX_EQ
    [p0.pvBytes, l0a, Buffer.concat(s0a.subSibs)],                 // 5: TREE-0p0
    [p1.pvBytes, l0b, Buffer.concat(s0b.subSibs)],                 // 6: TREE-0p1
    [l1a, Buffer.concat(s1a.subSibs)],                             // 7: TREE-1p0
    [l1b, Buffer.concat(s1b.subSibs)],                             // 8: TREE-1p1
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

  // Two-pass exact minimal op-cost padding (accounts for INPUTBYTECODE push growth + final DROP)
  const pads = new Array(N_INPUTS).fill(0);
  const itemsWithPad = baseItems.map((its) => [...its]);
  let tx = makeTx(itemsWithPad);
  for (let pass = 0; pass < 3; pass++) {
    let changed = false;
    for (let i = 0; i < N_INPUTS; i++) {
      const r = evaluate('looseStd', null, null, {inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
      if (!r.accepted) {
        throw new Error(`Input ${i} failed on looseStd during sizing: ${r.error} (op=${r.opCost}, stackLen=${r.stackLen})`);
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

// Helper: full JS replay to extract exact cross-input witness EFs for buildSpendTx
import {RC_INIT, RC_FINAL, RC_INT, MATRIX_DIAG_8, M4, IV_NF} from './lib/head_ops.mjs';
import {Transcript, fAdd, fSub, fMul, u64le as _u64} from './lib/js_ref.mjs';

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

  // Compute fFinV
  let buf = Array.from({length: 128}, (_, i) => readEF(fpoly, 24 * i));
  for (let b = 0; b < 7; b++) {
    const next = [];
    for (let i = 0; i < buf.length / 2; i++) next.push(efAdd(buf[2 * i], efMul(alphaFin[b], buf[2 * i + 1])));
    buf = next;
  }
  const fFinV = buf[0];

  // Compute oodW
  const r1Full = [...alphas1, ...alphaFin];
  let oodEq = [1n, 0n, 0n], cur = zOod;
  for (const a of r1Full) {
    oodEq = efMul(oodEq, efAdd(efMul(cur, a), efMul(efSub([1n, 0n, 0n], cur), efSub([1n, 0n, 0n], a))));
    cur = efSq(cur);
  }
  const oodW = efMul(gamma1, oodEq);

  // Compute nextV = next(rZc, rPrime)
  let pV = [1n, 0n, 0n], sV = [0n, 0n, 0n];
  for (let k = 0; k < 10; k++) {
    const x = rZc[k], y = rPrime[k];
    const eq1 = efAdd(efMul(x, y), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], y)));
    const sNext = efAdd(efMul(sV, eq1), efMul(pV, efMul(efSub([1n, 0n, 0n], x), y)));
    const pNext = efMul(pV, efMul(x, efSub([1n, 0n, 0n], y)));
    sV = sNext; pV = pNext;
  }
  const nextV = efAdd(sV, pV);

  // Compute airV
  const airV = evalAirJS(rZc, sEval, uEval, snEval, pubIn.root, pubIn.nf, alphaAir);

  // Compute w0V
  const zFull = [...alphas0, ...r1Full];
  const w0V = evalW0JS(zFull, rZc, rPrime, gammaCol, betaSh, eta);

  return {rZc, rPrime, alphaAir, gammaCol, betaSh, eta, zOod, stQ0, stQ1, fFinV, oodW, nextV, airV, w0V};
}

function evalEqJS(a, b) {
  return a.reduce((ac, x, i) => efMul(ac, efAdd(efMul(x, b[i]), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], b[i])))), [1n, 0n, 0n]);
}

function evalAirJS(r, s, u, sn, root, nf, alpha) {
  let eq5 = [[1n, 0n, 0n]];
  for (let b = 0; b < 5; b++) {
    eq5 = [...eq5.map((v) => efMul(v, efSub([1n, 0n, 0n], r[b]))), ...eq5.map((v) => efMul(v, r[b]))];
  }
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
