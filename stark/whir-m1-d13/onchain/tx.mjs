// Complete End-to-End 1-Transaction, 5-Input BCH-2026 CashVM Verifier for WHIR-M1-D13
// (1-round WHIR, Tree 0 ONLY, M0=13, LB0=12, K0=6, Q0=18, M_FINAL=7, 131.21-bit std / 129.94-bit cons, Full ZK).
//
// 5-Input Single-Transaction, Single-Code-Blob P2S Covenant (every input locked by identical ~70 B P2S locking bytecode R):
//   In 0 (HEAD):     Statement NF + CTX introspection (<2^56) + M3 domain-separated Transcript + M1 rejection-sampled SQZ_EF
//                    + 7-rd deg-8 Zerocheck + 7-rd deg-2 Shift SC + 6-rd R0 SC + 7-rd Final SC + all 7 PoWs
//                    + EVAL_FINAL_MLE(128) + SHARED state + O(1) SQZ_Q_VERIFY(Q0=18) + terminal verification
//   In 1 (CODE):     Single compacted CODE blob + verifies AUX48 = AIR_V || W0_V
//                    (109-constraint 40-S-box EVAL_AIR + M0=13 EVAL_W0)
//   In 2 (TREE-0p0): Tree 0 shard 0 (6q pruned SHA-256 Merkle h=19 + LSHIFTNUM k0=6 fold + FINAL_EVAL(128))
//   In 3 (TREE-0p1): Tree 0 shard 1 (6q pruned SHA-256 Merkle h=19 + LSHIFTNUM k0=6 fold + FINAL_EVAL(128))
//   In 4 (TREE-0p2): Tree 0 shard 2 (rem<=6q pruned SHA-256 Merkle h=19 + LSHIFTNUM k0=6 fold + FINAL_EVAL(128))
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs, HFN} from './lib/head_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u64le, u32le, encodeEF,
  parseWhirProof, shardPrunedMultiproof, domainHeader,
  LOG_ROWS, K0, Q0, TREE0_H, M_FINAL, DEG_ZC, N_COLS, N_NEXT,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 5;
export const Q0_SHARD = 6; // 6 + 6 + 6 = 18
export const SHARED_PREF_LEN = 776;

// Constant-size checked zero-pad target for IN 2..4 (TREE-0p0/1/2): SIBS.SIZE + PAD.SIZE == PAD_TARGET.
// Mathematical maximum pruned siblings for h=19, cap=0, q=6 is 98 sibs = 3,136 B.
// Setting PAD_TARGET = 3,600 B guarantees PAD in [464, 3,600] B (always 3-byte OP_PUSHDATA2 header ->
// strictly constant tx size, 0 B malleable) AND keeps exact worst-case 98-odd-sib op-cost <= 96.4%!
export const PAD_TARGET = 3600;

const ROLE_HEAD = 60;
const ROLE_CODE = 61;
const ROLE_T0 = 62;

export function headOffsets(foldPow, queryPow) {
  const outerLen = 32 + 24 + LOG_ROWS * DEG_ZC * 24 + (N_COLS + N_NEXT + 1) * 24 + 24 + LOG_ROWS * 48 + 48; // 2888
  const r0Len = K0 * (48 + (foldPow > 0 ? 8 : 0)); // 336
  const fpLen = 3072;
  const finLen = M_FINAL * 48; // 336
  const qpLen = queryPow > 0 ? 8 : 0; // 8
  const pheadLen = outerLen + r0Len + fpLen + finLen + qpLen; // 6640
  const phHdr = pushPrefix(pheadLen);
  const phOff = 33 + phHdr.length; // 36
  const shStart = phOff + pheadLen; // 6676
  const outerOffInHead = 32 + 24 + LOG_ROWS * DEG_ZC * 24; // 1400
  const fpOffInHead = outerLen + r0Len; // 3224
  return {outerLen, r0Len, pheadLen, phHdr, phOff, shStart, outerOffInHead, fpOffInHead};
}

// Read Input 0's `SHARED` blob (checked PUSHDATA2 header + exact remaining length!)
function readHeadShared(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];
}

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

// Role 60 (HEAD): verifies NF, CTX (<2^56), domain-separated transcript, 7 PoWs, 7-rd deg-8 ZC,
// 7-rd deg-2 SH, 6-rd R0 SC, 7-rd Final SC, SHARED[0..776], SQZ_Q_VERIFY(Q0=18), terminal check.
function buildRoleHead(rootLanes, cfg, codeLen, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootLanes.map(u64le));
  const INIT_ST = sha256(domainHeader(cfg));
  const ops = [];

  // Unlocking stack on entry: [NF(2), PHEAD(1), SHARED(0)]
  ops.push('DEPTH', 3, 'NUMEQUALVERIFY');
  ops.push(
    2, 'PICK', 'SIZE', 32, 'NUMEQUALVERIFY',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
  );

  // Compute CTXB (<2^56 per lane) + absorb 0x00||ROOT||NF||CTXB, rt0, h_zc
  ops.push(
    {raw: ctxCode()},
    INIT_ST, B0, 'CAT', ROOT_BYTES, 'CAT', 4, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    // Stack: [NF(3), PHEAD(2), SHARED(1), st(0)]
    2, 'ROLL', 32, 'SPLIT',                                // [NF, SHARED, st, rt0, rem]
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',                    // [NF, SHARED, rt0, rem, st']
    'SWAP', 24, 'SPLIT',                                   // [NF, SHARED, rt0, st', h_zc, rem']
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',                    // [NF(5), SHARED(4), rt0(3), h_zc(2), rem'(1), st''(0)]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), 5,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                         // alt: [alpha_airB, tau_120B]
    FN.SQZ_EF, 'INVOKE',                                   // [NF, SHARED, rt0, h_zc, rem', st, rho0, rho1, rho2]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau_120B, rho_zcB]
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // zc_claim = rho_zc * h_zc
    LOG_ROWS, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG8, 'INVOKE',
    // Stack: [NF(9), SHARED(8), rt0(7), h_zc(6), rem'(5), st'(4), zc_claim(3..1), r_zc_168B(0)]
    5, 'ROLL', 1080, 'SPLIT',                              // [NF, SHARED, rt0, h_zc, st', zc(3), r_zc, out1080, rem'']
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',                // [NF(10), SHARED(9), rt0(8), h_zc(7), zc(6..4), r_zc(3), out1080(2), rem''(1), st''(0)]
    // Check all 45 EFs in out1080 are canonical < P
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // Check Zerocheck terminal: zc_claim == EVAL_EQ(tau_120B, r_zc[0..120]) * AIR_V + rho_zc * v_g_zc
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., st'', rho_zcB(1), tau_120B(0)] | alt: [alpha_airB]
    5, 'PICK', 120, 'SPLIT', 'DROP',                       // [..., rho_zcB, tau_120B, r_zc[0..120]]
    FN.EVAL_EQ, 'INVOKE',                                  // [..., rho_zcB, eq5(3)]
    ...readSecondPush(1, codeLen, 48), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',                                     // [..., rho_zcB(3), eq5*AIR_V(2..0)]
    3, 'ROLL', FN.UNP_EF, 'INVOKE',                        // [..., eq5*AIR_V(3), rho_zc(3)]
    8, 'PICK', 1056, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',  // v_g_zc (out1080 at depth 2+6=8!)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [NF(7), SHARED(6), rt0(5), h_zc(4), r_zc(3), out1080(2), rem(1), st(0)] | alt: [alpha_airB]
  );

  // Outer Shift Sumcheck (7 rounds deg 2)
  ops.push(
    'SWAP', 24, 'SPLIT',                                   // [..., out1080, st, h_sh, rem']
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',                    // [NF(8), SHARED(7), rt0(6), h_zc(5), r_zc(4), out1080(3), h_sh(2), rem'(1), st'(0)]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, rho_shB]
    // sh_target = sum_{j=0}^{11} beta_sh^j * next_eval[j] via 17B-slot HORNER_PK (out1080[768..1056])
    3, 'PICK', 768, 'SPLIT', 'NIP', 288, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', 12,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',                               // [..., h_sh(5), rem'(4), st'(3), sh_target(2..0)]
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', // sh_claim = sh_target + rho_sh * h_sh
    0, LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    // Stack: [NF(11), SHARED(10), rt0(9), h_zc(8), r_zc(7), out1080(6), h_sh(5), rem'(4), st'(3), sh_cl(2..0)]?
    // Wait: SC_DEG2 outputs [stream'(5), st'(4), cl0(3), cl1(2), cl2(1), r_sh(0)]!
    // So: [NF(12), SHARED(11), rt0(10), h_zc(9), r_zc(8), out1080(7), h_sh(6), rem'(5), st'(4), sh_cl(3..1), r_sh(0)]
    5, 'ROLL', 48, 'SPLIT',                                // [..., h_sh, st', sh_cl(3), r_sh, sh48, rem'']
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',                // [NF(13), SHARED(12), rt0(11), h_zc(10), r_zc(9), out1080(8), h_sh(7), sh_cl(6..4), r_sh(3), sh48(2), rem''(1), st''(0)]
    // Check Shift terminal: sh_cl == EVAL_SHIFT_T(r_zc, r_sh) * sigma_shift + rho_sh * v_g_sh
    9, 'PICK', 4, 'PICK', FN.EVAL_SHIFT_T, 'INVOKE',       // [..., st''(3), T(2..0)]
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',   // sigma_shift (sh48 at 2+3=5)
    FN.MULE, 'INVOKE',                                     // [..., st''(3), T*sigma(2..0)]
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',                   // rho_sh (alt now: [alpha_airB, beta_shB])
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',    // v_g_sh (sh48 at 2+6=8)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [NF(10), SHARED(9), rt0(8), h_zc(7), r_zc(6), out1080(5), h_sh(4), r_sh(3), sh48(2), rem(1), st(0)]
  );

  // Combine outer claims into initial WHIR claim
  ops.push(
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB, etaB]
    // sigma_loc = sum_{c=0}^{31} gamma_col^c * col_eval[c] (out1080[0..768]) via 17B-slot HORNER_PK!
    5, 'PICK', 768, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', 32,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',                               // [..., sh48(5), rem(4), st(3), sigma_loc(2..0)]
    // Horner in eta: ((((v_g_sh * eta + h_sh) * eta + v_g_zc) * eta + h_zc) * eta + sigma_shift) * eta + sigma_loc
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', // [..., sigma_loc(5..3), eta(2..0)]
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',    // v_g_sh (sh48 at 2+6=8)
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',    // * eta
    13, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',    // + h_sh (h_sh at 4+9=13)
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',    // * eta
    14, 'PICK', 1056, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', // + v_g_zc (out1080 at 5+9=14)
    FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',    // * eta
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',    // + h_zc (h_zc at 7+9=16)
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',    // * eta
    11, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',  // + sigma_shift (sh48 at 2+9=11)
    FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',                  // * eta + sigma_loc -> [..., sh48(5), rem(4), st(3), wcl(2..0)]
    // Drop sh48(5), h_sh(6 after drop), out1080(6 after drop), h_zc(7 after drop):
    5, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 7, 'ROLL', 'DROP',
    // Stack: [NF(9), SHARED(8), rt0(7), r_zc(6), r_sh(5), rem(4), st(3), wcl(2..0)]
  );

  // WHIR R0 Sumcheck (K0=6 + foldPow) -> observe a_final (3072B) -> Final 7-rd SC -> Query PoW (q0_pow)
  ops.push(
    th(foldPow), K0,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    // Stack: [NF(10), SHARED(9), rt0(8), r_zc(7), r_sh(6), rem'(5), st'(4), wcl'(3..1), alphas0_144B(0)]
    5, 'ROLL', 3072, 'SPLIT',                              // [..., st', wcl'(3), alphas0, a_final, rem'']
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',                // [..., wcl'(3), alphas0, a_final, rem'', st'']
    'ROT', 'DROP',                                         // drop a_final -> [..., r_sh(7), wcl'(6..4), alphas0(3), rem''(2), st''(1)]?
    // Wait: trace after `6 ROLL 2 PICK OBS`:
    //   Before `5 ROLL`: [NF(10), SHARED(9), rt0(8), r_zc(7), r_sh(6), rem'(5), st'(4), wcl0(3), wcl1(2), wcl2(1), alphas0(0)]
    //   `5 ROLL`: brings rem' to top -> [..., r_sh(7), st'(6), wcl(5..3), alphas0(2), a_final(1), rem''(0)]
    //   `6 ROLL`: brings st' to top -> [..., r_sh(7), wcl(6..4), alphas0(3), a_final(2), rem''(1), st'(0)]
    //   `2 PICK`: pushes a_final -> `OBS` consumes st', a_final -> [..., r_sh(7), wcl(6..4), alphas0(3), a_final(2), rem''(1), st''(0)]
    //   `ROT DROP`: drops a_final -> [..., r_sh(6), wcl(5..3), alphas0(2), rem''(1), st''(0)]!
    0, M_FINAL, 3, 'ROLL', 3, 'ROLL',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    // Stack: [NF(11), SHARED(10), rt0(9), r_zc(8), r_sh(7), alphas0(6), rem'''(5), st'''(4), cl_end(3..1), alpha_fin(0)]
    ...(queryPow > 0 ? [
      5, 'ROLL', 8, 'SPLIT',
      'SWAP', 6, 'ROLL', 'SWAP', th(queryPow), FN.CHK_POW, 'INVOKE',
    ] : [
      5, 'ROLL', 5, 'ROLL',
    ]),
    // Stack: [NF(11), SHARED(10), rt0(9), r_zc(8), r_sh(7), alphas0(6), cl_end(5..3), alpha_fin(2), rem_end(1), st_q0(0)]
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    // Stack: [NF(10), SHARED(9), rt0(8), r_zc(7), r_sh(6), alphas0(5), cl_end(4..2), alpha_fin(1), st_q0(0)]
  );

  // Verify SHARED[0..776] prefix + SQZ_Q_VERIFY(Q0=18) on SHARED[776..]
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // Popped top->bot: etaB(3), gamma_colB(2), beta_shB(1), alpha_airB(0)
    // Stack: [NF(14), SHARED(13), rt0(12), r_zc(11), r_sh(10), alphas0(9), cl_end(8..6), alpha_fin(5), st_q0(4), etaB(3), gamma_colB(2), beta_shB(1), alpha_airB(0)]
    12, 'PICK', 10, 'PICK', 'CAT',                         // rt0 || alphas0
    6, 'PICK', 'CAT',                                      // || alpha_fin
    12, 'PICK', 'CAT',                                     // || r_zc
    11, 'PICK', 'CAT',                                     // || r_sh
    1, 'PICK', 'CAT',                                      // || alpha_air
    3, 'PICK', 'CAT',                                      // || gamma_col
    2, 'PICK', 'CAT',                                      // || beta_sh
    4, 'PICK', 'CAT',                                      // || eta  (exact 776 B!)
    14, 'PICK', SHARED_PREF_LEN, 'SPLIT',                  // [..., pref_776, sh_pref, sh_tail]
    'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK',                                        // sh_tail = u8(u0) || q0(4*u0) || pos0(18)
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    Q0, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',           // [..., st_q0(6), ..., q0_blob(1), pos0_blob(0)]
    6, 'PICK', Q0, 1 << TREE0_H, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
  );

  // Terminal WHIR check: cl_end == W0_V (from IN 1 AUX48[24..48]) * EVAL_FINAL_MLE(a_final, alpha_fin)!
  // (Moving EVAL_FINAL_MLE into HEAD balances IN 0 ~89% and frees -1.03M opCost on IN 1!)
  ops.push(
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    6, 'PICK',                                             // alpha_fin (at depth 5+1=6)
    FN.EVAL_FINAL_MLE, 'INVOKE',                           // [..., F_FIN_V(3)]
    ...readSecondPush(1, codeLen, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', // [..., F_FIN_V(3), W0_V(3)]
    FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',                 // [..., expected_24B]
    9, 'ROLL', 9, 'ROLL', 9, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  );
  return asm(...ops);
}

// Role 61 (CODE): verifies AUX48 = AIR_V(24) || W0_V(24)
function buildRoleCode(off) {
  const ops = [
    'DEPTH', 2, 'NUMEQUALVERIFY',
    'DEPTH', 2, 'SUB', 'PICK', 'SIZE', 48, 'NUMEQUALVERIFY',
    ...readHeadShared(off),                                // [blob1, AUX48(1), SHARED(0)]
    // 1. Check AIR_V (AUX48[0..24]) == EVAL_AIR(r_zc_168B, col_768B, next_288B, NF_32B, alpha_air(3)):
    'DUP', 344, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',      // r_zc (168 B)
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    768, 'SPLIT', 288, 'SPLIT', 'DROP',                    // col (768 B), next (288 B)
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', // NF (32 B)
    4, 'PICK', 680, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // alpha_air(3)
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 2. Check W0_V (AUX48[24..48]) == EVAL_W0(z_312B, r_zc_168B, r_sh_168B, gamma_col, beta_sh, eta):
    'DUP', 32, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',       // z_full = alphas0 || alpha_fin (312 B!)
    1, 'PICK', 344, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',  // r_zc (168 B)
    2, 'PICK', 512, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',  // r_sh (168 B)
    3, 'PICK', 704, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // gamma_col (24 B)
    4, 'PICK', 728, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // beta_sh (24 B)
    5, 'PICK', 752, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',   // eta (24 B)
    FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 62 (TREE-0p0/1/2): shared by In 2 (q0[0..6]), In 3 (q0[6..12]), In 4 (q0[12..u0])!
// Merkle-first (h=19, Post-Order DFS) + 5-table POW5(W25_INV) + LSHIFTNUM k0=6 fold + FINAL_EVAL(128)!
function buildRoleTree0(off) {
  const shardBytes = 4 * Q0_SHARD; // 24 B
  const ops = [
    // Entry stack: [LEAVES(2), SIBS(1), PAD(0)]
    'DEPTH', 3, 'NUMEQUALVERIFY',
    0, PAD_TARGET, 3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    // Remaining stack: [LEAVES(1), SIBS(0)]
    ...readHeadShared(off),                                // [LEAVES(2), SIBS(1), SHARED(0)]
    // Extract q0_shard from SHARED[776..]:
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 2, 'SUB', shardBytes, 'MUL', 'SPLIT', 'NIP',
    'INPUTINDEX', 4, 'LESSTHAN', 'IF', shardBytes, 'SPLIT', 'DROP', 'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    // Stack: [LEAVES(3), SIBS(2), SHARED(1), q0_shard(0)]
    // 1. Merkle-first: hash LEAVES (528 B each) -> layer, verify MERKLE_PRUNED(rt0, 19, layer, SIBS)!
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 528, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 32, 'SPLIT', 'DROP', TREE0_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // Stack: [LEAVES(3), SIBS(2), SHARED(1), q0_shard(0)]
    // 2. Precompute ybi_0..ybi_{n-1} via 5-table POW5(W25_INV) (19-bit idx < 2^20 -> ZERO MSB branch!)
    -1, 'TOALTSTACK',
    W25_INV, 5, FN.MK_POW, 'INVOKE',                       // [LEAVES(8), SIBS(7), SHARED(6), q0_shard(5), T0..T4(4..0)]
    5, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW5, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // drop q_rem + T0..T4 -> alt: [-1, ybi_0..ybi_{n-1}]
    // Pair ["", leaf512_{n-1}, ybi_{n-1}, ..., leaf512_0, ybi_0] onto MAIN stack!
    new Uint8Array(0), 4, 'PICK',
    'BEGIN',
      'SIZE', 528, 'SUB', 'SPLIT', 512, 'SPLIT', 'DROP',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    // Unpack alphas0 (SHARED[32..176], 144 B) -> [A0_pk(1), R1(3), R2(3), R3(3), R4(3), R5(3)] (16 hoisted items)!
    // Wait: SHARED is below ["", leaf_{n-1}, ybi_{n-1}, ..., leaf_0, ybi_0], so stash SHARED[32..176] BEFORE pairing!
  ];
  // Rebuild cleanly with alphas0 stashed on altstack BEFORE ybi loop (just like onchain-v3 ROLE_T1!)
  const cleanOps = [
    'DEPTH', 3, 'NUMEQUALVERIFY',
    0, PAD_TARGET, 3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    ...readHeadShared(off),                                // [LEAVES(2), SIBS(1), SHARED(0)]
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 2, 'SUB', shardBytes, 'MUL', 'SPLIT', 'NIP',
    'INPUTINDEX', 4, 'LESSTHAN', 'IF', shardBytes, 'SPLIT', 'DROP', 'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    // 1. Merkle-first (h=19)
    new Uint8Array(0), 4, 'PICK', 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      'SWAP', 528, 'SPLIT', 'TOALTSTACK',
      'SHA256', 'CAT', 'CAT',
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    2, 'PICK', 32, 'SPLIT', 'DROP', TREE0_H, 'ROT', 5, 'PICK',
    FN.MERKLE_PRUNED, 'INVOKE',
    // 2. Stash alphas0 (144 B) on altstack, then compute ybi_0..ybi_{n-1} via 5-table POW5(W25_INV)!
    1, 'PICK', 32, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP', 'TOALTSTACK', // alt: [alphas0_144B]
    -1, 'TOALTSTACK',                                      // alt: [alphas0_144B, -1]
    W25_INV, 5, FN.MK_POW, 'INVOKE',                       // [LEAVES(8), SIBS(7), SHARED(6), q0_shard(5), T0..T4(4..0)]
    5, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW5, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',                      // alt: [alphas0_144B, -1, ybi_0..ybi_{n-1}]
    // 3. Pair ["", leaf512_{n-1}, ybi_{n-1}, ..., leaf512_0, ybi_0] onto MAIN stack!
    new Uint8Array(0), 4, 'PICK',
    'BEGIN',
      'SIZE', 528, 'SUB', 'SPLIT', 512, 'SPLIT', 'DROP',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                        // alt: [alphas0_144B]
    // 4. Unpack alphas0 -> [A0_pk(1), A1_pk(1), R2(3), R3(3), R4(3), R5(3)] (14 hoisted items)!
    'FROMALTSTACK',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    // Stack: [..., "", leaf_{n-1}, ybi_{n-1}, ..., leaf_0, ybi_0, 14_h(13..0)]
    // 5. Loop folding all leaves via FOLD_T0_BASE_K6 -> stash [v2, v1, v0, u] on altstack!
    -1, 'TOALTSTACK',
    'BEGIN',
      15, 'ROLL', 15, 'ROLL',
      FN.FOLD_T0_BASE_K6, 'INVOKE',                        // [..., 14_h, final_pk(1), u(0)]
      'TOALTSTACK', FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',  // [..., 14_h, v0(3), v1(2), v2(1), u(0)]
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      14, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    // Drop 14_h (14) + "" sentinel (1) = 15 items!
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    // 6. PACK_FP(a_final) ONCE -> verify (u^127 * INV_64 % P) * v_unscaled == FINAL_EVAL(a_rev, u)!
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',                                      // u
      FN.FINAL_EVAL, 'INVOKE',                             // [..., b0..b127, u^127(3), e0(2), e1(1), e2(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',      // [..., u^127(6), e0(5), e1(4), e2(3), v0(2), v1(1), v2(0)]
      6, 'ROLL', INV_64, 'MUL', P, 'MOD', FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  void ops;
  return asm(...cleanOps);
}

/**
 * Compile the complete 5-input single-code-blob BCH-2026 P2S verifier program for whir-m1-d13.
 */
export function buildProgram(rootLanes, cfg, {compact = true, extraFrozen = [], hotMinBytes = 12, hotMinTokens = 5, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const headDefs = buildHeadDefs(rootLanes);
  const rCode = buildRoleCode(off);
  const rT0 = buildRoleTree0(off);

  // Dispatch: In 0 -> 60 (HEAD), In 1 -> 61 (CODE), In 2,3,4 -> 62 (TREE0)
  const dispatch = asm('INPUTINDEX', 2, 'MIN', 60, 'ADD', 'INVOKE');

  const pinnedIds = new Set([ROLE_HEAD, ROLE_CODE, ROLE_T0]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.PAIRK, FN.QUAD_STEP,
    FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG8, FN.EVAL_SHIFT_T, FN.SQZ_Q_VERIFY, FN.P_PK,
    FN.PACK_FP, FN.FINAL_EVAL, FN.POW5, FN.EXPAND_EQ,
    FN.T0_FOLD4, FN.FOLD_T0_BASE_K6,
    39, 40, 48, 49, 53, 55, 56,
    ...extraFrozen,
  ]);
  const hotOrigIds = new Set([
    FN.MK_POW, FN.EVAL_FINAL_MLE, FN.EVAL_AIR,
  ]);

  let codeLen = 7500;
  let codeBlob, rawCodeLen = 0, compactStats = null;
  for (let iter = 0; iter < 5; iter++) {
    const rHead = buildRoleHead(rootLanes, cfg, codeLen, off);
    const roleDefs = [
      asm(rHead, ROLE_HEAD, 'DEFINE'),
      asm(rCode, ROLE_CODE, 'DEFINE'),
      asm(rT0, ROLE_T0, 'DEFINE'),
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

  // Single ultra-compact P2S locking bytecode R (~70 B, shared by ALL 5 inputs!):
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
 * Build the complete 5-input BCH-2026 spending transaction for whir-m1-d13.
 */
export function buildSpendTx(prog, proofBytes, pubIn, outputs, cfg) {
  const parsed = parseWhirProof(proofBytes, pubIn, cfg);
  const nfBytes = Buffer.concat(pubIn.nf.map(u64le));
  const pos0 = Uint8Array.from(parsed.q0Raw.map((x) => parsed.q0Unique.indexOf(x)));

  const shared = Buffer.concat([
    parsed.rt0,
    ...parsed.alphas0.map(encodeEF),
    ...parsed.alphaFin.map(encodeEF),
    ...parsed.rZc.map(encodeEF),
    ...parsed.rSh.map(encodeEF),
    encodeEF(parsed.alphaAir),
    encodeEF(parsed.gammaCol),
    encodeEF(parsed.betaSh),
    encodeEF(parsed.eta),
    Uint8Array.of(parsed.q0Unique.length),
    ...parsed.q0Unique.map(u32le),
    pos0,
  ]);

  const aux48 = Buffer.concat([
    encodeEF(parsed.airV),
    encodeEF(parsed.w0V),
  ]);

  const all0 = parsed.t0Leaves.map((l) => [l.idx, l.hash]);
  const ranges = [
    [0, Q0_SHARD],
    [Q0_SHARD, 2 * Q0_SHARD],
    [2 * Q0_SHARD, parsed.q0Unique.length],
  ];
  const shardItems = ranges.map(([lo, hi]) => {
    const subIdx = parsed.q0Unique.slice(lo, hi);
    const s = shardPrunedMultiproof(TREE0_H, all0, parsed.sib0, subIdx);
    const leaves = Buffer.concat(parsed.t0Leaves.slice(lo, hi).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    const pad = new Uint8Array(Math.max(0, PAD_TARGET - sibs.length));
    return [leaves, sibs, pad];
  });

  const itemsWithPad = [
    [nfBytes, parsed.proofHead, shared], // 0: HEAD
    [prog.codeBlob, aux48],              // 1: CODE
    shardItems[0],                       // 2: TREE-0p0
    shardItems[1],                       // 3: TREE-0p1
    shardItems[2],                       // 4: TREE-0p2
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
  return {
    transaction,
    sourceOutputs,
    unl,
    txBytes: encodeTransaction(transaction).length,
    items: itemsWithPad,
    parsed,
    shared,
  };
}
