// Complete End-to-End 1-Transaction, 5-Input Universal BCH-2026 CashVM Verifier for MiniVM-v1
// (1-round WHIR, Tree 0 ONLY, M0=13, LB0=12, K0=6, Q0=18, M_FINAL=7, 131.21-bit std / 129.94-bit cons, Full ZK).
//
// ZERO hardcoded program constants! The EXACT SAME locking script (R.hex) + code blob (blob1.hex)
// verifies ANY 32-instruction MiniVM-v1 program committed by PROG_HASH = SHA256(PROG_BYTES),
// binding STATE_IN -> STATE_OUT and BCH transaction outputs (CTX) on-chain!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs, HFN} from './lib/head_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u64le, u32le, encodeEF,
  parseWhirProof, shardPrunedMultiproof, domainHeader,
  LOG_ROWS, LOG_STEPS, K0, Q0, TREE0_H, M_FINAL, DEG_ZC, N_COLS, N_NEXT, PROG_BYTES_LEN,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 5;
export const Q0_SHARD = 6; // 6 + 6 + 6 = 18
export const SHARED_PREF_LEN = 776;
export const PAD_TARGET = 3600;

const ROLE_HEAD = 60;
const ROLE_CODE = 61;
const ROLE_T0 = 62;

export function headOffsets(foldPow, queryPow) {
  const pubLen = 96; // PROG_HASH(32) || STATE_IN(32) || STATE_OUT(32)
  const progLen = PROG_BYTES_LEN; // 320
  const pubHdr = pushPrefix(pubLen);   // 2 B
  const progHdr = pushPrefix(progLen); // 3 B
  const pubOff = pubHdr.length;        // 2
  const stInOff = pubOff + 32;         // 34
  const stOutOff = pubOff + 64;        // 66
  const progOff = pubOff + pubLen + progHdr.length; // 101

  const outEvalsLen = (N_COLS + N_NEXT + 1) * 24; // (32 + 11 + 1) * 24 = 1056
  const outerLen = 32 + 24 + LOG_ROWS * DEG_ZC * 24 + outEvalsLen + 24 + LOG_ROWS * 48 + 48; // 2864
  const r0Len = K0 * (48 + (foldPow > 0 ? 8 : 0)); // 336
  const fpLen = 3072;
  const finLen = M_FINAL * 48; // 336
  const qpLen = queryPow > 0 ? 8 : 0; // 8
  const pheadLen = outerLen + r0Len + fpLen + finLen + qpLen; // 6616
  const phHdr = pushPrefix(pheadLen); // 3 B
  const phOff = progOff + progLen + phHdr.length; // 424
  const shStart = phOff + pheadLen; // 7040
  const outerOffInHead = 32 + 24 + LOG_ROWS * DEG_ZC * 24; // 1400
  const fpOffInHead = outerLen + r0Len; // 3200
  return {
    pubLen, progLen, pubOff, stInOff, stOutOff, progOff,
    outEvalsLen, outerLen, r0Len, pheadLen, phHdr, phOff, shStart, outerOffInHead, fpOffInHead,
  };
}

function readHeadShared(off) {
  return [
    0, 'INPUTBYTECODE', off.shStart, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', Uint8Array.of(0x4d), 'EQUALVERIFY',
    2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'OVER', 'SIZE', 'NIP', 'NUMEQUALVERIFY',
  ];
}

const readSecondPush = (inIdx, firstLen, len) => {
  const skip = pushPrefix(firstLen).length + firstLen;
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE', skip, 'SPLIT', 'NIP',
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

// Role 60 (HEAD): verifies PROG_HASH == SHA256(PROG320), canonical STATE_IN/STATE_OUT/PROG_IMM,
// CTX (<2^56), domain-separated transcript, 7 PoWs, 7-rd deg-8 ZC, 7-rd deg-2 SH, 6-rd R0 SC,
// 7-rd Final SC, SHARED[0..776], SQZ_Q_VERIFY(Q0=18), and terminal WHIR check.
function buildRoleHead(cfg, codeLen, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));
  const ops = [];

  // Entry stack: [PUB96(3), PROG320(2), PHEAD(1), SHARED(0)]
  ops.push('DEPTH', 4, 'NUMEQUALVERIFY');
  ops.push(
    // Check PUB96.SIZE == 96, PROG320.SIZE == 320, PHEAD.SIZE == pheadLen
    3, 'PICK', 'SIZE', 96, 'NUMEQUALVERIFY',
    // Split PROG_HASH(32) || STATE_IN_OUT(64)
    32, 'SPLIT',
    // Check SHA256(PROG320) == PROG_HASH! (PROG320 is at depth 2+2=4)
    4, 'PICK', 'SIZE', 320, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', 3, 'ROLL', 'EQUALVERIFY',
    // Check canonical < P on PROG_IMM (PROG320[64..320], 32 lanes)
    64, 'SPLIT', 'NIP',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // Check canonical < P on STATE_IN || STATE_OUT (64B, 8 lanes)
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // Check PHEAD.SIZE == pheadLen
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    // Drop PROG320 (depth 2) — CODE reads it directly from 0 INPUTBYTECODE!
    2, 'ROLL', 'DROP',
    // Stack now: [PUB96(2), PHEAD(1), SHARED(0)]
  );

  // Compute CTXB (<2^56 per lane) + absorb 0x00 || PUB96 || CTXB, rt0, h_zc
  ops.push(
    {raw: ctxCode()},
    INIT_ST, B0, 'CAT', 4, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    // Stack: [PUB96(3), PHEAD(2), SHARED(1), st(0)]
    2, 'ROLL', 32, 'SPLIT',                                // [PUB96, SHARED, st, rt0, rem]
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',                    // [PUB96, SHARED, rt0, rem, st']
    'SWAP', 24, 'SPLIT',                                   // [PUB96, SHARED, rt0, st', h_zc, rem']
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',                    // [PUB96(5), SHARED(4), rt0(3), h_zc(2), rem'(1), st''(0)]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB]
    new Uint8Array(0), LOG_STEPS,                          // squeeze 6 EFs for tau[0..6] (144 B)
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',                         // alt: [alpha_airB, tau_144B]
    FN.SQZ_EF, 'INVOKE',                                   // [..., st, rho0, rho1, rho2]
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, tau_144B, rho_zcB]
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',     // zc_claim = rho_zc * h_zc
    LOG_ROWS, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG8, 'INVOKE',
    // Stack: [PUB96(9), SHARED(8), rt0(7), h_zc(6), rem'(5), st'(4), zc_claim(3..1), r_zc_168B(0)]
    5, 'ROLL', off.outEvalsLen, 'SPLIT',                   // out1056
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    // Check all 44 EFs in out1056 are canonical < P
    2, 'PICK',
    'BEGIN', 24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE', '2DROP', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // Check Zerocheck terminal: zc_claim == EVAL_EQ(tau_144B, r_zc[0..144]) * AIR_V + rho_zc * v_g_zc
    'FROMALTSTACK', 'FROMALTSTACK',                        // [..., st'', rho_zcB(1), tau_144B(0)]
    5, 'PICK', 144, 'SPLIT', 'DROP',                       // r_zc[0..144]
    FN.EVAL_EQ, 'INVOKE',                                  // [..., rho_zcB, eq6(3)]
    ...readSecondPush(1, codeLen, 48), 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',                                     // [..., rho_zcB(3), eq6*AIR_V(2..0)]
    3, 'ROLL', FN.UNP_EF, 'INVOKE',                        // [..., eq6*AIR_V(3), rho_zc(3)]
    8, 'PICK', off.outEvalsLen - 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE', // v_g_zc (at offset 1032)
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [PUB96(7), SHARED(6), rt0(5), h_zc(4), r_zc(3), out1056(2), rem(1), st(0)] | alt: [alpha_airB]
  );

  // Outer Shift Sumcheck (7 rounds deg 2)
  ops.push(
    'SWAP', 24, 'SPLIT',                                   // [..., out1056, st, h_sh, rem']
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, rho_shB]
    // sh_target = sum_{j=0}^{10} beta_sh^j * next_eval[j] (out1056[768..1032], 11 EFs = 264 B!)
    3, 'PICK', 768, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', N_NEXT,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    0, LOG_ROWS, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 48, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    // Check Shift terminal: sh_cl == EVAL_SHIFT_T(r_zc, r_sh) * sigma_shift + rho_sh * v_g_sh
    9, 'PICK', 4, 'PICK', FN.EVAL_SHIFT_T, 'INVOKE',
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
    // Stack: [PUB96(10), SHARED(9), rt0(8), h_zc(7), r_zc(6), out1056(5), h_sh(4), r_sh(3), sh48(2), rem(1), st(0)]
  );

  // Combine outer claims into initial WHIR claim
  ops.push(
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB]
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [alpha_airB, beta_shB, gamma_colB, etaB]
    5, 'PICK', 768, 'SPLIT', 'DROP',
    HFN.UNP_FWD_PK, 'INVOKE', N_COLS,
    'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    HFN.HORNER_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    13, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    14, 'PICK', off.outEvalsLen - 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    11, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 7, 'ROLL', 'DROP',
  );

  // WHIR R0 Sumcheck (K0=6 + foldPow) -> observe a_final (3072B) -> Final 7-rd SC -> Query PoW
  ops.push(
    th(foldPow), K0,
    6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    5, 'ROLL', 3072, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    'ROT', 'DROP',
    0, M_FINAL, 3, 'ROLL', 3, 'ROLL',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL',
    FN.SC_DEG2, 'INVOKE',
    ...(queryPow > 0 ? [
      5, 'ROLL', 8, 'SPLIT',
      'SWAP', 6, 'ROLL', 'SWAP', th(queryPow), FN.CHK_POW, 'INVOKE',
    ] : [
      5, 'ROLL', 5, 'ROLL',
    ]),
    'SWAP', 'SIZE', 'NIP', 'NOT', 'VERIFY',
  );

  // Verify SHARED[0..776] prefix + SQZ_Q_VERIFY(Q0=18)
  ops.push(
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    12, 'PICK', 10, 'PICK', 'CAT',
    6, 'PICK', 'CAT',
    12, 'PICK', 'CAT',
    11, 'PICK', 'CAT',
    1, 'PICK', 'CAT',
    3, 'PICK', 'CAT',
    2, 'PICK', 'CAT',
    4, 'PICK', 'CAT',
    14, 'PICK', SHARED_PREF_LEN, 'SPLIT',
    'TOALTSTACK', 'EQUALVERIFY',
    'FROMALTSTACK',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT',
    Q0, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    6, 'PICK', Q0, 1 << TREE0_H, 4, 'ROLL', 4, 'ROLL', FN.SQZ_Q_VERIFY, 'INVOKE',
  );

  // Terminal WHIR check: cl_end == W0_V * EVAL_FINAL_MLE(a_final, alpha_fin)
  ops.push(
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    6, 'PICK',
    FN.EVAL_FINAL_MLE, 'INVOKE',
    ...readSecondPush(1, codeLen, 48), 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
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
    // 1. Check AIR_V (AUX48[0..24]) == EVAL_AIR(r_zc, col, nxt, prog, stIn, stOut, alpha_air(3)):
    'DUP', 344, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',      // r_zc (168 B)
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    768, 'SPLIT', 264, 'SPLIT', 'DROP',                    // col (768 B), nxt (264 B)
    0, 'INPUTBYTECODE', off.progOff, 'SPLIT', 'NIP', off.progLen, 'SPLIT', 'DROP', // prog (320 B)
    0, 'INPUTBYTECODE', off.stInOff, 'SPLIT', 'NIP', 64, 'SPLIT', 'DROP',
    32, 'SPLIT',                                           // stIn (32 B), stOut (32 B)
    6, 'PICK', 680, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE', // alpha_air(3)
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
    // 2. Check W0_V (AUX48[24..48]) == EVAL_W0(z_312B, r_zc, r_sh, gamma_col, beta_sh, eta):
    'DUP', 32, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP',
    1, 'PICK', 344, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    2, 'PICK', 512, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    3, 'PICK', 704, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    4, 'PICK', 728, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    5, 'PICK', 752, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...ops);
}

// Role 62 (TREE-0p0/1/2): shared by In 2, In 3, In 4
function buildRoleTree0(off) {
  const shardBytes = 4 * Q0_SHARD; // 24 B
  const cleanOps = [
    'DEPTH', 3, 'NUMEQUALVERIFY',
    0, PAD_TARGET, 3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    ...readHeadShared(off),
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
    // 2. Stash alphas0 (144 B) + compute ybi via 5-table POW5(W25_INV)
    1, 'PICK', 32, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP', 'TOALTSTACK',
    -1, 'TOALTSTACK',
    W25_INV, 5, FN.MK_POW, 'INVOKE',
    5, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', FN.POW5, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', 'DROP',
    // 3. Pair leaves + ybi
    new Uint8Array(0), 4, 'PICK',
    'BEGIN',
      'SIZE', 528, 'SUB', 'SPLIT', 512, 'SPLIT', 'DROP',
      'FROMALTSTACK',
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    // 4. Unpack alphas0
    'FROMALTSTACK',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
    SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    // 5. Fold all leaves via FOLD_T0_BASE_K6
    -1, 'TOALTSTACK',
    'BEGIN',
      15, 'ROLL', 15, 'ROLL',
      FN.FOLD_T0_BASE_K6, 'INVOKE',
      'TOALTSTACK', FN.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      14, 'PICK', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 'DROP',
    // 6. PACK_FP(a_final) + FINAL_EVAL(128)
    0, 'INPUTBYTECODE', off.phOff + off.fpOffInHead, 'SPLIT', 'NIP', 3072, 'SPLIT', 'DROP',
    FN.PACK_FP, 'INVOKE',
    'BEGIN',
      'FROMALTSTACK',
      FN.FINAL_EVAL, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      6, 'ROLL', INV_64, 'MUL', P, 'MOD', FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY',
      'ROT', 'NUMEQUALVERIFY',
      'NUMEQUALVERIFY',
      'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1,
  ];
  return asm(...cleanOps);
}

/**
 * Compile the SINGLE UNIVERSAL 5-input BCH-2026 P2S verifier for MiniVM-v1.
 * Note: Takes ONLY WHIR PoW config `cfg` — ZERO program-specific constants!
 */
export function buildProgram(cfg, {compact = true, hotMinBytes = 12, hotMinTokens = 5, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const headDefs = buildHeadDefs();
  const rCode = buildRoleCode(off);
  const rT0 = buildRoleTree0(off);

  const dispatch = asm('INPUTINDEX', 2, 'MIN', 60, 'ADD', 'INVOKE');
  const pinnedIds = new Set([ROLE_HEAD, ROLE_CODE, ROLE_T0]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.PAIRK, FN.QUAD_STEP,
    FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG8, FN.EVAL_SHIFT_T, FN.SQZ_Q_VERIFY, FN.P_PK,
    FN.PACK_FP, FN.FINAL_EVAL, FN.POW5, FN.EXPAND_EQ,
    FN.T0_FOLD4, FN.FOLD_T0_BASE_K6,
    39, 40, 44, 45, 55,
  ]);
  const hotOrigIds = new Set([
    FN.MK_POW, FN.EVAL_FINAL_MLE, FN.EVAL_AIR,
  ]);

  let codeLen = 6500;
  let codeBlob, rawCodeLen = 0, compactStats = null;
  for (let iter = 0; iter < 5; iter++) {
    const rHead = buildRoleHead(cfg, codeLen, off);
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
 * Build the complete 5-input BCH-2026 spending transaction for ANY MiniVM-v1 program & proof.
 */
export function buildSpendTx(prog, proofBytes, progBytes, pubIn, outputs, cfg) {
  const parsed = parseWhirProof(proofBytes, progBytes, pubIn, cfg);
  const pub96 = Buffer.concat([
    pubIn.progHash,
    ...pubIn.stateIn.map(u64le),
    ...pubIn.stateOut.map(u64le),
  ]);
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
    [pub96, Uint8Array.from(progBytes), parsed.proofHead, shared], // 0: HEAD
    [prog.codeBlob, aux48],                                        // 1: CODE
    shardItems[0],                                                 // 2: TREE-0p0
    shardItems[1],                                                 // 3: TREE-0p1
    shardItems[2],                                                 // 4: TREE-0p2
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
      outpointTransactionHash: new Uint8Array(32).fill(0x60 + i),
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
