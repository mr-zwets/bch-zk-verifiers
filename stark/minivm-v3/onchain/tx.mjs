// MiniVM-v3: 1-transaction, 4-input universal CashVM verifier for general-program/G1
// (1-round WHIR, Tree 0 only, M0=13, LB0=12, K0=6, Q0=17, M_FINAL=7, foldPow=[27], queryPow=[28]).
// The locking script and code blob hold no program constant: they verify any 32-instruction G1
// program committed by PROG_HASH = SHA256(PROG_BYTES).
// Difference to minivm-v2: SHR2 is exact floor division for every program (22 digit columns).
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs, HFN} from './lib/head_ops.mjs';
import {compactProgram} from './lib/compact.mjs';
import {
  P, sha256, u64le, u32le, encodeEF,
  parseWhirProof, shardPrunedMultiproof, domainHeader,
  LOG_ROWS, LOG_STEPS, K0, Q0, TREE0_H, M_FINAL, DEG_ZC, N_COLS, N_MAIN, N_DIG, N_NEXT, PROG_BYTES_LEN,
} from './lib/js_ref.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 4;
export const Q0_SHARD0 = 9; // 9 + 8 = 17 across 2 Tree inputs!
export const SHARED_PREF_LEN = 776;
export const PAD_TARGETS = [4800, 4352]; // Mathematically guarantees PAD >= 256 B (3B OP_PUSHDATA2) even at max 142/128 sibs -> sizeConstant: true!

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

  const outEvalsLen = (N_COLS + N_NEXT + 1) * 24; // (32 + 22 + 11 + 1) * 24 = 1584
  const outerLen = 32 + 24 + LOG_ROWS * DEG_ZC * 24 + outEvalsLen + 24 + LOG_ROWS * 48 + 48; // 3392
  const r0Len = K0 * (48 + (foldPow > 0 ? 8 : 0)); // 336
  const fpLen = 3072;
  const finLen = M_FINAL * 48; // 336
  const qpLen = queryPow > 0 ? 8 : 0; // 8
  const pheadLen = outerLen + r0Len + fpLen + finLen + qpLen; // 7144
  const phHdr = pushPrefix(pheadLen); // 3 B
  const phOff = progOff + progLen + phHdr.length; // 424
  const shStart = phOff + pheadLen; // 7568
  const outerOffInHead = 32 + 24 + LOG_ROWS * DEG_ZC * 24; // 1400
  const fpOffInHead = outerLen + r0Len; // 3728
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

// [ctl(64)] -> []. Every u16le control word must be < 1024 with an opcode (low 4 bits) <= 12.
// All 32 words at once, with E = sum 2^(16 i), so that c * E holds the constant c in every word:
//   t = ctl & (0xfc0f * E)          keeps the opcode and the six bits that must be 0
//   ((t + 3 * E) & (0xfc10 * E)) == 0
// A word of t is at most 0xfc0f, so t + 3E has no carry between words. In a word, the opcode plus 3 is at
// most 18: it reaches bit 4 (cleared in t) exactly when the opcode is >= 13, and never changes bits 10..15.
// Hence the result is 0 exactly when bits 10..15 are 0 (word < 1024) and the opcode is <= 12, in every word.
// The appended 0x00 byte keeps the 512-bit number positive when bit 15 of the last word is set.
export function progCtlCheck() {
  return [
    B0, 'CAT',
    Uint8Array.of(1, 0), 'BEGIN', 'DUP', 'CAT', 'SIZE', 64, 'NUMEQUAL', 'UNTIL', 'BIN2NUM',   // [ctl65, E]
    'TUCK', 0xfc0f, 'MUL', 'AND', 'BIN2NUM',                                                  // [E, t]
    'OVER', 3, 'MUL', 'ADD', 65, 'NUM2BIN',
    'SWAP', 0xfc10, 'MUL', 'AND', 'BIN2NUM', 'NOT', 'VERIFY',
  ];
}

// Role 60 (HEAD): verifies PROG_HASH == SHA256(PROG320), canonical STATE_IN/STATE_OUT/PROG_IMM,
// valid PROG_CTL words (progCtlCheck),
// CTX (<2^56), domain-separated transcript, 7 PoWs (6x27b + 28b), 7-rd deg-8 ZC, 7-rd deg-2 SH,
// 6-rd R0 SC, 7-rd Final SC, SHARED[0..776], SQZ_Q_VERIFY(Q0=17), and terminal WHIR check.
function buildRoleHead(cfg, codeLen, off) {
  const {foldPow, queryPow} = cfg;
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const INIT_ST = sha256(domainHeader(cfg));
  const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
  const ops = [];

  // Entry stack: [PUB96(3), PROG320(2), PHEAD(1), SHARED(0)]
  ops.push('DEPTH', 4, 'NUMEQUALVERIFY');
  ops.push(
    3, 'PICK', 'SIZE', 96, 'NUMEQUALVERIFY',
    32, 'SPLIT',
    4, 'PICK', 'SIZE', 320, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', 3, 'ROLL', 'EQUALVERIFY',
    64, 'SPLIT', 'SWAP', ...progCtlCheck(),
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    'BEGIN', 8, 'SPLIT', 'SWAP', FN.UNP_F, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    1, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    2, 'ROLL', 'DROP',
  );

  ops.push(
    {raw: ctxCode()},
    INIT_ST, B0, 'CAT', 4, 'PICK', 'CAT', 'SWAP', 'CAT', 'SHA256',
    2, 'ROLL', 32, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    new Uint8Array(0), LOG_STEPS,
    'BEGIN',
      'ROT', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'TOALTSTACK',
    FN.SQZ_EF, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    5, 'PICK', FN.UNP_EF, 'INVOKE', FN.MULE, 'INVOKE',
    LOG_ROWS, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    FN.SC_DEG8, 'INVOKE',
    5, 'ROLL', off.outEvalsLen, 'SPLIT',
    6, 'ROLL', 2, 'PICK', FN.OBS, 'INVOKE',
    // [claim(3), r, evals, rest, st], alt [alpha, tau, rho]; evals = next(11) | v_g | main(32) | digits(22)
    'FROMALTSTACK', 'FROMALTSTACK',
    5, 'PICK', 144, 'SPLIT', 'TOALTSTACK',
    FN.EVAL_EQ, 'INVOKE', ...pk17,
    'FROMALTSTACK', HFN.UPK, 'INVOKE', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    // All 66 evaluations are checked < P here. The 54 column evaluations stay packed on the altstack
    // for the gamma batch below.
    7, 'PICK', 288, 'SPLIT', 'SWAP',
    'BEGIN', 24, 'SPLIT', 'SWAP', HFN.CUPK, 'INVOKE', 'DROP', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    768, 'SPLIT', 'SWAP',
    'BEGIN', 24, 'SPLIT', 'SWAP', HFN.CUPK, 'INVOKE', 'TOALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
    // AIR value = (1 - r6) * Horner(AIR_V; 22 digit checks). Digit check: x*(y^2 - 36), y = x*(x^2 - 7),
    // which is x(x^2-1)(x^2-4)(x^2-9): zero exactly for x in {-3..3}.
    ...readSecondPush(1, codeLen, 48), 24, 'SPLIT', 'DROP', HFN.CUPK, 'INVOKE',
    'SWAP',                                               // [A0, A1, A2, acc, digits]
    'BEGIN',
      24, 'SPLIT', 'SWAP', HFN.CUPK, 'INVOKE', 'DUP', 'TOALTSTACK',
      'DUP', 'DUP', FN.MULE_PK, 'INVOKE', P - 7n, 'ADD',
      'OVER', FN.MULE_PK, 'INVOKE',
      'DUP', FN.MULE_PK, 'INVOKE', P - 36n, 'ADD',
      'MUL', HFN.FOLD17, 'INVOKE',                        // lanes < 30 P^2
      'ROT', 5, 'PICK', 5, 'PICK', 5, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'ADD', 'SWAP',                                      // lanes < 33 P^2
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
    FN.CANON17, 'INVOKE', 'NIP', 'NIP', 'NIP',
    // claim = eq(tau, r) * (1 - r6) * acc + rho * v_g
    'MUL', 'SWAP', HFN.UPK, 'INVOKE',
    4, 'PICK', 264, HFN.GET_PK, 'INVOKE',
    'MUL', 'ADD', HFN.FOLD17, 'INVOKE', FN.CANON17, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', ...pk17, 'NUMEQUALVERIFY',
  );

  ops.push(
    'SWAP', 24, 'SPLIT',
    'ROT', 2, 'PICK', FN.OBS, 'INVOKE',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    3, 'PICK', 264, 'SPLIT', 'DROP',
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
    9, 'PICK', 4, 'PICK', FN.EVAL_SHIFT_T, 'INVOKE',
    5, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE',
    'FROMALTSTACK', FN.UNP_EF, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE',
    7, 'ROLL', 7, 'ROLL', 7, 'ROLL', FN.PK_EF, 'INVOKE', 'EQUALVERIFY',
  );

  ops.push(
    // gamma; then Horner over the 54 packed column evaluations on the altstack (last one on top)
    FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE',
    'FROMALTSTACK',                                       // [st, gamma, beta]
    'OVER', HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    N_COLS, 0,
    'BEGIN',
      4, 'PICK', 4, 'PICK', 4, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',
      'SWAP', '1SUB', 'SWAP', 'OVER', 'NOT',
    'UNTIL',
    'NIP', 'NIP', 'NIP', 'NIP',
    'ROT', 'ROT', 'TOALTSTACK', 'TOALTSTACK',             // alt [alpha, beta, gamma]
    'SWAP', FN.SQZ_EF, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    'SWAP', FN.UNPK_SK, 'INVOKE',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    8, 'PICK', 24, 'SPLIT', 'NIP', FN.UNP_EF, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    13, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    14, 'PICK', 264, HFN.GET_EF, 'INVOKE',
    FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    16, 'PICK', FN.UNP_EF, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    11, 'PICK', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    5, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 6, 'ROLL', 'DROP', 7, 'ROLL', 'DROP',
  );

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
    ...readHeadShared(off),
    'DUP', 344, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    0, 'INPUTBYTECODE', off.phOff + off.outerOffInHead, 'SPLIT', 'NIP',
    264, 'SPLIT', 24, 'SPLIT', 'NIP', N_MAIN * 24, 'SPLIT', N_DIG * 24, 'SPLIT', 'DROP',
    0, 'INPUTBYTECODE', off.progOff, 'SPLIT', 'NIP', off.progLen, 'SPLIT', 'DROP',
    0, 'INPUTBYTECODE', off.stInOff, 'SPLIT', 'NIP', 64, 'SPLIT', 'DROP',
    32, 'SPLIT',
    7, 'PICK', 680, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', FN.UNP_EF, 'INVOKE',
    FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE',
    2, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',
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

// Role 62 (TREE-0p0 / TREE-0p1): 2 Tree inputs (IN 2 = 9q, IN 3 = rem <= 8q), guaranteed constant-size PAD!
function buildRoleTree0(off, padTargets = PAD_TARGETS) {
  const shard0Bytes = 4 * Q0_SHARD0; // 36 B
  const ops = [
    ...(padTargets ? [
      'DEPTH', 3, 'NUMEQUALVERIFY',
      0, 'INPUTINDEX', 2, 'NUMEQUAL', 'IF', padTargets[0], 'ELSE', padTargets[1], 'ENDIF',
      3, 'PICK', 'SIZE', 'NIP', 'SUB', 'NUM2BIN', 'EQUALVERIFY',
    ] : [
      'DEPTH', 2, 'NUMEQUALVERIFY',
    ]),
    ...readHeadShared(off),
    'DUP', SHARED_PREF_LEN, 'SPLIT', 'NIP',
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'LSHIFTNUM', 'SPLIT', 'DROP',
    'INPUTINDEX', 2, 'NUMEQUAL', 'IF', shard0Bytes, 'SPLIT', 'DROP', 'ELSE', shard0Bytes, 'SPLIT', 'NIP', 'ENDIF',
    'SIZE', 0, 'GREATERTHAN', 'VERIFY',
    // 1. Merkle-first (h=19, Post-Order DFS)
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
    // 6. PACK_FP(a_final) + unrolled GH=16 FINAL_EVAL(128)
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
  return asm(...ops);
}

/**
 * Compile the SINGLE UNIVERSAL 4-input BCH-2026 P2S verifier for MiniVM-v3.
 * Takes ONLY WHIR PoW config `cfg` — ZERO program-specific constants!
 */
export function buildProgram(cfg, {compact = true, padTargets = PAD_TARGETS, hotMinBytes = 8, hotMinTokens = 3, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefs = buildCoreDefs();
  const headDefs = buildHeadDefs();
  const rCode = buildRoleCode(off);
  const rT0 = buildRoleTree0(off, padTargets);

  const dispatch = asm('INPUTINDEX', 2, 'MIN', 60, 'ADD', 'INVOKE');
  const pinnedIds = new Set([ROLE_HEAD, ROLE_CODE, ROLE_T0]);
  const frozenOrigIds = new Set([
    FN.MULE, FN.MULE_PK, FN.SQE, FN.ADDE, FN.SUBE, FN.MULF, FN.UNP_EF, FN.PK_EF, FN.SQZ_EF, FN.OBS,
    FN.PAIRK, FN.QUAD_STEP,
    FN.UNPK_SK, FN.MUL_COL17_PK, FN.CANON17, FN.MUL_COL17_CANON,
    FN.MERKLE_PRUNED, FN.SC_DEG2, FN.SC_DEG8, FN.EVAL_SHIFT_T, FN.SQZ_Q_VERIFY, FN.P_PK,
    FN.POW5,
    FN.T0_FOLD4, FN.FOLD_T0_BASE_K6,
    FN.EVAL_W0,
    HFN.UPK, HFN.CUPK, HFN.GET_PK, HFN.EQ_PK, HFN.COLW_PK, HFN.FOLD17, HFN.N11, HFN.BOOL_CHK, HFN.EXP_TO_BLOB, HFN.ACC_STEP, HFN.DOT_EF_8, HFN.UNP_FWD_PK,
  ]);
  const hotOrigIds = new Set([
    FN.MK_POW, FN.EVAL_FINAL_MLE, FN.FINAL_EVAL, FN.PACK_FP, FN.EVAL_AIR,
  ]);

  let codeLen = 7000;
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
  return {locking, codeBlob, rawCodeLen, compactStats, off, h0, padTargets};
}

/**
 * Build the complete 4-input BCH-2026 spending transaction for ANY MiniVM program & proof.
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
    [0, Q0_SHARD0],
    [Q0_SHARD0, parsed.q0Unique.length],
  ];
  const shardMeta = [];
  const shardItems = ranges.map(([lo, hi], si) => {
    const subIdx = parsed.q0Unique.slice(lo, hi);
    const s = shardPrunedMultiproof(TREE0_H, all0, parsed.sib0, subIdx);
    const leaves = Buffer.concat(parsed.t0Leaves.slice(lo, hi).map((l) => l.raw));
    const sibs = Buffer.concat(s.subSibs);
    const padLen = prog.padTargets ? Math.max(0, prog.padTargets[si] - sibs.length) : 0;
    shardMeta.push({q: subIdx.length, leavesBytes: leaves.length, sibCount: s.subSibs.length, sibBytes: sibs.length, padLen});
    if (prog.padTargets) {
      const pad = new Uint8Array(padLen);
      return [leaves, sibs, pad];
    }
    return [leaves, sibs];
  });

  const items = [
    [pub96, Uint8Array.from(progBytes), parsed.proofHead, shared], // 0: HEAD
    [prog.codeBlob, aux48],                                        // 1: CODE
    shardItems[0],                                                 // 2: TREE-0p0 (9q)
    shardItems[1],                                                 // 3: TREE-0p1 (rem <= 8q)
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
    items,
    parsed,
    shared,
    shardMeta,
  };
}
