// Complete End-to-End 1-Transaction, 8-Input BCH-2026 CashVM Verifier for 100% Hash-Only `whir-m2-blake3-v2`:
//   - Zero Poseidon2 (100% unmodified BLAKE3 in-circuit + SHA-256 on BCH L1)
//   - 2,048 x 64, N_NEXT = 0, DEG_ZC = 9 AIR (1-Full-G/row, dual-width T_XOR6/T_XOR7, exact ROTR16/12/8/7)
//   - 100% Zero-Leak 4-ary ZK-GKR4 (4^7 = 16,384 leaves, Libra §4.3 masked children + masked SC) on IN 3
//   - 2-Round g = 7 Coset-Shifted WHIR (B2: M0=18, LB0=11, K=[6,4], DS0=2, Q=[19,14], H=[23,23], M_FINAL=8, 128.27 b cons!)
//   - 4-Blob Hierarchical Code Split (`CODE_CORE` IN 1, `CODE_AIR` IN 2, `CODE_GKR4` IN 3, lazy `CODE_FIN` IN 6)
//   - Unsharded Multi-Buffer Height-23 Pruned Merkle (T0 5-buf on IN 5, T1 2-buf on IN 7)
//   - 0 B dead weight, 0 B malleability, sizeConstant: true, ALL 8/8 inputs < 95% opCost!
import {encodeTransaction} from '@bitauth/libauth';
import {asm, pushPrefix, pushes} from './lib/asm.mjs';
import {ctxCode} from './lib/ctx.mjs';
import {GID, AID, P, SHL, pk17, buildAirV2RawBlob} from './lib/air_v2.mjs';
import {GKID, HANDOFF_GKR_BYTES, buildGkr4ZkRawBlob} from './lib/gkr4_zk_cashvm.mjs';
import {
  CID, INV_64, INV_16, W29_INV, W27_INV, W23,
  buildCoreDefsRawV2, buildCodeFinBlob,
} from './lib/kernels_v2.mjs';
import {
  sha256, u32le, u16le, encodeEF, efAdd, efMul, efSq, efZero, normPow2,
  domainHeaderV2, parseAndTraceM2V2, evalFinalMleJS,
  LOG_ROWS, LOG_COLS, K0, K1, Q0, Q1, M1, M_FINAL, TREE0_H, TREE1_H,
  LEAF0_BYTES, LEAF1_BYTES, COSET_G_INV, COSET_G64, COSET_G64_INV,
} from './lib/js_ref_v2.mjs';
import {
  GLOBAL_ONE_BYTE_IDS, LOCAL_ONE_BYTE_POOL,
  parseProgramDefs, remapExternalCalls, compactProgramV2,
} from '../../bch-reccpu/onchain/lib/compact_v2.mjs';

const B0 = Uint8Array.of(0);
export const N_INPUTS = 8;

// Exact constant SHARED length on IN 0 Push 3 (1,151 B):
//   0..32     rt0 (32)
//   32..64    rt1 (32)
//   64..96    st_before_gkr (32)
//   96..120   gamma_lu (24)
//   120..144  beta_lu_hash (24)
//   144..288  alpha0 (144)    \
//   288..384  alpha1 (96)      > z (432 B contiguous at 144..576; z1 = 288 B at 288..576!)
//   384..576  alpha_fin (192) /
//   576..840  r_zc (264)
//   840..864  alpha_air (24)
//   864..888  beta_lu (24)
//   888..912  gamma_col (24)
//   912..936  eta (24)
//   936..960  ood0 (24)
//   960..984  gamma0 (24)
//   984..985  u0 (1)
//   985..1061 q0_uniq_pad (76 = 19 x 4)
//   1061..1080 q0_pos_map (19)
//   1080..1081 u1 (1)
//   1081..1137 q1_uniq_pad (56 = 14 x 4)
//   1137..1151 q1_pos_map (14)
export const SHARED_LEN = 1151;

// Exact mathematical worst-case pruned Merkle sibling counts at H = 23:
//   T0 (Q0 = 19): max 355 sibs = 11,360 B -> 5-buf split [p0:IN5, p1:IN4, p2:IN1, p3:IN6, p4:IN2]
//   T1 (Q1 = 14): max 268 sibs =  8,576 B -> 2-buf split [p0:IN7, p1:IN6]
export const T0_A = 11;                   // IN 4: leaves 0..10 (sumS_A + sumW_A)
export const T0_B = Q0 - T0_A;            // IN 5: leaves 11..18 (sumS_B + T0-Merkle); IN 6: sumW_B!
export const T1_A = 7;                    // IN 6: leaves 0..6 + CODE_FIN + T0_B sumW_B
export const T1_B = Q1 - T1_A;            // IN 7: leaves 7..13 + T1-Merkle

export const T0_SIB_SPLIT = [145, 116, 23, 63, 8];  // sum = 355 sibs = 11,360 B (p0:IN5, p1:IN4, p2:IN1, p3:IN6, p4:IN2)
export const T1_SIB_SPLIT = [222, 46];              // sum = 268 sibs =  8,576 B (p0:IN7, p1:IN6)
export const FP_HALF = 3072;                    // a_final(6,144 B) = fp_lo(3,072 B on IN 2) || fp_hi(3,072 B on IN 0)!

export const AUX_IN2_LEN = 96;                  // airV(24) || leafV(24) || lo128(24) || witPart(24)
export const OUT_T0_A_LEN = 48 + T0_A * 32;     // 400 B = sumS_A(24) || sumW_A(24) || lh0_0(352)
export const OUT_T0_B_LEN = 24;                 // 24 B  = sumS_B(24)
export const OUT_T1_A_LEN = 24 + T1_A * 32;     // 248 B = sumW_B(24) || lh1_0(224)

// Role function IDs inside CODE_CORE (all >= 53, disjoint from CID 0..52 & local 10..16 & 98..99)
const ROLE_HEAD = 53;
const ROLE_W0   = 54;
const ROLE_AIR  = 55;
const ROLE_GKR  = 56;
const ROLE_T0   = 57;
const ROLE_T1   = 58;

export function headOffsets(foldPowIn, queryPowIn) {
  const fpArr = normPow2(foldPowIn);
  const qpArr = normPow2(queryPowIn);
  const fp = (i) => (fpArr[i] > 0 ? 8 : 0);
  const qp = (i) => (qpArr[i] > 0 ? 8 : 0);
  const rt0Len = 32;
  const outerLen = 24 + LOG_ROWS * 9 * 24 + 64 * 24 + 24; // 3,960 B
  const r0Len = K0 * (48 + fp(0)) + 32 + 24 + qp(0);      // 400 B (prod)
  const r1FoldLen = K1 * (48 + fp(1));                    // 224 B (prod)
  const finLen = M_FINAL * 48 + qp(1);                    // 392 B (prod)
  const pheadLen = rt0Len + outerLen + r0Len + r1FoldLen + finLen; // 5,008 B (prod)
  const phOff = 33 + pushPrefix(pheadLen).length;         // 36
  const fpHiStart = phOff + pheadLen;
  const fpHiOff = fpHiStart + pushPrefix(FP_HALF).length;
  const shStart = fpHiOff + FP_HALF;
  const shOff = shStart + pushPrefix(SHARED_LEN).length;
  const colOffInHead = 32 + 24 + LOG_ROWS * 9 * 24;       // 2,432 B
  return {
    rt0Len, outerLen, r0Len, r1FoldLen, finLen, pheadLen,
    phOff, fpHiStart, fpHiOff, shStart, shOff, colOffInHead,
  };
}

// Read exact fixed-length push from another input's unlocking bytecode
const readPushAt = (inIdx, byteStart, len) => {
  const hdr = pushPrefix(len);
  return [
    inIdx, 'INPUTBYTECODE',
    ...(byteStart > 0 ? [byteStart, 'SPLIT', 'NIP'] : []),
    hdr.length, 'SPLIT', 'SWAP', hdr, 'EQUALVERIFY',
    len, 'SPLIT', 'DROP',
  ];
};

const readShared = (off) => readPushAt(0, off.shStart, SHARED_LEN);

// Concatenate the 2 exact halves of a_final (6,144 B): fp_lo(IN 2, 3072 B) || fp_hi(IN 0, 3072 B)!
const readAFinal = (off, codeAirLen) => [
  ...readPushAt(2, pushPrefix(codeAirLen).length + codeAirLen + pushPrefix(AUX_IN2_LEN).length + AUX_IN2_LEN, FP_HALF),
  ...readPushAt(0, off.fpHiStart, FP_HALF),
  'CAT',
];

// Verify padded query array `u(1) || q_pad(4*Q) || posMap(Q)` -> returns [q_uniq, posMap]!
function unpackQChecked(Q) {
  return [
    1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',              // [rest, u]
    'DUP', 0, 'GREATERTHAN', 'VERIFY',
    'DUP', Q, 'LESSTHANOREQUAL', 'VERIFY',
    'SWAP', 4 * Q, 'SPLIT', 'TOALTSTACK',                  // alt: [posMap] | [u, qPad]
    'SWAP', 2, 'LSHIFTNUM', 'SPLIT',                       // [qUniq, zeroTail]
    'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
    'FROMALTSTACK',
  ];
}

// O(1)-PICK weighted sum over reversed stack [v_{k-1} .. v_0] (v_0 on top!):
//   Stack in:  [v_{k-1} .. v_0, nAct(3), sLo(2), g0(1), pos0(0)]
//   Stack out: [acc_canon] (drops all k items & 4 params!)
const weightedSumRev = [
  'TOALTSTACK',                                            // alt: [pos0] | [..., nAct(2), sLo(1), g0(0)]
  'ROT', 2, 'PICK', 'ADD',                                 // [..., sLo(2), g0(1), sHi(0)]
  'ROT', 'ROT', 'DUP', 'DUP', CID.MULE_PK, 'INVOKE', 0,    // [..., sHi(4), sLo(3), g0(2), gpw(1), acc=0(0)]
  'BEGIN',
    'FROMALTSTACK', 1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', // [..., v_0(6), sHi(5), sLo(4), g0(3), gpw(2), acc(1), p(0)]
    'DUP', 5, 'PICK', 'GREATERTHANOREQUAL',
    'OVER', 7, 'PICK', 'LESSTHAN', 'BOOLAND', 'IF',
      4, 'PICK', 'SUB', 5, 'ADD', 'PICK',                  // picks v_{p - sLo}!
      2, 'PICK', CID.MULE_RAW, 'INVOKE', 'ADD', CID.CANON17, 'INVOKE',
    'ELSE',
      'DROP',
    'ENDIF',
    'SWAP', 2, 'PICK', CID.MULE_PK, 'INVOKE', 'SWAP',
    'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
  'UNTIL',
  'FROMALTSTACK', 'DROP',
  'TOALTSTACK',
  '2DROP', 'SUB',                                          // [..., v_{k-1}..v_0, k = sHi - sLo]
  'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  'FROMALTSTACK',
];

// Single-pass dual O(1)-PICK weighted sum for IN 4 (sLo == 0, computes BOTH accS & accW in 19 iters!):
//   Stack in:  [fold_{k-1}..fold_0, eq_{k-1}..eq_0, k(2), g0(1), pos0(0)]
//   Stack out: [accS_canon, accW_canon] (drops all 2k items & 3 params!)
const weightedSumRev2Zero = [
  'TOALTSTACK',                                            // alt: [pos0] | [..., k(1), g0(0)]
  'DUP', 'DUP', CID.MULE_PK, 'INVOKE', 0, 0,               // [..., k(4), g0(3), gpw(2), accS=0(1), accW=0(0)]
  'BEGIN',
    'FROMALTSTACK', 1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', // [..., k(5), g0(4), gpw(3), accS(2), accW(1), p(0)]
    'DUP', 6, 'PICK', 'LESSTHAN', 'IF',
      'DUP', 6, 'ADD', 'PICK',                             // eq_p
      4, 'PICK', CID.MULE_RAW, 'INVOKE', 'ROT', 'ADD', CID.CANON17, 'INVOKE', // [..., k(5), g0(4), gpw(3), accS(2), p(1), accW'(0)]
      'SWAP',                                              // [..., k(5), g0(4), gpw(3), accS(2), accW'(1), p(0)]
      5, 'PICK', 'ADD', 5, 'ADD', 'PICK',                  // fold_p
      3, 'PICK', CID.MULE_RAW, 'INVOKE', 'ROT', 'ADD', CID.CANON17, 'INVOKE', // [..., k(4), g0(3), gpw(2), accW'(1), accS'(0)]
      'SWAP',                                              // [..., k(4), g0(3), gpw(2), accS'(1), accW'(0)]
    'ELSE',
      'DROP',
    'ENDIF',
    'ROT', 3, 'PICK', CID.MULE_PK, 'INVOKE', 'ROT', 'ROT', // advance gpw
    'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
  'UNTIL',
  'FROMALTSTACK', 'DROP',
  'TOALTSTACK', 'TOALTSTACK',                              // alt: [accW, accS]
  '2DROP', 'DUP', 'ADD',                                   // 2*k
  'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  'FROMALTSTACK', 'FROMALTSTACK',                          // [accS, accW]
];

// =========================================================================
// ROLE 53: HEAD (IN 0)
//   Stack in: [NF(32B)(3), proofHead(5008B)(2), fp_hi(3072B)(1), SHARED(1151B)(0)]
// =========================================================================
function buildRoleHead(rootWords, cfg, codeCoreLen, codeAirLen, off) {
  const foldPow = normPow2(cfg.foldPow);
  const queryPow = normPow2(cfg.queryPow);
  const th = (bits) => (bits > 0 ? (1 << (32 - bits)) >>> 0 : 0);
  const ROOT_BYTES = Buffer.concat(rootWords.map(u32le));
  const INIT_ST = sha256(domainHeaderV2(cfg));

  const ops = [
    'DEPTH', 4, 'NUMEQUALVERIFY',
    3, 'PICK', 'SIZE', 'NIP', 32, 'NUMEQUALVERIFY',
    2, 'PICK', 'SIZE', 'NIP', off.pheadLen, 'NUMEQUALVERIFY',
    1, 'PICK', 'SIZE', 'NIP', FP_HALF, 'NUMEQUALVERIFY',
    'DUP', 'SIZE', 'NIP', SHARED_LEN, 'NUMEQUALVERIFY',
  ];

  const frame = ['nf', 'phead', 'fpHi', 'sh'];
  const dep = (name, ex = 0) => {
    const idx = frame.lastIndexOf(name);
    if (idx < 0) throw new Error('HEAD missing frame var: ' + name);
    return (frame.length - 1 - idx) + ex;
  };
  const roll = (name) => {
    const d = dep(name);
    if (d === 1) ops.push('SWAP');
    else if (d === 2) ops.push('ROT');
    else if (d > 0) ops.push(d, 'ROLL');
    const idx = frame.lastIndexOf(name);
    frame.splice(idx, 1);
    frame.push(name);
  };
  const pick = (name, ex = 0) => ops.push(dep(name, ex), 'PICK');
  const pop = (n = 1) => { for (let i = 0; i < n; i++) frame.pop(); };
  const push = (...names) => frame.push(...names);
  const checkSh = (valName, offB, lenB) => {
    roll(valName); pick('sh'); ops.push(offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY'); pop(1);
  };
  const checkShKeep = (valName, offB, lenB) => {
    pick(valName); pick('sh', 1); ops.push(offB, 'SPLIT', 'NIP', lenB, 'SPLIT', 'DROP', 'EQUALVERIFY');
  };

  // 1. Absorb ROOT||NF||CTX, observe rt0, squeeze gamma_lu, beta_lu_hash -> check SHARED!
  ops.push(INIT_ST, B0, 'CAT', ROOT_BYTES, 'CAT'); push('h0');
  roll('h0'); roll('nf'); ops.push('CAT'); pop(2); push('h0');
  roll('h0'); ops.push({raw: ctxCode()}, 'CAT', 'SHA256'); pop(1); push('st');
  roll('phead'); ops.push(32, 'SPLIT'); pop(1); push('rt0', 'phead');
  checkShKeep('rt0', 0, 32);
  roll('st'); roll('rt0'); ops.push(CID.OBS, 'INVOKE'); pop(2); push('st');
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'gLu');
  checkSh('gLu', 96, 24);
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'bLuH');
  checkSh('bLuH', 120, 24);
  checkSh('st', 64, 32);

  // 2. Read HANDOFF_GKR prefix from IN 3
  ops.push(...readPushAt(3, 0, HANDOFF_GKR_BYTES), 32, 'SPLIT', 264, 'SPLIT', 72, 'SPLIT', 'NIP', 24, 'SPLIT', 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
  push('st', 'rRowLu', 'sLeaf', 'gkrCl');

  // 3. Outer Deg-9 ZC
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'aAir');
  checkSh('aAir', 840, 24);
  roll('st');
  ops.push(
    new Uint8Array(0), LOG_ROWS,
    'BEGIN',
      'ROT', CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE',
      3, 'ROLL', 'SWAP', 'CAT', 'ROT', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
  );
  pop(1); push('st', 'tau');
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'betaLu');
  checkShKeep('betaLu', 864, 24);
  roll('phead'); ops.push(24, 'SPLIT'); pop(1); push('uZc', 'phead');
  roll('st'); pick('uZc'); ops.push(CID.OBS, 'INVOKE'); pop(1); push('st');
  roll('sLeaf'); ops.push(CID.UNP_EF, 'INVOKE');
  pick('betaLu', 2); ops.push(CID.UNP_EF, 'INVOKE', CID.MULE, 'INVOKE');
  pick('uZc', 2); ops.push(CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  pop(1); push('cl0', 'cl1', 'cl2');

  ops.push(LOG_ROWS); push('nRd');
  roll('nRd'); roll('phead'); roll('st'); roll('cl0'); roll('cl1'); roll('cl2');
  ops.push(CID.SC_DEG9, 'INVOKE');
  pop(6); push('phead', 'st', 'cl0', 'cl1', 'cl2', 'rZc');
  checkShKeep('rZc', 576, 264);

  roll('phead'); ops.push(1536, 'SPLIT'); pop(1); push('colB', 'phead');
  roll('st'); pick('colB'); ops.push(CID.OBS, 'INVOKE'); pop(1); push('st');
  roll('phead'); ops.push(24, 'SPLIT'); pop(1); push('vGZc', 'phead');
  roll('st'); pick('vGZc'); ops.push(CID.OBS, 'INVOKE'); pop(1); push('st');

  // Read AUX96_ALFW from IN 2 ONCE: airV(24) || leafV(24) || lo128(24) || witPart(24)!
  ops.push(...readPushAt(2, pushPrefix(codeAirLen).length + codeAirLen, AUX_IN2_LEN), 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT');
  push('airV', 'leafV', 'lo128', 'witPart');

  // Verify ZC terminal: cl == eq(tau, rZc)*airV + betaLu*eq(rRowLu, rZc)*leafV + vGZc
  roll('tau'); pick('rZc'); ops.push(CID.EVAL_EQ, 'INVOKE', CID.UNPK_SK, 'INVOKE'); pop(1); push('e0', 'e1', 'e2');
  roll('e0'); roll('e1'); roll('e2'); roll('airV'); ops.push(CID.UNP_EF, 'INVOKE', CID.MULE, 'INVOKE');
  pop(4); push('t0', 't1', 't2');
  roll('rRowLu'); roll('rZc'); ops.push(CID.EVAL_EQ, 'INVOKE', CID.UNPK_SK, 'INVOKE'); pop(2); push('l0', 'l1', 'l2');
  roll('l0'); roll('l1'); roll('l2'); roll('leafV'); ops.push(CID.UNP_EF, 'INVOKE', CID.MULE, 'INVOKE');
  pop(4); push('ml0', 'ml1', 'ml2');
  roll('betaLu'); ops.push(CID.UNP_EF, 'INVOKE', CID.MULE, 'INVOKE');
  pop(4); push('u0', 'u1', 'u2');
  roll('t0'); roll('t1'); roll('t2'); roll('u0'); roll('u1'); roll('u2'); ops.push(CID.ADDE, 'INVOKE');
  pop(6); push('s0', 's1', 's2');
  pick('vGZc'); ops.push(CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE', CID.PK_EF, 'INVOKE');
  pop(3); push('expCl');
  roll('cl0'); roll('cl1'); roll('cl2'); ops.push(CID.PK_EF, 'INVOKE'); pop(3); push('gotCl');
  roll('expCl'); roll('gotCl'); ops.push('EQUALVERIFY'); pop(2);

  // 4. Combine claims into initial WHIR claim
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'gCol');
  checkShKeep('gCol', 888, 24);
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'eta');
  checkShKeep('eta', 912, 24);

  roll('colB'); roll('gCol'); ops.push(CID.UNPF_FAST, 'INVOKE', CID.COLSK, 'INVOKE', CID.HORNER_BLOB_CANON, 'INVOKE');
  pop(2); push('colH');
  roll('gkrCl'); ops.push(CID.UNP_EF, 'INVOKE'); pop(1); push('w0', 'w1', 'w2');
  for (const termName of ['vGZc', 'uZc', 'colH']) {
    roll('w0'); roll('w1'); roll('w2'); pick('eta');
    ops.push(CID.UNPF_FAST, 'INVOKE', CID.MULE, 'INVOKE');
    roll(termName); ops.push(CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
    pop(4); push('w0', 'w1', 'w2');
  }
  roll('eta'); ops.push('DROP'); pop(1);

  // 5. WHIR Round 0
  ops.push(th(foldPow[0]), K0); push('th0', 'k0');
  roll('th0'); roll('k0'); roll('phead'); roll('st'); roll('w0'); roll('w1'); roll('w2');
  ops.push(CID.SC_DEG2, 'INVOKE'); pop(7); push('phead', 'st', 'w0', 'w1', 'w2', 'a0');
  checkSh('a0', 144, 144);
  roll('phead'); ops.push(32, 'SPLIT'); pop(1); push('rt1', 'phead');
  checkShKeep('rt1', 32, 32);
  roll('st'); roll('rt1'); ops.push(CID.OBS, 'INVOKE'); pop(2); push('st');
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'ood0');
  checkSh('ood0', 936, 24);
  roll('phead'); ops.push(24, 'SPLIT'); pop(1); push('oodVal', 'phead');
  roll('st'); pick('oodVal'); ops.push(CID.OBS, 'INVOKE'); pop(1); push('st');
  if (queryPow[0] > 0) {
    roll('phead'); ops.push(8, 'SPLIT'); pop(1); push('qn0', 'phead');
    roll('st'); roll('qn0'); ops.push(th(queryPow[0]), CID.CHK_POW, 'INVOKE'); pop(2); push('st');
  }
  roll('st'); ops.push(Q0, 1 << TREE0_H);
  pick('sh', 2); ops.push(984, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', ...unpackQChecked(Q0), CID.SQZ_Q_VERIFY, 'INVOKE');
  pop(1); push('st');
  roll('st'); ops.push(CID.SQZ_EF, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(1); push('st', 'gam0');
  checkShKeep('gam0', 960, 24);
  roll('w0'); roll('w1'); roll('w2');
  roll('oodVal'); ops.push(CID.UNP_EF, 'INVOKE'); pop(1); push('ov0', 'ov1', 'ov2');
  roll('gam0'); ops.push(CID.UNPF_FAST, 'INVOKE', CID.MULE, 'INVOKE', CID.ADDE, 'INVOKE');
  ops.push(...readPushAt(4, 0, OUT_T0_A_LEN), 24, 'SPLIT', 'DROP', CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  ops.push(...readPushAt(5, 0, OUT_T0_B_LEN), CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  pop(7); push('w0', 'w1', 'w2');

  // 6. WHIR Round 1
  ops.push(th(foldPow[1]), K1); push('th1', 'k1');
  roll('th1'); roll('k1'); roll('phead'); roll('st'); roll('w0'); roll('w1'); roll('w2');
  ops.push(CID.SC_DEG2, 'INVOKE'); pop(7); push('phead', 'st', 'w0', 'w1', 'w2', 'a1');
  checkSh('a1', 288, 96);
  // Observe a_final (6,144 B) = fp_lo(IN 2) || fp_hi(own stack)!
  ops.push(...readPushAt(2, pushPrefix(codeAirLen).length + codeAirLen + pushPrefix(AUX_IN2_LEN).length + AUX_IN2_LEN, FP_HALF));
  pick('fpHi', 1); ops.push('CAT'); push('aFin');
  roll('st'); roll('aFin'); ops.push(CID.OBS, 'INVOKE'); pop(2); push('st');
  ops.push(0, M_FINAL); push('thF', 'mF');
  roll('thF'); roll('mF'); roll('phead'); roll('st'); roll('w0'); roll('w1'); roll('w2');
  ops.push(CID.SC_DEG2, 'INVOKE'); pop(7); push('phead', 'st', 'w0', 'w1', 'w2', 'aF');
  checkSh('aF', 384, 192);
  if (queryPow[1] > 0) {
    roll('phead'); ops.push(8, 'SPLIT', 'SIZE', 'NIP', 'NOT', 'VERIFY'); pop(1); push('qn1');
    roll('st'); roll('qn1'); ops.push(th(queryPow[1]), CID.CHK_POW, 'INVOKE'); pop(2); push('st');
  } else {
    roll('phead'); ops.push('SIZE', 'NIP', 'NOT', 'VERIFY'); pop(1);
  }
  roll('st'); ops.push(Q1, 1 << TREE1_H);
  pick('sh', 2); ops.push(1080, 'SPLIT', 'NIP', ...unpackQChecked(Q1), CID.SQZ_Q_VERIFY, 'INVOKE', 'DROP');
  pop(1);

  // 7. W_final = witPart(IN 2/3) + AUX24_MASK(IN 1) + gamma0*OOD0 + T0_A.sumW(IN 4) + T0_B.sumW(IN 6)!
  //    aFinalVal = lo128(IN 2) + alpha_fin[7] * EVAL_FINAL_MLE(fp_hi, alpha_fin[0..6])!
  roll('witPart'); ops.push(CID.UNP_EF, 'INVOKE'); pop(1); push('wf0', 'wf1', 'wf2');
  roll('wf0'); roll('wf1'); roll('wf2');
  ops.push(...readPushAt(1, pushPrefix(codeCoreLen).length + codeCoreLen, 24), CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  pick('sh', 0); ops.push(936, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP');
  pick('sh', 1); ops.push(288, 'SPLIT', 'NIP', 288, 'SPLIT', 'DROP', CID.EVAL_EQ_POW_EF, 'INVOKE');
  pick('sh', 3); ops.push(960, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNPF_FAST, 'INVOKE', CID.MULE, 'INVOKE', CID.ADDE, 'INVOKE');
  ops.push(...readPushAt(4, 0, OUT_T0_A_LEN), 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  ops.push(...readPushAt(6, 0, OUT_T1_A_LEN), 24, 'SPLIT', 'DROP', CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  pop(3); push('wf0', 'wf1', 'wf2');

  // Compute hi128 = EVAL_FINAL_MLE(fp_hi, alpha_fin[0..168]), combine lo128 + alpha_fin[7] * hi128!
  roll('fpHi'); pick('sh'); ops.push(384, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP', CID.EVAL_FINAL_MLE, 'INVOKE');
  pop(1); push('hi0', 'hi1', 'hi2');
  roll('hi0'); roll('hi1'); roll('hi2');
  roll('sh'); ops.push(552, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNPF_FAST, 'INVOKE', CID.MULE, 'INVOKE');
  pop(4); push('t0', 't1', 't2');
  roll('t0'); roll('t1'); roll('t2');
  roll('lo128'); ops.push(CID.UNP_EF, 'INVOKE', CID.ADDE, 'INVOKE');
  pop(4); push('fv0', 'fv1', 'fv2');

  roll('wf0'); roll('wf1'); roll('wf2'); roll('fv0'); roll('fv1'); roll('fv2');
  ops.push(CID.MULE, 'INVOKE', CID.PK_EF, 'INVOKE'); pop(6); push('expW');
  roll('w0'); roll('w1'); roll('w2'); ops.push(CID.PK_EF, 'INVOKE'); pop(3); push('gotW');
  roll('expW'); roll('gotW'); ops.push('EQUALVERIFY'); pop(2);

  if (frame.length !== 0) throw new Error('HEAD leftover frame: ' + frame.join(','));
  ops.push('DEPTH', 'NOT', 'VERIFY', 1);
  return asm(...ops);
}

// =========================================================================
// ROLE 54: CODE_CORE + W0_MASK + t0_sibs_p2 (IN 1)
//   Stack in: [codeCoreBlob(2), AUX24_MASK(1), t0_sibs_p2(0)]
// =========================================================================
function buildRoleW0(off) {
  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'SIZE', T0_SIB_SPLIT[2] * 32, 'NUMEQUALVERIFY', 'DROP',
    'NIP',                                                  // [AUX24_MASK(0)]
    'DUP', 'SIZE', 'NIP', 24, 'NUMEQUALVERIFY',
    ...readShared(off),                                     // [AUX24(1), SH(0)]
    'DUP', 144, 'SPLIT', 'NIP', 432, 'SPLIT', 'DROP',       // z (432 B)
    1, 'PICK', 576, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',   // r_zc (264 B)
    2, 'PICK', 912, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // eta (24 B)
    3, 'PICK', 864, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // beta_lu (24 B)
    ...readPushAt(3, 0, HANDOFF_GKR_BYTES),                 // HANDOFF_GKR (1,520 B)
    CID.EVAL_W0_V2, 'INVOKE',
    'NIP', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// =========================================================================
// ROLE 55: CODE_AIR + lo128 = EVAL_FINAL_MLE(fp_lo, alpha_fin[0..6]) (IN 2)
//   Stack in: [codeAirBlob(2), AUX96_ALFW(1), fp_lo(3072B)(0)]
// =========================================================================
const CORE_RESERVED_IDS = [
  ...Object.values(CID), ROLE_HEAD, ROLE_W0, ROLE_AIR, ROLE_GKR, ROLE_T0, ROLE_T1, 98, 99, -1, -2, -3,
];

function buildCodeAirFullBlob(rootWords) {
  const rawAir = buildAirV2RawBlob(rootWords);
  const cAir = compactProgramV2(rawAir, {
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    pinnedIds: new Set([...CORE_RESERVED_IDS, AID.AIR_LEAF_MAIN]),
    frozenOrigIds: new Set([
      AID.SUB_PK, AID.SUB_RAW, AID.ADD_PK, AID.ONE_M_PK, AID.FINISH_N, AID.FINISH_D,
      AID.RECON_A, AID.RECON_B, AID.COMBINE4_PK, AID.ENC4_PK, AID.ENC5_PK,
    ]),
    mode: 'density',
    minSave: 4,
  });
  return cAir.bytecode;
}

function buildRoleAir(off, hAir) {
  return asm(
    'DEPTH', 4, 'NUMEQUALVERIFY',
    'SIZE', T0_SIB_SPLIT[4] * 32, 'NUMEQUALVERIFY', 'DROP', // t0_sibs_p4 (verified on IN 5)
    'DUP', 'SIZE', 'NIP', FP_HALF, 'NUMEQUALVERIFY',
    'OVER', 'SIZE', 'NIP', AUX_IN2_LEN, 'NUMEQUALVERIFY',   // [codeAir(2), AUX96(1), fp_lo(0)]
    'TOALTSTACK',                                           // alt: [fp_lo] | [codeAir(1), AUX96(0)]
    'OVER', 'SHA256', hAir, 'EQUALVERIFY',
    'SWAP', 98, 'DEFINE',                                   // [AUX96(0)]
    72, 'SPLIT', 'DROP',                                    // [AUX72_ALF(0)] (bytes 72..96 = witPart verified on IN 3!)
    ...readShared(off),                                     // [AUX72(1), SH(0)]
    // 1. Verify lo128 = EVAL_FINAL_MLE(fp_lo, alpha_fin[0..168])
    'FROMALTSTACK',                                         // [AUX72(2), SH(1), fp_lo(0)]
    'OVER', 384, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    CID.EVAL_FINAL_MLE, 'INVOKE', CID.PK_EF, 'INVOKE',      // [AUX72(2), SH(1), lo128(0)]
    'TOALTSTACK',                                           // alt: [lo128] | [AUX72(1), SH(0)]
    // 2. Verify airV || leafV via CODE_AIR(98)
    'DUP', 576, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP',       // r_zc
    0, 'INPUTBYTECODE', off.phOff + off.colOffInHead, 'SPLIT', 'NIP', 1536, 'SPLIT', 'DROP', // col
    0, 'INPUTBYTECODE', 1, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP', // nf
    3, 'PICK', 840, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // alpha_air
    4, 'PICK', 96, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',     // gamma_lu
    5, 'PICK', 120, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // beta_lu_hash
    ...readPushAt(3, 0, HANDOFF_GKR_BYTES),
    296, 'SPLIT', 'NIP', 72, 'SPLIT',
    24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    98, 'INVOKE',                                           // [AUX72(3), SH(2), airV(1), leafV(0)]
    'CAT', 'FROMALTSTACK', 'CAT',                           // airV || leafV || lo128
    'NIP', 'EQUALVERIFY',
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// =========================================================================
// ROLE 56: GKR4-ZK + witPart verification (IN 3)
//   Stack in: [HANDOFF_GKR(1520B)(2), gkr4_proof(7272B)(1), codeGkrBlob(0)]
// =========================================================================
function buildCodeGkrFullBlob() {
  const rawGkr = buildGkr4ZkRawBlob();
  const cGkr = compactProgramV2(rawGkr, {
    globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
    localOneBytePool: LOCAL_ONE_BYTE_POOL,
    pinnedIds: new Set([...CORE_RESERVED_IDS, GKID.GKR4_ZK_MAIN]),
    frozenOrigIds: new Set([GKID.ADD_FRAC, GKID.LERP_PK, GKID.SC_DEG5_LOOP, GKID.SC_DEG9_ONE, GKID.EVAL_EQ_PK51]),
    mode: 'density',
    minSave: 4,
  });
  return cGkr.bytecode;
}

function buildRoleGkr(off, hGkr, codeAirLen) {
  // Compute witPart = (1 - z[0]) * eq(r_zc, z[1..12]) * colW(gamma_col, z[12..18]) and check == AUX96[72..96] on IN 2!
  const witOps = [];
  const f = ['sh'];
  const dep = (n, ex = 0) => (f.length - 1 - f.lastIndexOf(n)) + ex;
  const roll = (n) => {
    const d = dep(n);
    if (d === 1) witOps.push('SWAP');
    else if (d === 2) witOps.push('ROT');
    else if (d > 0) witOps.push(d, 'ROLL');
    f.splice(f.lastIndexOf(n), 1); f.push(n);
  };
  const pick = (n, ex = 0) => witOps.push(dep(n, ex), 'PICK');
  const pop = (k = 1) => { for (let i = 0; i < k; i++) f.pop(); };
  const push = (...ns) => f.push(...ns);

  pick('sh'); witOps.push(144, 'SPLIT', 'NIP', 432, 'SPLIT', 'DROP'); push('z');
  witOps.push(1); push('cw');
  pick('sh'); witOps.push(888, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNP_PK_CANON, 'INVOKE'); push('gp');
  for (let b = 0; b < LOG_COLS; b++) {
    pick('z'); witOps.push((12 + b) * 24, CID.GET_PK17, 'INVOKE'); push('zb');
    roll('cw'); roll('gp'); roll('zb');
    witOps.push(
      'DUP', 2, 'PICK', CID.MULE_PK, 'INVOKE', 'SWAP', 'SUB', CID.P_PK, 'INVOKE', 'ADD', '1ADD',
      'ROT', CID.MULE_PK, 'INVOKE', 'SWAP',
      ...(b < LOG_COLS - 1 ? ['DUP', CID.MULE_PK, 'INVOKE'] : ['DROP']),
    );
    pop(3);
    if (b < LOG_COLS - 1) push('cw', 'gp'); else push('cw');
  }
  roll('sh'); witOps.push(576, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP'); pop(1); push('rZcB');
  roll('rZcB'); pick('z'); witOps.push(24, 'SPLIT', 'NIP', 264, 'SPLIT', 'DROP', CID.EVAL_EQ, 'INVOKE'); pop(1); push('eqZc');
  roll('z'); witOps.push(0, CID.GET_PK17, 'INVOKE', CID.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', CID.CANON17, 'INVOKE'); pop(1); push('omZ0');
  roll('omZ0'); roll('eqZc'); witOps.push(CID.MULE_PK, 'INVOKE'); pop(2); push('wp');
  roll('wp'); roll('cw'); witOps.push(CID.MULE_PK, 'INVOKE', CID.PK17_TO_24, 'INVOKE'); pop(2);
  witOps.push(
    ...readPushAt(2, pushPrefix(codeAirLen).length + codeAirLen, AUX_IN2_LEN),
    72, 'SPLIT', 'NIP', 'EQUALVERIFY',
  );

  return asm(
    'DEPTH', 3, 'NUMEQUALVERIFY',
    'DUP', 'SHA256', hGkr, 'EQUALVERIFY',
    99, 'DEFINE',                                           // [HANDOFF_GKR(1), gkr4_proof(0)]
    ...readShared(off),                                     // [HANDOFF(2), proof(1), SH(0)]
    'DUP', 'TOALTSTACK',                                    // alt: [SH]
    'DUP', 64, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',         // st_before_gkr
    'ROT',
    2, 'ROLL', 912, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',    // eta(24)
    99, 'INVOKE',
    'EQUALVERIFY',
    'FROMALTSTACK',                                         // [SH]
    ...witOps,
    'DEPTH', 'NOT', 'VERIFY', 1,
  );
}

// =========================================================================
// ROLE 57: TREE-0 FOLD0 (IN 4: sumS_A + sumW_A) & FOLD1 + 4-BUF MERKLE (IN 5: sumS_B ONLY!)
//   IN 4 stack: [OUT_T0_A(400B)(2), t0_leaves_0(5808B)(1), t0_sibs_p1(3360B)(0)]
//   IN 5 stack: [OUT_T0_B(24B)(3), t0_leaves_1(4224B)(2), t0_sib_cnt(2B)(1), t0_sibs_p0(4896B)(0)]
// =========================================================================
function buildRoleTree0Clean(off, codeCoreLen, codeAirLen, codeFinLen) {
  const t0P1Start = pushPrefix(OUT_T0_A_LEN).length + OUT_T0_A_LEN + pushPrefix(T0_A * LEAF0_BYTES).length + T0_A * LEAF0_BYTES;
  const t0P2Start = pushPrefix(codeCoreLen).length + codeCoreLen + pushPrefix(24).length + 24;
  const t0P3Start = pushPrefix(OUT_T1_A_LEN).length + OUT_T1_A_LEN
    + pushPrefix(T1_A * LEAF1_BYTES).length + T1_A * LEAF1_BYTES
    + pushPrefix(codeFinLen).length + codeFinLen
    + pushPrefix(T1_SIB_SPLIT[1] * 32).length + T1_SIB_SPLIT[1] * 32;
  const t0P4Start = pushPrefix(codeAirLen).length + codeAirLen
    + pushPrefix(AUX_IN2_LEN).length + AUX_IN2_LEN
    + pushPrefix(FP_HALF).length + FP_HALF;

  const unpackNextBuf = (cap) => [
    cap, 'FROMALTSTACK', 'DUP', cap, 'MIN',
    'SWAP', 'OVER', 'SUB', 'TOALTSTACK',
    CID.UNPACK_SIBS_BUF, 'INVOKE',
  ];

  return asm(
    'INPUTINDEX', 4, 'NUMEQUAL', 'IF',
      // === IN 4: T0-fold0 (slots 0..T0_A-1, single-pass sumS_A + sumW_A!) ===
      'DEPTH', 3, 'NUMEQUALVERIFY',
      'SIZE', T0_SIB_SPLIT[1] * 32, 'NUMEQUALVERIFY', 'DROP',
      'DUP', 'SIZE', 'NIP', T0_A * LEAF0_BYTES, 'NUMEQUALVERIFY',
      'OVER', 'SIZE', 'NIP', OUT_T0_A_LEN, 'NUMEQUALVERIFY',
      ...readShared(off),                                   // [OUT_A(2), leaves0(1), SH(0)]
      'DUP', 984, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', ...unpackQChecked(Q0),
      'SWAP', 'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T0_A, 'MIN',
      'DUP', 2, 'LSHIFTNUM', 'ROT', 'SWAP', 'SPLIT', 'DROP',
      'OVER', LEAF0_BYTES, 'MUL', 5, 'ROLL', 'SWAP', 'SPLIT',
      'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
      new Uint8Array(0), 'OVER',
      'BEGIN',
        'DUP', 'SIZE', 'NIP', 'IF',
          LEAF0_BYTES, 'SPLIT', 'SWAP', 'SHA256', 'ROT', 'SWAP', 'CAT', 'SWAP', 0,
        'ELSE', 1, 'ENDIF',
      'UNTIL', 'DROP',
      T0_A, 4, 'PICK', 'SUB', 5, 'LSHIFTNUM', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'CAT', 'ELSE', 'DROP', 'ENDIF',
      6, 'PICK', 48, 'SPLIT', 'NIP', 'EQUALVERIFY',
      // Stack: [OUT_A(5), SH(4), pos0(3), nAct(2), qSlice(1), actLeaves(0)]
      W29_INV, 6, CID.MK_POW, 'INVOKE',
      -1, 'TOALTSTACK',
      7, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', CID.POW23, 'INVOKE', COSET_G_INV, 'MUL', P, 'MOD',
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      new Uint8Array(0), 'TOALTSTACK',
      7, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', 'DUP', 'IF', 1 << TREE0_H, 'SWAP', 'SUB', 'ENDIF',
        CID.POW23, 'INVOKE',
        ...Array.from({length: K0}, () => ['DUP', 'MUL', P, 'MOD']).flat(),
        COSET_G64, 'MUL', P, 'MOD',
        9, 'NUM2BIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      '2DROP', '2DROP', '2DROP',
      'FROMALTSTACK', 'ROT', 'DROP', 'SWAP',                // [OUT_A(5), SH(4), pos0(3), nAct(2), uBlob(1), actLeaves(0)]
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        'SIZE', LEAF0_BYTES, 'SUB', 'SPLIT', 512, 'SPLIT', 'DROP',
        'FROMALTSTACK',
        'ROT', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',                       // alt is EMPTY!
      'DEPTH', 2, 'SUB', 'PICK', 144, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP',
      24, 'SPLIT', 'SWAP', CID.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      24, 'SPLIT', 'SWAP', CID.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', CID.UNP_EF, 'INVOKE', CID.COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      -1, 'TOALTSTACK',
      'BEGIN',
        15, 'ROLL', 15, 'ROLL', CID.FOLD_T0_BASE_K6, 'INVOKE',
        CID.CANON17, 'INVOKE', 'TOALTSTACK',
        14, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      15, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      // Stack (5 items, bottom 0..4): [OUT_A(0), SH(1), pos0(2), nAct(3), uBlob(4)] | alt: [-1, fold_0..fold_{k-1}]
      // Pop fold_{k-1}..fold_0 onto main (fold_0 on top!), then compute eq_{k-1}..eq_0 right above them!
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
      // Base 0..4 still at bottom: OUT_A(0), SH(1), pos0(2), nAct(3), uBlob(4), then fold_{k-1}..fold_0!
      'DEPTH', 5, 'SUB', 'PICK', 'TOALTSTACK',              // alt: [uBlob]
      'DEPTH', 2, 'SUB', 'PICK', 288, 'SPLIT', 'NIP', 288, 'SPLIT', 'DROP', CID.PREP_EQ2, 'INVOKE',
      'FROMALTSTACK', -1, 'TOALTSTACK',                     // alt: [-1] | top: [..., quads(24), uBlob(0)]
      'BEGIN',
        9, 'SPLIT', 'TOALTSTACK',
        'BIN2NUM', M1 / 2, 'SWAP', CID.EVAL_EQ_POW_BASE, 'INVOKE',
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL', 'DROP',
      ...Array.from({length: M1}, () => '2DROP'),           // drop 24 quads -> [base(0..4), fold_{k-1}..fold_0]
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP', // [base(0..4), fold_{k-1}..fold_0, eq_{k-1}..eq_0]
      'DEPTH', 4, 'SUB', 'PICK',                            // k = nAct (bottom idx 3)
      'DEPTH', 2, 'SUB', 'PICK', 960, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNP_PK_CANON, 'INVOKE', // g0
      'DEPTH', 3, 'SUB', 'PICK',                            // pos0 (bottom idx 2)
      ...weightedSumRev2Zero,                               // -> [OUT_A(0), SH(1), pos0(2), nAct(3), uBlob(4), accS(5), accW(6)]
      CID.PK17_TO_24, 'INVOKE',
      6, 'PICK', 24, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', 'EQUALVERIFY', // accW == OUT_A[24..48]!
      INV_64, 'MUL', CID.CANON17, 'INVOKE', CID.PK17_TO_24, 'INVOKE',
      5, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',        // accS == OUT_A[0..24]!
      '2DROP', '2DROP', 'DROP',
      'DEPTH', 'NOT', 'VERIFY', 1,
    'ELSE',
      // === IN 5: T0-fold1 (slots T0_A..u0-1, sumS_B ONLY!) + Unsharded 4-Buf T0-Merkle(23)! ===
      'DEPTH', 4, 'NUMEQUALVERIFY',
      3, 'PICK', 'SIZE', 'NIP', OUT_T0_B_LEN, 'NUMEQUALVERIFY',
      2, 'PICK', 'SIZE', 'NIP', T0_B * LEAF0_BYTES, 'NUMEQUALVERIFY',
      1, 'PICK', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY',
      ...readShared(off),                                   // [OUT_B(4), leaves1(3), sibCnt2B(2), p0(1), SH(0)]
      // 1. Unpack & zero-pad verify all 5 sibling buffers (p0:IN5, p1:IN4, p2:IN1, p3:IN6, p4:IN2)
      // Stack: [OUT_B(4), leaves1(3), sibCnt2B(2), p0(1), SH(0)]
      2, 'ROLL', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM', 'TOALTSTACK', // alt: [rem] | [OUT_B(3), leaves1(2), p0(1), SH(0)]
      'SWAP', ...unpackNextBuf(T0_SIB_SPLIT[0] * 32),       // [OUT_B, leaves1, SH, s0]
      ...readPushAt(4, t0P1Start, T0_SIB_SPLIT[1] * 32), ...unpackNextBuf(T0_SIB_SPLIT[1] * 32),
      ...readPushAt(1, t0P2Start, T0_SIB_SPLIT[2] * 32), ...unpackNextBuf(T0_SIB_SPLIT[2] * 32),
      ...readPushAt(6, t0P3Start, T0_SIB_SPLIT[3] * 32), ...unpackNextBuf(T0_SIB_SPLIT[3] * 32),
      ...readPushAt(2, t0P4Start, T0_SIB_SPLIT[4] * 32), ...unpackNextBuf(T0_SIB_SPLIT[4] * 32),
      'FROMALTSTACK', 'NOT', 'VERIFY',                      // totalSibBytes <= 355*32!
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt: [s4, s3, s2, s1, s0]!
      // 2. Unpack q0Uniq & pos0; hash active leaves1; MERKLE_PRUNED_N(rt0, 23, layerBlob, s0..s4, 5)!
      'DUP', 984, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', ...unpackQChecked(Q0),
      'OVER', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T0_A, 'SUB', 0, 'MAX',
      'DUP', LEAF0_BYTES, 'MUL', 5, 'ROLL', 'SWAP', 'SPLIT',
      'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
      new Uint8Array(0), 'OVER',
      'BEGIN',
        'DUP', 'SIZE', 'NIP', 'IF',
          LEAF0_BYTES, 'SPLIT', 'SWAP', 'SHA256', 'ROT', 'SWAP', 'CAT', 'SWAP', 0,
        'ELSE', 1, 'ENDIF',
      'UNTIL', 'DROP',
      ...readPushAt(4, 0, OUT_T0_A_LEN), 48, 'SPLIT', 'NIP',
      5, 'PICK', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T0_A, 'MIN', 5, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'SWAP', 'CAT',
      new Uint8Array(0), 5, 'PICK', 'ROT',
      'BEGIN',
        32, 'SPLIT', 'TOALTSTACK', 'SWAP', 4, 'SPLIT', 'TOALTSTACK',
        'SWAP', 'CAT', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', '2DROP',
      5, 'PICK', 32, 'SPLIT', 'DROP', TREE0_H, 'ROT',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 5,
      CID.MERKLE_PRUNED_N, 'INVOKE',
      3, 'ROLL', 'DUP', 'SIZE', 'NIP', 3, 'PICK', 2, 'LSHIFTNUM', 'SUB', 'SPLIT', 'NIP',
      'SWAP',
      // Stack: [OUT_B(5), SH(4), pos0(3), nAct(2), qSlice(1), actLeaves(0)]
      2, 'PICK', 'NOT', 'IF',
        '2DROP', '2DROP', 'DROP', 0, 24, 'NUM2BIN', 'EQUALVERIFY', 1,
      'ELSE',
        // Fold ONLY (sumS_B! sumW_B is verified on IN 6!)
        W29_INV, 6, CID.MK_POW, 'INVOKE',
        -1, 'TOALTSTACK',
        7, 'PICK',
        'BEGIN',
          4, 'SPLIT', 'TOALTSTACK',
          B0, 'CAT', 'BIN2NUM', CID.POW23, 'INVOKE', COSET_G_INV, 'MUL', P, 'MOD',
          'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
          'SIZE', 'NOT',
        'UNTIL', 'DROP',
        '2DROP', '2DROP', '2DROP', 'NIP',                   // [OUT_B(4), SH(3), pos0(2), nAct(1), actLeaves(0)]
        new Uint8Array(0), 'SWAP',
        'BEGIN',
          'SIZE', LEAF0_BYTES, 'SUB', 'SPLIT', 512, 'SPLIT', 'DROP',
          'FROMALTSTACK',
          'ROT', 'SIZE', 'NOT',
        'UNTIL',
        'DROP', 'FROMALTSTACK', 'DROP',
        'DEPTH', 2, 'SUB', 'PICK', 144, 'SPLIT', 'NIP', 144, 'SPLIT', 'DROP',
        24, 'SPLIT', 'SWAP', CID.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
        24, 'SPLIT', 'SWAP', CID.UNP_EF, 'INVOKE', ...pk17, 'SWAP',
        'BEGIN',
          24, 'SPLIT', 'TOALTSTACK', CID.UNP_EF, 'INVOKE', CID.COLSK, 'INVOKE',
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL', 'DROP',
        -1, 'TOALTSTACK',
        'BEGIN',
          15, 'ROLL', 15, 'ROLL', CID.FOLD_T0_BASE_K6, 'INVOKE',
          CID.CANON17, 'INVOKE', 'TOALTSTACK',
          14, 'PICK', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        15, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
        // Stack (4 items, bottom 0..3): [OUT_B(0), SH(1), pos0(2), nAct(3)] | alt: [-1, fold_0..fold_{k-1}]
        'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
        'DEPTH', 4, 'SUB', 'PICK',                          // nAct (bottom idx 3)
        T0_A,                                               // sLo = T0_A
        'DEPTH', 2, 'SUB', 'PICK', 960, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNP_PK_CANON, 'INVOKE', // g0
        'DEPTH', 3, 'SUB', 'PICK',                          // pos0 (bottom idx 2)
        ...weightedSumRev,
        INV_64, 'MUL', CID.CANON17, 'INVOKE', CID.PK17_TO_24, 'INVOKE',
        4, 'ROLL', 'EQUALVERIFY',
        '2DROP', 'DROP',
        'DEPTH', 'NOT', 'VERIFY', 1,
      'ENDIF',
    'ENDIF',
  );
}

// =========================================================================
// ROLE 58: TREE-1 FOLD0 + CODE_FIN + T0_B sumW_B (IN 6) & FOLD1 + 2-BUF MERKLE (IN 7)
//   IN 6 stack: [OUT_T1_A(248B)(4), t1_leaves_0(2800B)(3), codeFinBlob(2648B)(2), t1_sibs_p1(1792B)(1), t0_sibs_p3(1888B)(0)]
//   IN 7 stack: [t1_leaves_1(2800B)(2), t1_sib_cnt(2B)(1), t1_sibs_p0(6784B)(0)]
// =========================================================================
function buildRoleTree1(off, codeAirLen, codeFinLen, hFin) {
  const finBlobStart = pushPrefix(OUT_T1_A_LEN).length + OUT_T1_A_LEN
    + pushPrefix(T1_A * LEAF1_BYTES).length + T1_A * LEAF1_BYTES;
  const t1P1Start = finBlobStart + pushPrefix(codeFinLen).length + codeFinLen;

  return asm(
    'INPUTINDEX', 6, 'NUMEQUAL', 'IF',
      // === IN 6: T1-fold0 (slots 0..T1_A-1) + CODE_FIN define + T0_B sumW_B! ===
      'DEPTH', 5, 'NUMEQUALVERIFY',
      'SIZE', T0_SIB_SPLIT[3] * 32, 'NUMEQUALVERIFY', 'DROP',
      'SIZE', T1_SIB_SPLIT[1] * 32, 'NUMEQUALVERIFY', 'DROP',
      'DUP', 'SHA256', hFin, 'EQUALVERIFY',
      -2, 'DEFINE', -2, 'INVOKE',                           // defines PACK_FP_64, PACK_FP, FINAL_EVAL!
      'DUP', 'SIZE', 'NIP', T1_A * LEAF1_BYTES, 'NUMEQUALVERIFY',
      'OVER', 'SIZE', 'NIP', OUT_T1_A_LEN, 'NUMEQUALVERIFY',
      ...readShared(off),                                   // [OUT_T1_A(2), leaves0(1), SH(0)]

      // A. Verify T0_B sumW_B == OUT_T1_A[0..24] (Tree-0 slots T0_A..u0-1, direct W23 -> ZERO squarings!)
      'DUP', 984, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', ...unpackQChecked(Q0), // [OUT(4), leaves0(3), SH(2), q0Uniq(1), pos0(0)]
      'OVER', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T0_A, 'SUB', 0, 'MAX', // nAct0B
      'DUP', 'NOT', 'IF',
        '2DROP', 'DROP',
        2, 'PICK', 24, 'SPLIT', 'DROP', 0, 24, 'NUM2BIN', 'EQUALVERIFY',
      'ELSE',
        'ROT', 'DUP', 'SIZE', 'NIP', 2, 'PICK', 2, 'LSHIFTNUM', 'SUB', 'SPLIT', 'NIP', // [OUT(5), leaves0(4), SH(3), pos0(2), nAct0B(1), q0Slice(0)]
        W23, 6, CID.MK_POW, 'INVOKE',
        new Uint8Array(0), 'TOALTSTACK',
        6, 'PICK',
        'BEGIN',
          4, 'SPLIT', 'TOALTSTACK',
          B0, 'CAT', 'BIN2NUM', CID.POW23, 'INVOKE',
          COSET_G64, 'MUL', P, 'MOD',
          9, 'NUM2BIN',
          'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'CAT', 'TOALTSTACK',
          'SIZE', 'NOT',
        'UNTIL', 'DROP',
        '2DROP', '2DROP', '2DROP', 'DROP',                  // drop q0Slice -> [OUT(4), leaves0(3), SH(2), pos0(1), nAct0B(0)] | alt: [uBlob]
        2, 'PICK', 288, 'SPLIT', 'NIP', 288, 'SPLIT', 'DROP', CID.PREP_EQ2, 'INVOKE',
        'FROMALTSTACK', -1, 'TOALTSTACK',
        'BEGIN',
          9, 'SPLIT', 'TOALTSTACK',
          'BIN2NUM', M1 / 2, 'SWAP', CID.EVAL_EQ_POW_BASE, 'INVOKE',
          'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
          'SIZE', 'NOT',
        'UNTIL', 'DROP',
        ...Array.from({length: M1}, () => '2DROP'),         // [OUT(0), leaves0(1), SH(2), pos0(3), nAct0B(4)] | alt: [-1, eq_0..eq_{k-1}]
        'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
        'DEPTH', 5, 'SUB', 'PICK',                          // nAct0B (bottom idx 4)
        T0_A,                                               // sLo = T0_A
        'DEPTH', 3, 'SUB', 'PICK', 960, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', CID.UNP_PK_CANON, 'INVOKE', // g0 (SH is bottom idx 2)
        'DEPTH', 4, 'SUB', 'PICK',                          // pos0 (bottom idx 3)
        ...weightedSumRev,
        CID.PK17_TO_24, 'INVOKE',
        5, 'PICK', 24, 'SPLIT', 'DROP', 'EQUALVERIFY',      // sumW_B == OUT_T1_A[0..24]!
        '2DROP',                                            // drop pos0, nAct0B -> [OUT_T1_A(2), leaves0(1), SH(0)]
      'ENDIF',

      // B. Hash leaves0 & check == OUT_T1_A[24..248]
      'DUP', 1080, 'SPLIT', 'NIP', ...unpackQChecked(Q1), 'DROP', // [OUT(3), leaves0(2), SH(1), q1Uniq(0)]
      'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T1_A, 'MIN',
      'DUP', 2, 'LSHIFTNUM', 'ROT', 'SWAP', 'SPLIT', 'DROP',
      'OVER', LEAF1_BYTES, 'MUL', 4, 'ROLL', 'SWAP', 'SPLIT',
      'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
      new Uint8Array(0), 'OVER',
      'BEGIN',
        'DUP', 'SIZE', 'NIP', 'IF',
          LEAF1_BYTES, 'SPLIT', 'SWAP', 'SHA256', 'ROT', 'SWAP', 'CAT', 'SWAP', 0,
        'ELSE', 1, 'ENDIF',
      'UNTIL', 'DROP',
      T1_A, 4, 'PICK', 'SUB', 5, 'LSHIFTNUM', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'CAT', 'ELSE', 'DROP', 'ENDIF',
      5, 'ROLL', 24, 'SPLIT', 'NIP', 'EQUALVERIFY',
      // Stack: [SH(3), nAct(2), qSlice(1), actLeaves(0)]
    'ELSE',
      // === IN 7: T1-fold1 (slots T1_A..u1-1) + Unsharded 2-Buf T1-Merkle(23)! ===
      'DEPTH', 3, 'NUMEQUALVERIFY',
      2, 'PICK', 'SIZE', 'NIP', T1_B * LEAF1_BYTES, 'NUMEQUALVERIFY',
      1, 'PICK', 'SIZE', 'NIP', 2, 'NUMEQUALVERIFY',
      ...readPushAt(6, finBlobStart, codeFinLen), -2, 'DEFINE', -2, 'INVOKE', // hFin already verified on IN 6!
      ...readShared(off),                                   // [leaves1(3), sibCnt2B(2), p0(1), SH(0)]
      2, 'ROLL', B0, 'CAT', 'BIN2NUM', 5, 'LSHIFTNUM',
      'DUP', T1_SIB_SPLIT[0] * 32, 'MIN', 'DUP', 'TOALTSTACK',
      'SUB', 'TOALTSTACK',
      'SWAP', T1_SIB_SPLIT[0] * 32, 'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      CID.UNPACK_SIBS_BUF, 'INVOKE', 'TOALTSTACK',
      ...readPushAt(6, t1P1Start, T1_SIB_SPLIT[1] * 32), T1_SIB_SPLIT[1] * 32,
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      CID.UNPACK_SIBS_BUF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
      'DUP', 1080, 'SPLIT', 'NIP', ...unpackQChecked(Q1), 'DROP',
      'DUP', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T1_A, 'SUB', 0, 'MAX',
      'DUP', LEAF1_BYTES, 'MUL', 4, 'ROLL', 'SWAP', 'SPLIT',
      'DUP', 'SIZE', 'NIP', 'DUP', 'IF', 0, 'SWAP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', '2DROP', 'ENDIF',
      new Uint8Array(0), 'OVER',
      'BEGIN',
        'DUP', 'SIZE', 'NIP', 'IF',
          LEAF1_BYTES, 'SPLIT', 'SWAP', 'SHA256', 'ROT', 'SWAP', 'CAT', 'SWAP', 0,
        'ELSE', 1, 'ENDIF',
      'UNTIL', 'DROP',
      ...readPushAt(6, 0, OUT_T1_A_LEN), 24, 'SPLIT', 'NIP',
      4, 'PICK', 'SIZE', 'NIP', 2, 'RSHIFTNUM', T1_A, 'MIN', 5, 'LSHIFTNUM', 'SPLIT', 'DROP',
      'SWAP', 'CAT',
      new Uint8Array(0), 4, 'PICK', 'ROT',
      'BEGIN',
        32, 'SPLIT', 'TOALTSTACK', 'SWAP', 4, 'SPLIT', 'TOALTSTACK',
        'SWAP', 'CAT', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', '2DROP',
      4, 'PICK', 32, 'SPLIT', 'NIP', 32, 'SPLIT', 'DROP',
      TREE1_H, 'ROT', 'FROMALTSTACK', 'FROMALTSTACK', 2,
      CID.MERKLE_PRUNED_N, 'INVOKE',
      2, 'ROLL', 'DUP', 'SIZE', 'NIP', 3, 'PICK', 2, 'LSHIFTNUM', 'SUB', 'SPLIT', 'NIP',
      'SWAP',
    'ENDIF',

    // === SHARED T1 FOLD_EXT_K4 + PACK_FP(256) + FINAL_EVAL(256, unrolled32) ===
    2, 'PICK', 'NOT', 'IF',
      '2DROP', '2DROP', 1,
    'ELSE',
      2, 'ROLL', 'DROP',
      2, 'ROLL', 288, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'TOALTSTACK',
      -1, 'TOALTSTACK',
      W27_INV, 6, CID.MK_POW, 'INVOKE',
      7, 'PICK',
      'BEGIN',
        4, 'SPLIT', 'TOALTSTACK',
        B0, 'CAT', 'BIN2NUM', CID.POW23, 'INVOKE', COSET_G64_INV, 'MUL', P, 'MOD',
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', '2DROP', '2DROP', '2DROP', 'NIP',
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        'SIZE', LEAF1_BYTES, 'SUB', 'SPLIT', 384, 'SPLIT', 'DROP',
        'FROMALTSTACK',
        'ROT', 'SIZE', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
      'FROMALTSTACK',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', CID.UNP_EF, 'INVOKE', CID.COLSK, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL', 'DROP',
      -1, 'TOALTSTACK',
      'BEGIN',
        13, 'ROLL', 13, 'ROLL',
        CID.FOLD_EXT_K4, 'INVOKE',
        'TOALTSTACK', CID.UNPK_SK, 'INVOKE', 'FROMALTSTACK',
        'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK',
        12, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL',
      ...readAFinal(off, codeAirLen),
      CID.PACK_FP, 'INVOKE',
      'BEGIN',
        'FROMALTSTACK',
        CID.FINAL_EVAL, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        6, 'ROLL', INV_16, 'MUL', P, 'MOD', CID.MULF, 'INVOKE',
        3, 'ROLL', 'NUMEQUALVERIFY',
        'ROT', 'NUMEQUALVERIFY',
        'NUMEQUALVERIFY',
        'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      128, 'BEGIN', 'ROT', 'DROP', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'DEPTH', 'NOT', 'VERIFY', 1,
    'ENDIF',
  );
}

// =========================================================================
// Complete 8-Input Program Compiler & Spending Tx Builder
// =========================================================================

export function buildProgram(rootWords, cfg, {compact = true, maxCodeLen = 9920} = {}) {
  const off = headOffsets(cfg.foldPow, cfg.queryPow);
  const coreDefsRaw = buildCoreDefsRawV2();

  // Build compacted CODE_AIR (IN 2), CODE_GKR4 (IN 3), and lazy CODE_FIN (IN 6)
  const codeAirBlob = buildCodeAirFullBlob(rootWords);
  const codeGkrBlob = buildCodeGkrFullBlob();
  const codeFinBlob = buildCodeFinBlob();
  const hAir = sha256(codeAirBlob);
  const hGkr = sha256(codeGkrBlob);
  const hFin = sha256(codeFinBlob);

  const rAir = buildRoleAir(off, hAir);
  const rGkr = buildRoleGkr(off, hGkr, codeAirBlob.length);
  const rT1 = buildRoleTree1(off, codeAirBlob.length, codeFinBlob.length, hFin);

  const dispatch = asm(
    'INPUTINDEX',
    'DUP', 4, 'LESSTHAN', 'IF', ROLE_HEAD, 'ADD',
    'ELSE', 6, 'LESSTHAN', 'IF', ROLE_T0, 'ELSE', ROLE_T1, 'ENDIF', 'ENDIF',
    'INVOKE',
  );

  const pinnedIds = new Set([
    ...Object.values(CID),
    ROLE_HEAD, ROLE_W0, ROLE_AIR, ROLE_GKR, ROLE_T0, ROLE_T1,
    ...LOCAL_ONE_BYTE_POOL,
    98, 99, -1, -2, -3,
  ]);
  // Keep ONLY genuinely hot leaf/loop functions frozen; allow cold/mid kernels to outline cleanly!
  const frozenOrigIds = new Set([
    CID.MULE_PK, CID.CANON17, CID.P_PK, CID.MULE_RAW, CID.UNP_PK_CANON,
    CID.PK17_TO_24, CID.UNPK_SK, CID.COLSK, CID.GET_PK17, CID.OBS,
    CID.MUL_COL17_PK, CID.PAIRK, CID.QUAD_STEP, CID.EQ2_STEP,
    CID.POW23, CID.MERKLE_PRUNED_N, CID.ACC_VAR_COLSK, CID.EXPAND_EQ,
  ]);

  let codeCoreLen = 8900;
  let codeCoreBlob = null, rawCoreLen = 0, compactStats = null;
  for (let iter = 0; iter < 6; iter++) {
    const rHead = buildRoleHead(rootWords, cfg, codeCoreLen, codeAirBlob.length, off);
    const rW0 = buildRoleW0(off);
    const rT0 = buildRoleTree0Clean(off, codeCoreLen, codeAirBlob.length, codeFinBlob.length);
    const roleDefs = [
      asm(rHead, ROLE_HEAD, 'DEFINE'),
      asm(rW0, ROLE_W0, 'DEFINE'),
      asm(rAir, ROLE_AIR, 'DEFINE'),
      asm(rGkr, ROLE_GKR, 'DEFINE'),
      asm(rT0, ROLE_T0, 'DEFINE'),
      asm(rT1, ROLE_T1, 'DEFINE'),
    ];
    const rawAllDefs = Uint8Array.from([
      ...coreDefsRaw,
      ...roleDefs.flatMap((d) => [...d]),
    ]);
    rawCoreLen = rawAllDefs.length + dispatch.length;
    if (compact) {
      const res = compactProgramV2(rawAllDefs, {
        pinnedIds,
        globalIds: new Set(GLOBAL_ONE_BYTE_IDS),
        localOneBytePool: [],
        frozenOrigIds,
        mode: 'density',
        maxOpDeltaPerByte: 300,
        minSave: 6,
        maxOutlines: 100,
        skipLoops: true,
      });
      const parsedCmp = parseProgramDefs(res.bytecode);
      const origSet = new Set([
        ...Object.values(CID), ROLE_HEAD, ROLE_W0, ROLE_AIR, ROLE_GKR, ROLE_T0, ROLE_T1,
      ]);
      const fixMap = new Map();
      let negId = -20;
      const used = new Set([...origSet, ...LOCAL_ONE_BYTE_POOL, 98, 99, -1, -2, -3]);
      for (const d of parsedCmp.defs) {
        if (!origSet.has(d.id)) {
          while (used.has(negId)) negId--;
          fixMap.set(d.id, negId);
          used.add(negId);
          negId--;
        }
      }
      const fixedDefs = fixMap.size > 0 ? remapExternalCalls(res.bytecode, fixMap) : res.bytecode;
      codeCoreBlob = Uint8Array.from([...fixedDefs, ...dispatch]);
      compactStats = {
        rawCoreLen,
        compactedCoreLen: codeCoreBlob.length,
        savedBytes: rawCoreLen - codeCoreBlob.length,
        outlinesAdded: res.outlinesAdded,
      };
    } else {
      codeCoreBlob = Uint8Array.from([...rawAllDefs, ...dispatch]);
    }
    if (codeCoreBlob.length === codeCoreLen) break;
    codeCoreLen = codeCoreBlob.length;
  }
  if (codeCoreBlob.length !== codeCoreLen) {
    throw new Error(`buildProgram: CODE_CORE length failed to converge (${codeCoreBlob.length} != ${codeCoreLen})`);
  }

  if (codeCoreBlob.length > maxCodeLen) {
    throw new Error(`CODE_CORE blob ${codeCoreBlob.length} B > ${maxCodeLen} B`);
  }

  const h0 = sha256(codeCoreBlob);
  const p0 = pushPrefix(codeCoreBlob.length);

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
    locking, codeCoreBlob, codeAirBlob, codeGkrBlob, codeFinBlob,
    rawCoreLen, compactStats, off, h0, hAir, hGkr, hFin,
  };
}

function splitAndPadSibs(dfsSibs, splitCounts) {
  const raw = Buffer.concat(dfsSibs);
  const bufs = [];
  let off = 0;
  for (const cnt of splitCounts) {
    const cap = cnt * 32;
    const out = new Uint8Array(cap);
    const take = Math.min(cap, Math.max(0, raw.length - off));
    if (take > 0) out.set(raw.subarray(off, off + take), 0);
    bufs.push(out);
    off += take;
  }
  if (off !== raw.length) {
    throw new Error(`DFS sibs ${raw.length} B exceeds capacity ${splitCounts.reduce((a, b) => a + b, 0) * 32} B`);
  }
  return {cnt2B: u16le(dfsSibs.length), bufs};
}

function padFixed(buf, targetLen) {
  if (buf.length > targetLen) throw new Error(`buffer ${buf.length} > target ${targetLen}`);
  const out = new Uint8Array(targetLen);
  out.set(buf, 0);
  return out;
}

/**
 * Build the complete 8-input BCH-2026 spending transaction for `whir-m2-blake3-v2`!
 */
export function buildSpendTx(prog, proofBytes, pubIn, outputs, cfg) {
  const t = parseAndTraceM2V2(proofBytes, pubIn, cfg);
  const nfBytes = Buffer.concat(pubIn.nf.map(u32le));

  const proofHead = Buffer.concat([t.rt0, t.outerBytes, t.r0Bytes, t.r1FoldBytes, t.finBytes]);

  // Split a_final (6,144 B) into 2 exact halves: fp_lo(IN 2, 3072 B) || fp_hi(IN 0, 3072 B)!
  const fpLo = t.aFinalBytes.subarray(0, FP_HALF);
  const fpHi = t.aFinalBytes.subarray(FP_HALF, 2 * FP_HALF);
  const lo128 = evalFinalMleJS(t.aFinal.slice(0, 128), t.alphaFin.slice(0, 7));

  const q0Pad = padFixed(Buffer.concat(t.q0Uniq.map(u32le)), Q0 * 4);
  const q1Pad = padFixed(Buffer.concat(t.q1Uniq.map(u32le)), Q1 * 4);
  const shared = Buffer.concat([
    t.rt0, t.rt1, t.stBeforeGkr,
    encodeEF(t.gammaLu), encodeEF(t.betaLuHash),
    ...t.alpha0.map(encodeEF),
    ...t.alpha1.map(encodeEF),
    ...t.alphaFin.map(encodeEF),
    ...t.rZc.map(encodeEF),
    encodeEF(t.alphaAir), encodeEF(t.betaLu), encodeEF(t.gammaCol),
    encodeEF(t.eta), encodeEF(t.ood0), encodeEF(t.gamma0),
    Uint8Array.of(t.q0Uniq.length), q0Pad, t.q0PosMap,
    Uint8Array.of(t.q1Uniq.length), q1Pad, t.q1PosMap,
  ]);
  if (shared.length !== SHARED_LEN) throw new Error(`SHARED len ${shared.length} != ${SHARED_LEN}`);

  const aux24Mask = encodeEF(t.maskPart);
  const aux96Alfw = Buffer.concat([encodeEF(t.airV), encodeEF(t.leafV), encodeEF(lo128), encodeEF(t.witPart)]);

  const handoffGkr = Buffer.concat([
    t.stAfterGkr,
    ...t.rLeaf.map(encodeEF),
    encodeEF(t.sLeafHat),
    encodeEF(t.lambdaLu),
    encodeEF(t.gkrClaimsBatched),
    ...t.rPrimes.slice(0, 5).flat().map(encodeEF),
    ...t.sPairs.slice(0, 5).flat().map(encodeEF),
    ...t.muNext.slice(0, 5).map(encodeEF),
  ]);
  if (handoffGkr.length !== HANDOFF_GKR_BYTES) {
    throw new Error(`HANDOFF_GKR len ${handoffGkr.length} != ${HANDOFF_GKR_BYTES}`);
  }

  let sumSA = efZero(), sumWA = efZero(), sumSB = efZero(), sumWB = efZero();
  for (let i = 0; i < t.q0Uniq.length; i++) {
    const sTerm = efMul(t.t0GammaW[i], t.t0Folded[i]);
    const wTerm = efMul(t.t0GammaW[i], t.t0WPerLeaf[i]);
    if (i < T0_A) { sumSA = efAdd(sumSA, sTerm); sumWA = efAdd(sumWA, wTerm); }
    else          { sumSB = efAdd(sumSB, sTerm); sumWB = efAdd(sumWB, wTerm); }
  }
  const nAct0A = Math.min(t.q0Uniq.length, T0_A);
  const lh0A = padFixed(Buffer.concat(t.t0Hashes.slice(0, nAct0A)), T0_A * 32);
  const outT0A = Buffer.concat([encodeEF(sumSA), encodeEF(sumWA), lh0A]);
  const outT0B = encodeEF(sumSB);
  const t0Leaves0 = padFixed(Buffer.concat(t.t0Leaves.slice(0, nAct0A)), T0_A * LEAF0_BYTES);
  const t0Leaves1 = padFixed(Buffer.concat(t.t0Leaves.slice(nAct0A)), T0_B * LEAF0_BYTES);
  const t0Sibs = splitAndPadSibs(t.t0DfsSibs, T0_SIB_SPLIT);

  const nAct1A = Math.min(t.q1Uniq.length, T1_A);
  const lh1A = padFixed(Buffer.concat(t.t1Hashes.slice(0, nAct1A)), T1_A * 32);
  const outT1A = Buffer.concat([encodeEF(sumWB), lh1A]);
  const t1Leaves0 = padFixed(Buffer.concat(t.t1Leaves.slice(0, nAct1A)), T1_A * LEAF1_BYTES);
  const t1Leaves1 = padFixed(Buffer.concat(t.t1Leaves.slice(nAct1A)), T1_B * LEAF1_BYTES);
  const t1Sibs = splitAndPadSibs(t.t1DfsSibs, T1_SIB_SPLIT);

  const items = [
    [nfBytes, proofHead, fpHi, shared],                                     // IN 0: HEAD + fp_hi
    [prog.codeCoreBlob, aux24Mask, t0Sibs.bufs[2]],                         // IN 1: CODE_CORE + W0_MASK + t0_sibs_p2
    [prog.codeAirBlob, aux96Alfw, fpLo, t0Sibs.bufs[4]],                    // IN 2: CODE_AIR + lo128 + fp_lo + t0_sibs_p4
    [handoffGkr, t.gkrProof, prog.codeGkrBlob],                             // IN 3: GKR4-ZK + witPart + CODE_GKR4
    [outT0A, t0Leaves0, t0Sibs.bufs[1]],                                    // IN 4: T0-fold0 (sumS_A+sumW_A) + t0_sibs_p1
    [outT0B, t0Leaves1, t0Sibs.cnt2B, t0Sibs.bufs[0]],                      // IN 5: T0-fold1 (sumS_B) + T0-Merkle(4-buf)
    [outT1A, t1Leaves0, prog.codeFinBlob, t1Sibs.bufs[1], t0Sibs.bufs[3]],  // IN 6: T1-fold0 + CODE_FIN + T0_B sumW_B + sibs
    [t1Leaves1, t1Sibs.cnt2B, t1Sibs.bufs[0]],                              // IN 7: T1-fold1 + T1-Merkle(2-buf)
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
    parsed: t,
    shared,
  };
}
