// Optimized CashVM (BCH 2026) OP_DEFINE library for WHIR-M1:
//   - Kronecker MULE (X^3 - 7, 17-byte slots)
//   - Hoisted-COLSK PAIRK folding for FOLD_T0 (k0=5) and FOLD_T1 (k1=3)
//   - Chunked K8 pruned SHA-256 Merkle multiproof
//   - Kronecker-16 grouped Horner FINAL_EVAL (17-byte slots, 1 MOD P per 16 coeffs!)
import {asm} from './asm.mjs';
import {P, INV_2, G1_SHIFT, fInv, fPow, twoAdicGen, bitrev, u64le} from './js_ref.mjs';

const B0 = Uint8Array.of(0);
const P2 = 2n * P;
export const INV_32 = fInv(32n);
export const INV_16 = fInv(16n);
export const INV_8 = fInv(8n);

// 17-byte slot parameters (shared by MULE, PAIRK, COLSK, FINAL_EVAL, EXPAND_POLY, EQ_POW10, EVAL_AIR, EVAL_W0!)
// Max lane for 4 unreduced PAIRK levels: 32*P + 61*P^2 < 2^134 < 2^135 (positive signed 17B max).
// BIAS_LANE = 32*P^2: diff_biased in (2.9*P^2, 61.1*P^2) < 2^134 < 2^135.
export const SL = 17;
export const SHL = 8 * SL; // 136 bits
export const SK = SL;
export const SHK = SHL;
const B_SLOT = 1n << BigInt(SHL);
const BIAS_LANE = 32n * P * P;
export const BIAS_PACKED = BIAS_LANE * (1n + B_SLOT + B_SLOT * B_SLOT);
export const BIAS4_PACKED = 4n * P * P * (1n + B_SLOT + B_SLOT * B_SLOT);
export const P_PACKED = P * (1n + B_SLOT + B_SLOT * B_SLOT);

function makeRotArray(logOrder) {
  const wInv = fInv(twoAdicGen(logOrder));
  const pairs = 1 << (logOrder - 1);
  const out = [];
  for (let m = 0; m < pairs; m++) out.push(fPow(wInv, bitrev(m, logOrder - 1)));
  return out;
}

export const ROTS = {
  5: makeRotArray(5),
  4: makeRotArray(4),
  3: makeRotArray(3),
  2: makeRotArray(2),
  1: makeRotArray(1),
};
const ROT5_9B = Uint8Array.from(Buffer.concat([...ROTS[5]].reverse().map((r) => Buffer.concat([u64le(r), B0]))));

export const W26_INV = fInv(twoAdicGen(26));
export const W25_INV = fInv(twoAdicGen(25));
export const W21 = twoAdicGen(21);
export const G1_INV = fInv(G1_SHIFT);
export const G1_16 = fPow(G1_SHIFT, 16);

// 4-bit radix-16 power table helper for compact+fast POW_F (5 nibbles for 20-bit exp, 128B table!)
export function makePow16Table(base) {
  const parts = [];
  let cur = 1n;
  for (let i = 0; i < 16; i++) {
    parts.push(u64le(cur));
    cur = (cur * base) % P;
  }
  return Uint8Array.from(Buffer.concat(parts));
}
export const makePow32Table = makePow16Table;

export const FN = {
  MULE: 1,
  SQE: 2,
  ADDE: 3,
  SUBE: 4,
  MULF: 5,
  UNP_F: 6,
  UNP_EF: 7,
  PK_EF: 8,
  MK_POW: 9,
  POW6: 50,
  SQZ_EF: 10,
  CHK_POW: 11,
  MERKLE_PRUNED: 12,
  COLSK: 13,
  PAIRK: 14,
  UNPK_SK: 15,
  T0_FOLD4: 16,
  FOLD_T1_HOISTED: 17,
  FOLD_T0_BASE: 18,
  PACK_FP: 19,
  FINAL_EVAL: 20,
  OBS: 21,
  SQZ_Q_VERIFY: 22,
  // 17B-slot Kronecker primitives
  MUL_COL17_PK: 41,
  CANON17: 42,
  EXPAND_EQ: 43,
  EQ_POW11_PRECOMP: 44,
  EQ_POW11_EVAL: 45,
  EXPAND_POW: 51,
  MUL_COL17_CANON: 52,
  P_PK: 54,
  // Head ops (IDs 23..31)
  SC_DEG2: 23,
  SC_DEG5: 24,
  EVAL_EQ: 25,
  EVAL_AIR: 27,
  EVAL_NEXT: 28,
  EVAL_W0: 29,
  EVAL_EQ_POW11_EF: 30,
  EVAL_FINAL_MLE: 31,
};

export function buildCoreDefs() {
  const defs = [];
  const def = (id, ...body) => {
    defs.push(asm(asm(...body), id, 'DEFINE'));
  };

  // 1. MULE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]  (Kronecker mod X^3 - 7, SL=17)
  def(FN.MULE,
    3, 'ROLL', SHL, 'LSHIFTNUM', 4, 'ROLL', 'ADD', SHL, 'LSHIFTNUM', 4, 'ROLL', 'ADD',
    'TUCK', 'MUL', SHL, 'LSHIFTNUM', 'OVER', 3, 'ROLL', 'MUL', 'ADD', SHL, 'LSHIFTNUM', 'ROT', 'ROT', 'MUL', 'ADD',
    5 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 3, 'ROLL', 'BIN2NUM', 'ADD', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', 7, 'MUL', 'ROT', 'BIN2NUM', 'ADD', P, 'MOD',
    'SWAP', 'BIN2NUM', P, 'MOD',
    'FROMALTSTACK', 'SWAP',
  );

  // 2. SQE: [a0, a1, a2] -> [r0, r1, r2]
  def(FN.SQE, 2, 'PICK', 2, 'PICK', 2, 'PICK', FN.MULE, 'INVOKE');

  // 3. ADDE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN.ADDE,
    3, 'ROLL', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'ADD', P, 'MOD', 'TOALTSTACK',
    'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 4. SUBE: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2]
  def(FN.SUBE,
    3, 'ROLL', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', P2, 'ADD', P, 'MOD', 'TOALTSTACK',
    'SUB', P2, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 5. MULF: [a0, a1, a2, s] -> [r0, r1, r2]
  def(FN.MULF,
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'TUCK', 'MUL', P, 'MOD', 'TOALTSTACK',
    'MUL', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 6. UNP_F: [8B] -> [v] (canonical < P)
  def(FN.UNP_F, B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY');

  // 7. UNP_EF: [24B] -> [a0, a1, a2] (canonical < P on all 3 lanes via MAX check!)
  def(FN.UNP_EF,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN', 'VERIFY',
  );

  // 8. PK_EF: [a0, a1, a2] -> [24B]
  def(FN.PK_EF,
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'TOALTSTACK',
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'TOALTSTACK',
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );

  // 9. MK_POW: [base, nTables] -> [T0..T_{n-1}] (5-unrolled 4-bit radix 144B tables, 9B/entry = zero B0 CAT!)
  {
    const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
    def(FN.MK_POW,
      'TOALTSTACK',
      'BEGIN',
        1, 9, 'NUM2BIN', 'OVER', 3, 'TOALTSTACK',
        'BEGIN',
          ...entry, ...entry, ...entry, ...entry, ...entry,
          'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
        'UNTIL',
        'FROMALTSTACK', 'DROP', 'ROT', 'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',
    );
  }

  // 50. POW6: [T0..T5, exp] -> [T0..T5, base^exp mod P] (24-bit exp via 6 x 4-bit lookups, ZERO squarings!)
  {
    const lut9 = (d) => [
      'DUP', 3, 'LSHIFTNUM', 'ADD',
      d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM',
    ];
    def(FN.POW6,
      'DUP', 20, 'RSHIFTNUM', ...lut9(2),
      'OVER', 16, 'RSHIFTNUM', 16, 'MOD', ...lut9(4), 'MUL', P, 'MOD',
      'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut9(5), 'MUL', P, 'MOD',
      'OVER', 8, 'RSHIFTNUM', 16, 'MOD', ...lut9(6), 'MUL', P, 'MOD',
      'OVER', 4, 'RSHIFTNUM', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
      'SWAP', 16, 'MOD', ...lut9(7), 'MUL', P, 'MOD',
    );
  }

  // 21. OBS (M3 domain-separated observe tag 0x00): [st, msg] -> [SHA256(st || 0x00 || msg)]
  def(FN.OBS, 'SWAP', B0, 'CAT', 'SWAP', 'CAT', 'SHA256');

  // 10. SQZ_EF (M1 exact bias-free rejection sampling over F_{p^3}): [st] -> [st', c0, c1, c2]
  def(FN.SQZ_EF,
    'BEGIN',
      Uint8Array.of(1), 'CAT', 'SHA256', 'DUP',
      8, 'SPLIT', 8, 'SPLIT', 8, 'SPLIT', 'DROP',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
      '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN',
      'DUP', 'NOT', 'IF', '2DROP', '2DROP', 0, 'ENDIF',
    'UNTIL',
  );

  // 11. CHK_POW (M3 domain-separated PoW tag 0x03): [st, nonce_8B, thresh] -> [st']
  def(FN.CHK_POW,
    'ROT', Uint8Array.of(3), 'CAT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 12. MERKLE_PRUNED (branch-free (idx0>>1)==(idx1>>1), zero cur_sib altstack thrashing, 384B refill chunks!):
  //     [root_32B, height, layer_blob, sibs_blob] -> []
  def(FN.MERKLE_PRUNED,
    'TOALTSTACK',                                          // alt: [sibs_blob]
    'DUP', 'SIZE', 'NIP', 36, 'DIV', 5, 'LSHIFTNUM', 'TOALTSTACK', // alt: [sibs_blob, max_lvl_sib]
    'SWAP', 'TOALTSTACK',                                  // alt: [sibs_blob, max_lvl_sib, height]
    -2, 'SWAP',
    'BEGIN',
      'SIZE', 36, 'SUB', 'SPLIT',
      4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      'ROT', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',                                                // [root, -2, h_{n-1}, idx_{n-1}, ..., h_0, idx_0]
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'ROT', 'TOALTSTACK',                                   // alt: [height]
    'SWAP', 'TOALTSTACK',                                  // alt: [height, max_lvl_sib]
    'TOALTSTACK',                                          // alt: [height, max_lvl_sib, sibs_tail]
    new Uint8Array(0),                                     // [root, -2, ..., h_0, idx_0, cur_sib=""]
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK',
      2, 'PICK', 'SIZE', 'NIP', 'OVER', 'LESSTHAN',
      2, 'PICK', 'SIZE', 'NIP', 'BOOLAND', 'IF',
        'OVER', 'SIZE', 'NIP', 'OVER', 'GREATERTHAN', 'IF',
          'SPLIT', 'TOALTSTACK',
        'ELSE',
          'DROP', new Uint8Array(0), 'TOALTSTACK',
        'ENDIF',
        'CAT',
      'ELSE',
        'DROP', 'TOALTSTACK',
      'ENDIF',
      -2, 'TOALTSTACK',                                    // alt: [height, max_lvl, sibs_tail, -2]
      'BEGIN',
        'OVER', 1, 'RSHIFTNUM', 4, 'PICK', 1, 'RSHIFTNUM', 'NUMEQUAL',
        'IF',
          3, 'ROLL', 'DROP', 2, 'ROLL', 3, 'ROLL', 'CAT',
        'ELSE',
          32, 'SPLIT', 3, 'ROLL', 2, 'ROLL',
          3, 'PICK', 2, 'MOD', 'IF', 'SWAP', 'ENDIF', 'CAT',
        'ENDIF',
        'SHA256', 'TOALTSTACK', 'SWAP', 1, 'RSHIFTNUM', 'TOALTSTACK',
        'OVER', 0, 'LESSTHAN',
      'UNTIL',
      'FROMALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 'SWAP', 'ROT',
        'FROMALTSTACK', 'DUP', 0, 'LESSTHAN',
      'UNTIL',
      'DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', '1SUB',
      'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    'NOT', 'VERIFY',
    'SWAP', -2, 'NUMEQUALVERIFY',
    'EQUALVERIFY',
  );

  // 13. COLSK: [a0, a1, a2] -> [R0, R1, R2] (26B-slot rotation columns for X^3 - 7)
  def(FN.COLSK,
    'DUP', SHK, 'LSHIFTNUM', 2, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', 'TOALTSTACK',
    7, 'MUL', P, 'MOD',
    'OVER', SHK, 'LSHIFTNUM', 3, 'PICK', 'ADD', SHK, 'LSHIFTNUM', 'OVER', 'ADD', 'TOALTSTACK',
    'ROT', SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'SWAP', 7, 'MUL', P, 'MOD', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
  );

  // 14. PAIRK (35-op keep-R 17B-slot Kronecker, 1 MOD/lane!): [R0, R1, R2, xi, v0_pk, v1_pk] -> [R0, R1, R2, out_pk]
  def(FN.PAIRK,
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS_PACKED, 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 4, 'PICK', 'MUL',
    'SWAP', 'BIN2NUM', 3, 'PICK', 'MUL', P, 'MOD', 5, 'PICK', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 4, 'PICK', 'MUL', 'ADD',
    'FROMALTSTACK', 'ADD',
  );

  // 41. MUL_COL17_PK: [R0, R1, R2, v_pk] -> [prod_pk]  (17B-slot Kronecker multiply by precomputed COLSK)
  def(FN.MUL_COL17_PK,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
  );

  // 42. CANON17: [v_pk] -> [v_pk_canon] (inlined UNPK + PK17: zero nested INVOKE!)
  def(FN.CANON17,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD',
  );

  // 52. MUL_COL17_CANON: [R0, R1, R2, v_pk] -> [canon(v*R)] (fused MUL_COL17_PK + CANON17, zero nested INVOKE!)
  def(FN.MUL_COL17_CANON,
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
    3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
    'BIN2NUM', P, 'MOD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD', SHL, 'LSHIFTNUM',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ADD',
  );

  // Branch-free polynomial/table expanders (with level-0 c=1 shortcut — ZERO COLSK/MUL on first var!):
  {
    const unp24 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    ];
    const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];
    const makeExpander = (initPairOps, innerStepOps) => [
      // In: [r_blob_24kB] (k >= 2)
      1, 'OVER', 'SIZE', 'NIP', 24, 'DIV', 'LSHIFTNUM', 'TOALTSTACK', // alt: [2^k]
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',    // [r_last_24B] | alt: [2^k, r_rem]
      -1, 'SWAP', ...unp24,                                // [-1, r0, r1, r2]
      ...initPairOps,                                      // [-1, c0, c1]
      'BEGIN',
        'FROMALTSTACK', 'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK', // [..., r_b_24B] | alt: [2^k, r_rem']
        -1, 'TOALTSTACK',                                  // alt: [2^k, r_rem', -1]
        ...unp24, FN.COLSK, 'INVOKE',                      // [..., -1, c..., R0, R1, R2]
        'BEGIN',
          3, 'ROLL',                                       // [..., R0, R1, R2, c]
          3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'PICK',
          FN.MUL_COL17_CANON, 'INVOKE',                    // [..., R0, R1, R2, c, p_canon]
          ...innerStepOps,
          3, 'PICK', 0, 'LESSTHAN',
        'UNTIL',
        '2DROP', 'DROP',                                   // [..., -1]
        'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
      'UNTIL',
      'FROMALTSTACK', 'DROP',                              // drop r_rem=""
      'FROMALTSTACK', 'ROLL', 'DROP',                      // drop sentinel -1
    ];

    // 54. P_PK: [] -> [P_PACKED] (single 51B literal: ~300 op/call instead of ~1000!)
    def(FN.P_PK, P_PACKED);

    // 43. EXPAND_EQ: [r_blob_24kB] -> [eq_0 .. eq_{2^k - 1}] (k >= 2, branch-free!)
    def(FN.EXPAND_EQ, ...makeExpander(
      [...pk17, 'DUP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', 'SWAP'],
      ['DUP', 'TOALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK'],
    ));

    // 51. EXPAND_POW: [r_blob_24kB] -> [C_0 .. C_{2^k - 1}] (2 <= k <= 3; CANON17 on c_hi proves c in [0, (k)*P+1] > 0 always!)
    def(FN.EXPAND_POW, ...makeExpander(
      [...pk17, 'DUP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', 'SWAP', 'DUP', 'ADD', FN.P_PK, 'INVOKE', '1SUB', 'ADD', FN.CANON17, 'INVOKE'],
      ['DUP', 'DUP', 'ADD', 2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD', FN.CANON17, 'INVOKE', 'TOALTSTACK', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK'],
    ));
  }

  // 44. EQ_POW11_PRECOMP: [r1_full_264B] -> [C0_0..7, C1_0..7, C2_0..7, C3_0..3] (28 packed 17B-slot coeffs)
  def(FN.EQ_POW11_PRECOMP,
    72, 'SPLIT', 72, 'SPLIT', 72, 'SPLIT',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    FN.EXPAND_POW, 'INVOKE',
    'FROMALTSTACK', FN.EXPAND_POW, 'INVOKE',
    'FROMALTSTACK', FN.EXPAND_POW, 'INVOKE',
    'FROMALTSTACK', FN.EXPAND_POW, 'INVOKE',
  );

  // 45. EQ_POW11_EVAL (fast unrolled 3+3+3+2!): [C0..C3 (28 items), z] -> [C0..C3 (28 items), eq0, eq1, eq2]
  {
    const evalChunk = (baseD, deg, needNext) => {
      const ops = [baseD, 'PICK', 'OVER'];
      for (let k = 1; k <= deg; k++) {
        ops.push(baseD + 2 - k, 'PICK', 'OVER', 'MUL', 'ROT', 'ADD', 'SWAP');
        if (k < deg || needNext) ops.push(2, 'PICK', 'MUL', P, 'MOD');
      }
      if (needNext) ops.push('ROT', 'DROP', 'SWAP', FN.UNPK_SK, 'INVOKE');
      else ops.push('DROP', 'NIP', FN.UNPK_SK, 'INVOKE');
      return ops;
    };
    def(FN.EQ_POW11_EVAL,
      ...evalChunk(28, 7, true),
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...evalChunk(20, 7, true),
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...evalChunk(12, 7, true),
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...evalChunk(4, 3, false),
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
    );
  }

  // 15. UNPK_SK: [v_pk] -> [v0, v1, v2]
  def(FN.UNPK_SK,
    3 * SK, 'NUM2BIN', SK, 'SPLIT', SK, 'SPLIT',
    'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // Shared level builder for 17B-slot hoisted keep-R PAIRK folding (zero 2 PICK x3 per pair!)
  const emitPairkLevel = (ord, pairs, rOff) => {
    const ops = [];
    const baseD = 2 * pairs + rOff;
    ops.push(
      'FROMALTSTACK',
      baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK',
    );
    for (let m = pairs - 1; m >= 0; m--) {
      const rot = ROTS[ord][m];
      ops.push(
        3, 'PICK', ...(rot === 1n ? [] : [rot, 'MUL', P, 'MOD']),
        6, 'ROLL', 6, 'ROLL',
        FN.PAIRK, 'INVOKE',
        ...(pairs > 1 ? ['TOALTSTACK'] : []),
      );
    }
    if (pairs > 1) {
      ops.push('2DROP', '2DROP');
      for (let m = 0; m < pairs; m++) ops.push('FROMALTSTACK');
    } else {
      ops.push('TOALTSTACK', '2DROP', '2DROP', 'FROMALTSTACK');
    }
    return ops;
  };

  // 16. T0_FOLD4 (shared 4-level 17B-slot PAIRK folder for BOTH Tree 0 & Tree 1!):
  //     Stack in: [Ra(3), Rb(3), Rc(3), Rd(3), v0..v15] | alt: [ybi_a, ybi_b, ybi_c, ybi_d] -> [Ra..Rd, final_pk]
  def(FN.T0_FOLD4,
    ...emitPairkLevel(4, 8, 11),
    ...emitPairkLevel(3, 4, 8),
    ...emitPairkLevel(2, 2, 5),
    ...emitPairkLevel(1, 1, 2),
  );

  // 18. FOLD_T0_BASE (hoisted A0_ybi + zero-alt-traffic Level 1 + shared 4-level PAIRK; returns raw 17B final_pk!):
  //     Stack in: [A0_pk(1), R1(3), R2(3), R3(3), R4(3), leaf_256B, ybi] -> [13_h, final_pk]
  def(FN.FOLD_T0_BASE,
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi1
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi2
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi3
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi4
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    14, 'PICK', 'MUL', FN.CANON17, 'INVOKE',                // A0_ybi = canon(A0_pk * ybi0)
    'SWAP', ROT5_9B,                                        // [13_h, A0_ybi(2), leaf_rem(1), rot_rem(0)]
    'BEGIN',
      9, 'SPLIT',
      'ROT', 'SIZE', 16, 'SUB', 'SPLIT',
      8, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',
      '2DUP', 'MAX', P, 'LESSTHAN', 'VERIFY',
      '2DUP', 'ADD', 'ROT', 'ROT', 'SUB', P, 'ADD',
      4, 'ROLL', 'BIN2NUM', 'MUL', P, 'MOD',
      4, 'PICK', 'MUL', 'ADD', 'TOALTSTACK',
      'SWAP', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', 'DROP',
    ...Array.from({length: 16}, () => 'FROMALTSTACK'),
    FN.T0_FOLD4, 'INVOKE',
  );

  // 17. FOLD_T1_HOISTED (k1=4, 16 EF elems = 384B, canonical <P on all 3 lanes + shared T0_FOLD4!):
  //     Stack in: [R0(3), R1(3), R2(3), R3(3), leaf_384B, ybi] (12 precomputed alpha1 COLSK items stay untouched!)
  //     Stack out: [12 precomputed..., v_p_0, v_p_1, v_p_2]
  def(FN.FOLD_T1_HOISTED,
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi1
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi2
    'DUP', 'DUP', 'MUL', P, 'MOD',                          // ybi3
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt (top->bot): [ybi0, ybi1, ybi2, ybi3]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
      '2DUP', 'MAX', 3, 'PICK', 'MAX', P, 'LESSTHAN', 'VERIFY',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
    FN.T0_FOLD4, 'INVOKE',
    FN.UNPK_SK, 'INVOKE', INV_16, FN.MULF, 'INVOKE',
  );

  // 19. PACK_FP (reversed 4-quarter x 4-unrolled!): [a_final_3072B] -> [c127_pk, ..., c0_pk]
  //     Splitting 3072B into 4x768B quarters first cuts SPLIT pushed-bytes by 4x!
  {
    const Z9 = new Uint8Array(9);
    const pack1 = [
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
      'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
    ];
    def(FN.PACK_FP,
      768, 'SPLIT', 'SWAP', 'TOALTSTACK',
      768, 'SPLIT', 'SWAP', 'TOALTSTACK',
      768, 'SPLIT', 'SWAP', 'TOALTSTACK',
      // Stack has Q3 (last 768B); alt (top->bot): [Q2, Q1, Q0] -> push 4 quarters counter? Just loop 4 times!
      'TOALTSTACK', 4, 'TOALTSTACK',                       // alt (top->bot): [4, Q3, Q2, Q1, Q0]
      'BEGIN',
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // [..., q_i] | alt: [..., cnt]
        'BEGIN',
          'SIZE', 96, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
          72, 'SPLIT', ...pack1, 'SWAP',
          48, 'SPLIT', ...pack1, 'SWAP',
          24, 'SPLIT', ...pack1, 'SWAP',
          ...pack1,
          'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        'DROP',
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
    );
  }

  // 20. FINAL_EVAL (GH=32, GG=4, straight-line 6 ops/term = ~420k op saved per Tree-1 shard!):
  //     [b0_pk .. b127_pk, u] -> [b0_pk .. b127_pk, u^127, e0, e1, e2]
  {
    const body = [];
    const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];
    body.push(
      'DUP', ...uStep, ...uStep, ...uStep,                  // [u1..u4, u1]
      7, 'TOALTSTACK',                                      // 7 * 4 = 28 more -> u32!
      'BEGIN',
        ...uStep, ...uStep, ...uStep, ...uStep,
        'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
      'UNTIL',
      'DROP', 'FROMALTSTACK', 'DROP',                       // [b0(159)..b127(32), u1(31)..u32(0)]
    );
    for (let g = 3; g >= 0; g--) {
      const accOff = g === 3 ? 0 : 3;
      body.push(159 - 32 * g + accOff, 'PICK');             // S = b_{32g}
      for (let j = 1; j <= 31; j++) {
        body.push(160 - 32 * g - j + accOff, 'PICK', 34 - j + accOff, 'PICK', 'MUL', 'ADD');
      }
      body.push(FN.UNPK_SK, 'INVOKE');
      if (g < 3) {
        body.push(
          'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
          3, 'PICK', FN.MULF, 'INVOKE',
          'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
          FN.ADDE, 'INVOKE',
        );
      }
    }
    // Compute u^127 = u31 * u32^3 % P while dropping u1..u32!
    body.push(
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'DUP', 'DUP', 'MUL', P, 'MOD', 'MUL', P, 'MOD', 'MUL', P, 'MOD',
      'TOALTSTACK',
      ...Array.from({length: 15}, () => '2DROP'),
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    def(FN.FINAL_EVAL, ...body);
  }

  // 22. SQZ_Q_VERIFY (O(1) pos_blob lookup + bitmask!): [st, count, mask1, q_blob, pos_blob] -> []
  //     Verifies q_blob is strictly increasing in [0, mask1), pos_blob has `count` 1-byte indices,
  //     every squeezed x_i == q_blob[pos_i], and every entry of q_blob is hit (seen_mask == (1<<u)-1)!
  def(FN.SQZ_Q_VERIFY,
    // In: [st(4), count(3), mask1(2), q_blob(1), pos_blob(0)]
    'DUP', 'SIZE', 'NIP', 4, 'PICK', 'NUMEQUALVERIFY',     // pos_blob.len == count
    'TOALTSTACK',                                          // alt: [pos_blob]
    'DUP', 'SIZE', 'NIP', 'DUP', 4, 'MOD', 'NOT', 'VERIFY',
    2, 'RSHIFTNUM', 'DUP', 0, 'GREATERTHAN', 'VERIFY',
    'DUP', 4, 'PICK', 'LESSTHANOREQUAL', 'VERIFY',         // [st, count, mask1, q_blob, u]
    -1, 2, 'PICK',
    'BEGIN',
      4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      'DUP', 3, 'ROLL', 'GREATERTHAN', 'VERIFY',
      'SWAP', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', 3, 'PICK', 'LESSTHAN', 'VERIFY',               // q[u-1] < mask1
    // Move pos_blob onto stack below seen4B/blk? Keep pos_blob on TOP of altstack!
    // Stack: [st(4), count(3), mask1(2), q_blob(1), u(0)] | alt: [pos_blob]
    3, 'ROLL', 'DROP',                                     // pos_blob.len ALREADY tracks remaining count!
    Uint8Array.of(0, 0, 0, 0), 0,                          // [st(5), mask1(4), q_blob(3), u(2), seen4B(1), blk(0)]
    'BEGIN',
      5, 'PICK', Uint8Array.of(2), 'CAT', 'OVER', 1, 'NUM2BIN', 'CAT', 'SHA256', // [..., seen4B(2), blk(1), h32B(0)]
      'BEGIN',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'IF',
          1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',  // [..., seen4B(3), blk(2), h_rem(1), pos(0)] | alt: [pos_rem']
          'DUP', 5, 'PICK', 'LESSTHAN', 'VERIFY',          // pos < u! (u at 4+1=5)
          'SWAP', 4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 7, 'PICK', 'MOD', // [..., seen4B, blk, pos, h_rem', x] (mask1 at 7)
          // Read q_blob[pos] (depths: 0=x, 1=h_rem', 2=pos, 3=blk, 4=seen4B, 5=u, 6=q_blob):
          6, 'PICK', 3, 'PICK', 2, 'LSHIFTNUM',
          'SPLIT', 'NIP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
          'NUMEQUALVERIFY',                                // q_blob[pos] == x! -> [..., seen4B(3), blk(2), pos(1), h_rem'(0)]
          'SWAP', 1, 'SWAP', 'LSHIFTNUM', 4, 'NUM2BIN',    // [..., seen4B(3), blk(2), h_rem'(1), bit4B(0)]
          3, 'ROLL', 'OR', 'ROT', 'ROT',                   // [..., seen4B'(2), blk(1), h_rem'(0)]
        'ELSE',
          'TOALTSTACK', 'DROP', new Uint8Array(0),
        'ENDIF',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP', '1ADD',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'DROP',                        // [st, mask1, q_blob, u, seen4B]
    B0, 'CAT', 'BIN2NUM',
    1, 'ROT', 'LSHIFTNUM', '1SUB', 'NUMEQUALVERIFY',
    '2DROP', 'DROP',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
