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
export const INV_8 = fInv(8n);

// 26-byte slot parameters for PAIRK (4 unreduced fold levels: max lane < 53 * P^3 < 2^198; BIAS = 64 * P^3 < 2^199 < 2^207)
export const SK = 26;
export const SHK = 8 * SK; // 208 bits
const B_SLOT = 1n << BigInt(SHK);
const BIAS_LANE = 64n * P * P * P;
const BIAS_PACKED = BIAS_LANE * (1n + B_SLOT + B_SLOT * B_SLOT);

// 17-byte slot parameters for MULE & FINAL_EVAL (GH=16: 16 * P^2 < 2^132 < 2^135)
export const SL = 17;
export const SHL = 8 * SL; // 136 bits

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
const ROT5_BLOB = Uint8Array.from(Buffer.concat(ROTS[5].map(u64le)));

export const W24_INV = fInv(twoAdicGen(24));
export const W23_INV = fInv(twoAdicGen(23));
export const W19 = twoAdicGen(19);
export const W20 = twoAdicGen(20);
export const G1_INV = fInv(G1_SHIFT);
export const G1_8 = fPow(G1_SHIFT, 8);

// 4-bit radix-16 power table helper for fast POW_F (5 iterations for 20-bit exponents!)
export function makePow16Table(base) {
  const parts = [];
  let cur = 1n;
  for (let i = 0; i < 16; i++) {
    parts.push(u64le(cur));
    cur = (cur * base) % P;
  }
  return Uint8Array.from(Buffer.concat(parts));
}

export const FN = {
  MULE: 1,
  SQE: 2,
  ADDE: 3,
  SUBE: 4,
  MULF: 5,
  UNP_F: 6,
  UNP_EF: 7,
  PK_EF: 8,
  POW_F: 9,
  SQZ_EF: 10,
  CHK_POW: 11,
  MERKLE_PRUNED: 12,
  COLSK: 13,
  PAIRK: 14,
  UNPK_SK: 15,
  FOLD_T0_HOISTED: 16,
  FOLD_T1_HOISTED: 17,
  EQ_POW10: 18,
  PACK_FP: 19,
  FINAL_EVAL: 20,
  INSERT_SORT_U32: 21,
  SQZ_Q_SORTED: 22,
  // Head ops (IDs 23..40)
  SC_DEG2: 23,
  SC_DEG5: 24,
  EVAL_EQ10: 25,
  EVAL_EQ5: 26,
  EVAL_AIR: 27,
  EVAL_NEXT: 28,
  EVAL_W0: 29,
  EVAL_EQ_POW10_EF: 30,
  EVAL_FINAL_MLE: 31,
  // Role IDs (IDs 50..55)
  ROLE_HEAD: 50,
  ROLE_CODE: 51,
  ROLE_T0P0: 52,
  ROLE_T0P1: 53,
  ROLE_T1P0: 54,
  ROLE_T1P1: 55,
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

  // 7. UNP_EF: [24B] -> [a0, a1, a2] (canonical < P)
  def(FN.UNP_EF,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 8. PK_EF: [a0, a1, a2] -> [24B]
  def(FN.PK_EF,
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'TOALTSTACK',
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'TOALTSTACK',
    9, 'NUM2BIN', 8, 'SPLIT', 'DROP',
    'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
  );

  // 9. POW_F: [tbl_128B, exp] -> [base^exp mod P] for 20-bit exp (4-bit radix-16 window: 5 nibbles, 16 sq + 4 mul!)
  //    Also keep generic POW_F_GEN? No, all 4 WHIR exponents are 19-20 bits on fixed bases (W24_INV, W19, W23_INV, W20)!
  //    tbl_128B = concat(base^0 .. base^15 as 8B LE).
  {
    const sq4 = ['DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD', 'DUP', 'MUL', P, 'MOD'];
    // Helper: lookup nib (0..15) in tbl at depth `d`:
    const lut = (d) => [
      8, 'MUL', d + 1, 'PICK', 'SWAP',
      'DUP', 'IF', 'SPLIT', 'NIP', 'ELSE', 'DROP', 'ENDIF',
      8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    ];
    def(FN.POW_F,
      // In: [tbl, exp]
      // Extract 5 nibbles: n4=(exp>>16)&15, n3=(exp>>12)&15, n2=(exp>>8)&15, n1=(exp>>4)&15, n0=exp&15
      'DUP', 16, 'RSHIFTNUM', ...lut(1),                   // [tbl, exp, acc = base^n4]
      ...sq4, 'OVER', 12, 'RSHIFTNUM', 16, 'MOD', ...lut(2), 'MUL', P, 'MOD',
      ...sq4, 'OVER', 8, 'RSHIFTNUM', 16, 'MOD', ...lut(2), 'MUL', P, 'MOD',
      ...sq4, 'OVER', 4, 'RSHIFTNUM', 16, 'MOD', ...lut(2), 'MUL', P, 'MOD',
      ...sq4, 'SWAP', 16, 'MOD', ...lut(1), 'MUL', P, 'MOD',
      'NIP',                                               // [acc]
    );
  }

  // 10. SQZ_EF: [st] -> [st', c0, c1, c2]
  def(FN.SQZ_EF,
    Uint8Array.of(1), 'CAT', 'SHA256', 'DUP',
    8, 'SPLIT', 8, 'SPLIT', 8, 'SPLIT', 'DROP',
    B0, 'CAT', 'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 11. CHK_POW: [st, nonce_8B, thresh] -> [st']
  def(FN.CHK_POW,
    'ROT', 'ROT', 'CAT', 'SHA256', 'DUP',
    4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
    'ROT', 'LESSTHAN', 'VERIFY',
  );

  // 12. MERKLE_PRUNED: [root_32B, height, layer_blob, sibs_blob] -> []
  def(FN.MERKLE_PRUNED,
    new Uint8Array(0), 'TOALTSTACK',
    'DUP', 'SIZE', 'NIP', 'IF',
      'BEGIN',
        'DUP', 'SIZE', 'NIP', 512, 'GREATERTHAN',
        'IF', 'SIZE', 512, 'SUB', 'SPLIT', 'TOALTSTACK', 0,
        'ELSE', 'TOALTSTACK', 1, 'ENDIF',
      'UNTIL',
    'ELSE', 'DROP', 'ENDIF',
    'BEGIN',
      new Uint8Array(0), 'SWAP',
      'BEGIN',
        4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        'SWAP', 32, 'SPLIT',
        'DUP', 'SIZE', 'NIP', 0, 'GREATERTHAN',
        3, 'PICK', 2, 'MOD', 'NOT', 'BOOLAND',
        'IF',
          'DUP', 4, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM',
          3, 'PICK', '1ADD', 'NUMEQUAL',
        'ELSE', 0, 'ENDIF',
        'IF',
          4, 'SPLIT', 'NIP', 32, 'SPLIT',
          'ROT', 'ROT', 'CAT', 'SHA256', 'SWAP',
        'ELSE',
          'FROMALTSTACK', 32, 'SPLIT',
          'DUP', 'SIZE', 'NIP', 'IF', 'TOALTSTACK', 'ELSE', 'DROP', 'ENDIF',
          'SWAP', 'TOALTSTACK',
          2, 'PICK', 2, 'MOD', 'IF', 'SWAP', 'ENDIF',
          'CAT', 'SHA256',
          'FROMALTSTACK',
        'ENDIF',
        'ROT', 1, 'RSHIFTNUM', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP',
        'ROT', 'CAT',
        'ROT', 'SWAP', 'CAT',
        'SWAP',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
      'SWAP', '1SUB', 'DUP', 'NOT', 'ROT', 'SWAP',
    'UNTIL',
    'FROMALTSTACK', 'SIZE', 'NIP', 'NOT', 'VERIFY',
    'NIP',
    'SWAP', Uint8Array.of(0, 0, 0, 0), 'SWAP', 'CAT',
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

  // 14. PAIRK: [R0, R1, R2, v0_pk, v1_pk, xi] -> [out_pk]
  def(FN.PAIRK,
    'TOALTSTACK',
    '2DUP', 'ADD', 'TOALTSTACK',
    'SUB', BIAS_PACKED, 'ADD',
    3 * SK, 'NUM2BIN', SK, 'SPLIT', SK, 'SPLIT',
    'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL',
    'SWAP', 'BIN2NUM', P, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
    'SWAP', 'BIN2NUM', P, 'MOD', 'ROT', 'MUL', 'ADD',
    'FROMALTSTACK', 'SWAP', 'FROMALTSTACK', 'MUL', 'ADD',
  );

  // 15. UNPK_SK: [v_pk] -> [v0, v1, v2]
  def(FN.UNPK_SK,
    3 * SK, 'NUM2BIN', SK, 'SPLIT', SK, 'SPLIT',
    'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD', 'TOALTSTACK',
    'BIN2NUM', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 16. FOLD_T0_HOISTED:
  //     Stack in: [pa0, R1_0,R1_1,R1_2, R2_0,R2_1,R2_2, R3_0,R3_1,R3_2, R4_0,R4_1,R4_2, leaf_256B, ybi]
  //     (The 13 precomputed alpha items stay untouched at the bottom! Only leaf_256B and ybi are consumed!)
  //     Stack out: [13 precomputed items..., v_r_0, v_r_1, v_r_2]
  //     Saves 4x UNP_EF + 4x MULF + 4x COLSK per query!
  {
    const body = [];
    // Stack: [pa0(d=14), R1(3), R2(3), R3(3), R4(3), leaf(d=1), ybi(d=0)]
    // Step 0: loop 16 pairs of leaf_256B using ROT5_BLOB (compact & fast!):
    //   For each pair: s_diff = ((v0 - v1 + P) * rot_m % P) * ybi % P; out_m = (v0 + v1) + s_diff * pa0!
    //   Keep [ybi, rot_rem, leaf_rem] on top? Even simpler: keep ybi on altstack? No, push out_0..out_15 onto stack!
    //   Wait: during step 0, put [pa0, R1..R4] at bottom, push ybi to altstack?
    //   Better: compute ybi_0..ybi_4 ONCE at start (ybi0, ybi1=ybi0^2, ybi2=ybi1^2, ybi3=ybi2^2, ybi4=ybi3^2) and push ybi4..ybi1 to altstack!
    body.push(
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi1
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi2
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi3
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi4
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt (top->bot): [ybi1, ybi2, ybi3, ybi4]
    );
    // Stack: [pa0(d=14), R1..R4(12), leaf_256B(d=1), ybi0(d=0)]
    // Run 16 base pairs in a loop! Keep [ybi0, pa0_copy] right below outputs?
    // Even faster: copy pa0 (at depth 14) ONCE -> [..., leaf, ybi0, pa0] -> push [rot5, leaf] on top!
    body.push(
      14, 'PICK',                                           // [..., leaf, ybi0, pa0]
      'ROT', ROT5_BLOB,                                     // [..., ybi0, pa0, leaf_256B, rot5_128B]
      // Wait: if we push out_0..out_15 onto ALTSTACK during the loop, main stack stays depth 4!
      // Altstack currently has [ybi4, ybi3, ybi2, ybi1] (top=ybi1).
      // If we push out_0..out_15 onto altstack, they pop in REVERSE order out_15..out_0 (which is fine, we pop them onto main stack as [out_15..out_0] -> no, wait: if we push out_0 first, out_15 is on top, so popping 16 gives [out_15, ..., out_0] reversed!).
      // Instead, keep out_0..out_15 on MAIN stack by putting [ybi0, pa0, leaf, rot] on ALTSTACK?
      // Wait: just copy ybi0 and pa0 to top, keep `rot` and `leaf` on top! Depth grows by 1 each iteration, which is why unrolled or keeping ybi0/pa0 at fixed offset from TOP works!
      // LOOK! Put `[ybi0, pa0]` on ALTSTACK? No — if we loop pushing `out_m` to MAIN stack, `leaf` and `rot` stay on TOP of main stack, and `ybi0, pa0` sit on TOP of ALTSTACK!
      // Check that!!
      //   Main stack during loop: [13 precomputed, out_0..out_{m-1}, ybi0, pa0, leaf_rem, rot_rem] -> NO!
      //   If `out_m` is pushed BELOW `[ybi0, pa0, leaf_rem, rot_rem]`, you'd roll 4 items — `4 ROLL` is tiny!
      //   WAIT A SECOND! Trace `[..., ybi0, pa0, leaf_rem, rot_rem]` (top 4 items are ALWAYS at depth 0,1,2,3!):
      //     Each iteration pops v0, v1 from leaf_rem, rot_m from rot_rem, computes out_m, and puts out_m at depth 4? No, `TOALTSTACK`!
      //   Wait: if we iterate `m = 15 down to 0` (popping from BACK of leaf_rem and rot_rem) and push `out_m` onto ALTSTACK,
      //   then popping 16 items from ALTSTACK gives `[out_0, out_1, ..., out_15]` IN EXACT ORDER!!
      //   AND main stack stays `[..., ybi0, pa0, leaf_rem, rot_rem]` (depth 0,1,2,3 FIXED!!)!
      //   LET'S CHECK THAT!
      //     Push order onto altstack: out_15, out_14, ..., out_0 (top = out_0).
      //     Pop 16 times from altstack onto main stack: out_0, out_1, ..., out_15 (top = out_15)!
      //     EXACT ORDER `[v0, v1, ..., v15]`!!
    );
    // Clean Step 0 loop (m = 15 down to 0, pushing out_m onto altstack!):
    // Stack: [..., ybi0(d=3), pa0(d=2), leaf_rem(d=1), rot_rem(d=0)]
    body.push(
      'BEGIN',
        'SIZE', 8, 'SUB', 'SPLIT', B0, 'CAT', 'BIN2NUM',    // [..., ybi0, pa0, leaf_rem, rot_rem', rot_m]
        'ROT', 'SIZE', 16, 'SUB', 'SPLIT',                  // [..., ybi0, pa0, rot_rem', rot_m, leaf_rem', pair16B]
        8, 'SPLIT', FN.UNP_F, 'INVOKE', 'SWAP', FN.UNP_F, 'INVOKE', 'SWAP', // [..., ybi0, pa0, rot_rem', rot_m, leaf_rem', v0, v1]
        '2DUP', 'ADD', 'TOALTSTACK',                        // alt: [..., sum]
        'SUB', P, 'ADD', 'SWAP', 'TOALTSTACK',              // [..., ybi0, pa0, rot_rem', rot_m, diff] | alt: [..., sum, leaf_rem']
        'MUL', P, 'MOD',                                    // [..., ybi0, pa0, rot_rem', diff*rot_m]
        3, 'PICK', 'MUL', P, 'MOD',                         // [..., ybi0, pa0, rot_rem', diff*rot_m*ybi0 % P]
        2, 'PICK', 'MUL',                                   // [..., ybi0, pa0, rot_rem', s*pa0]
        'FROMALTSTACK', 'FROMALTSTACK',                     // [..., ybi0, pa0, rot_rem', s*pa0, leaf_rem', sum]
        'ROT', 'ADD',                                       // [..., ybi0, pa0, rot_rem', leaf_rem', out_m]
        'TOALTSTACK',                                       // [..., ybi0, pa0, rot_rem', leaf_rem'] | alt: [..., out_m]
        'SWAP',                                             // [..., ybi0, pa0, leaf_rem', rot_rem']
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP', '2DROP',                                     // [13 precomputed] | alt: [ybi4..ybi1, out_15..out_0]
    );
    // Pop out_0..out_15 onto main stack!
    for (let i = 0; i < 16; i++) body.push('FROMALTSTACK'); // [pa0, R1(3), R2(3), R3(3), R4(3), v0..v15]

    // Now Steps s = 1, 2, 3, 4 (pairs = 8, 4, 2, 1):
    // Depth of R_s(3) right below v0..v_{2p-1}:
    //   All 13 precomputed are [pa0(idx 0), R1(1..3), R2(4..6), R3(7..9), R4(10..12)].
    //   With 2p values above them (total 13 + 2p items), R_s starts at depth:
    //     s=1 (2p=16): R1_0 at depth 16 + 11 = 27, R1_1 at 26, R1_2 at 25!
    //     s=2 (2p=8):  R2_0 at depth 8 + 8 = 16,  R2_1 at 15, R2_2 at 14!
    //     s=3 (2p=4):  R3_0 at depth 4 + 5 = 9,   R3_1 at 8,  R3_2 at 7!
    //     s=4 (2p=2):  R4_0 at depth 2 + 2 = 4,   R4_1 at 3,  R4_2 at 2!
    const stepSpec = [
      {s: 1, ord: 4, pairs: 8, rOff: 11},
      {s: 2, ord: 3, pairs: 4, rOff: 8},
      {s: 3, ord: 2, pairs: 2, rOff: 5},
      {s: 4, ord: 1, pairs: 1, rOff: 2},
    ];
    for (const {ord, pairs, rOff} of stepSpec) {
      // Pop ybi_s from altstack, pick R_s(3) to top: [..., v0..v_{2p-1}, ybi_s, R_s0, R_s1, R_s2]
      const baseD = 2 * pairs + rOff;
      body.push(
        'FROMALTSTACK',                                     // [..., v0..v_{2p-1}, ybi_s]
        baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK', // [..., v0..v_{2p-1}, ybi_s, R0, R1, R2]
      );
      // Fold pairs m = pairs-1 down to 0, pushing out_m onto altstack!
      // Stack at pair m: [..., v0..v_{2m+1}, ybi_s(d=3), R0(d=2), R1(d=1), R2(d=0)]
      //   v_{2m} is at depth 5, v_{2m+1} is at depth 4!
      for (let m = pairs - 1; m >= 0; m--) {
        const rot = ROTS[ord][m];
        body.push(
          2, 'PICK', 2, 'PICK', 2, 'PICK',                  // [..., v_{2m}, v_{2m+1}, ybi, R0..2, R0..2]
          8, 'ROLL', 8, 'ROLL',                             // [..., ybi, R0..2, R0..2, v_{2m}, v_{2m+1}]
          8, 'PICK', ...(rot === 1n ? [] : [rot, 'MUL', P, 'MOD']), // xi = ybi * rot % P (ybi is at depth 8!)
          FN.PAIRK, 'INVOKE',
          'TOALTSTACK',
        );
      }
      body.push('2DROP', '2DROP');                          // drop ybi_s, R0, R1, R2
      for (let m = 0; m < pairs; m++) body.push('FROMALTSTACK'); // [..., out_0..out_{p-1}]
    }
    // Stack: [13 precomputed, out_0]
    body.push(FN.UNPK_SK, 'INVOKE', INV_32, FN.MULF, 'INVOKE');
    def(FN.FOLD_T0_HOISTED, ...body);
  }

  // 17. FOLD_T1_HOISTED:
  //     Stack in: [R0(3), R1(3), R2(3), leaf_192B, ybi]  (9 precomputed alpha1 COLSK items stay untouched!)
  //     Stack out: [9 precomputed..., v_p_0, v_p_1, v_p_2]
  {
    const body = [];
    // Compute ybi0, ybi1=ybi0^2, ybi2=ybi1^2 -> push ybi2, ybi1, ybi0 onto altstack (top = ybi0)
    body.push(
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi1
      'DUP', 'DUP', 'MUL', P, 'MOD',                        // ybi2
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',             // alt (top->bot): [ybi0, ybi1, ybi2]
    );
    // Unpack 8 EFs from leaf_192B into 26B-slot packed numbers on main stack!
    body.push(
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK',                          // [..., v_iB] | alt: [..., leaf_rem]
        FN.UNP_EF, 'INVOKE',
        SHK, 'LSHIFTNUM', 'ADD', SHK, 'LSHIFTNUM', 'ADD',   // [..., v_i_pk]
        'FROMALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
    );
    // Stack: [R0(3), R1(3), R2(3), v0..v7]
    const stepSpec = [
      {ord: 3, pairs: 4, rOff: 8},
      {ord: 2, pairs: 2, rOff: 5},
      {ord: 1, pairs: 1, rOff: 2},
    ];
    for (const {ord, pairs, rOff} of stepSpec) {
      const baseD = 2 * pairs + rOff;
      body.push(
        'FROMALTSTACK',
        baseD + 1, 'PICK', baseD + 1, 'PICK', baseD + 1, 'PICK',
      );
      for (let m = pairs - 1; m >= 0; m--) {
        const rot = ROTS[ord][m];
        body.push(
          2, 'PICK', 2, 'PICK', 2, 'PICK',
          8, 'ROLL', 8, 'ROLL',
          8, 'PICK', ...(rot === 1n ? [] : [rot, 'MUL', P, 'MOD']),
          FN.PAIRK, 'INVOKE',
          'TOALTSTACK',
        );
      }
      body.push('2DROP', '2DROP');
      for (let m = 0; m < pairs; m++) body.push('FROMALTSTACK');
    }
    body.push(FN.UNPK_SK, 'INVOKE', INV_8, FN.MULF, 'INVOKE');
    def(FN.FOLD_T1_HOISTED, ...body);
  }

  // 18. EQ_POW10: [z_base, r1_full_240B] -> [eq0, eq1, eq2]
  def(FN.EQ_POW10,
    24, 'SPLIT', 'TOALTSTACK',
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    3, 'PICK', 'DUP', 'ADD', P - 1n, 'ADD', P, 'MOD',
    FN.MULF, 'INVOKE',
    'ROT', 3, 'PICK', P + 1n, 'SWAP', 'SUB', 'ADD', P, 'MOD', 'ROT', 'ROT',
    3, 'ROLL', 'DUP', 'MUL', P, 'MOD', 'FROMALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
      3, 'PICK', 'DUP', 'ADD', P - 1n, 'ADD', P, 'MOD',
      FN.MULF, 'INVOKE',
      'ROT', 3, 'PICK', P + 1n, 'SWAP', 'SUB', 'ADD', P, 'MOD', 'ROT', 'ROT',
      3, 'ROLL', 'DUP', 'MUL', P, 'MOD', 'TOALTSTACK',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 19. PACK_FP: [a_final_3072B] -> [c0_pk, ..., c127_pk] (128 Kronecker-17B-slot VM numbers)
  {
    const Z9 = new Uint8Array(9);
    def(FN.PACK_FP,
      'BEGIN',
        192, 'SPLIT', 'TOALTSTACK',
        'BEGIN',
          24, 'SPLIT', 'TOALTSTACK',
          8, 'SPLIT', 8, 'SPLIT',
          B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY', 'DROP', // wait: HEAD already verified a_final < P!
          // Let's keep PACK_FP pure byte-expansion since HEAD verifies canonical a_final!
          'DROP', // placeholder replaced below
        'UNTIL',
      'UNTIL',
    );
    defs.pop();
    def(FN.PACK_FP,
      'BEGIN',
        192, 'SPLIT', 'TOALTSTACK',
        'BEGIN',
          24, 'SPLIT', 'TOALTSTACK',
          8, 'SPLIT', 8, 'SPLIT',
          B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
          'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
          'FROMALTSTACK',
          'DUP', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        'DROP',
        'FROMALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
    );
  }

  // 20. FINAL_EVAL (GH=16, GG=8!): [c0_pk .. c127_pk, z_p] -> [c0_pk .. c127_pk, e0, e1, e2]
  //     8 groups of 16 coeffs in 17-byte slots (16 * P^2 < 2^132 < 2^135)!
  //     Only 8 slot unpacks + 7 MULF + 7 ADDE per query!
  {
    const body = [];
    // Compute z1..z15 and z16: [c0..c127, z1..z15, z16] (16 items above c0..c127)
    body.push('DUP'); // [..., z, z1]
    for (let j = 2; j <= 15; j++) {
      body.push('DUP', j, 'PICK', 'MUL', P, 'MOD');
    }
    body.push('DUP', 15, 'PICK', 'MUL', P, 'MOD'); // z16
    body.push(15, 'ROLL', 'DROP');                 // [c0..c127, z1..z15, z16]
    // Push acc = (0, 0, 0): depths from top:
    //   0=a2, 1=a1, 2=a0, 3=z16, 4=z15, ..., 18=z1 (so z_j is at depth 19 - j!)
    //   c_k is at depth 19 + (127 - k) = 146 - k!
    body.push(0, 0, 0);
    for (let g = 7; g >= 0; g--) {
      body.push(146 - (16 * g), 'PICK');
      for (let j = 1; j <= 15; j++) {
        // With S on top (+1 depth): c_k is at 147 - (16*g+j), then pushing c_k adds +1 so z_j is at (19 - j + 2) = 21 - j!
        body.push(147 - (16 * g + j), 'PICK', 21 - j, 'PICK', 'MUL', 'ADD');
      }
      body.push(
        3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
        'BIN2NUM', P, 'MOD', 'TOALTSTACK',
        'BIN2NUM', P, 'MOD', 'TOALTSTACK',
        'BIN2NUM', P, 'MOD',
        'FROMALTSTACK', 'FROMALTSTACK',
      );
      if (g === 7) {
        body.push(5, 'ROLL', 'DROP', 4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP');
      } else {
        body.push(
          'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
          3, 'PICK', FN.MULF, 'INVOKE',
          'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
          FN.ADDE, 'INVOKE',
        );
      }
    }
    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < 8; i++) body.push('2DROP'); // drop z1..z16 (16 items)
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.FINAL_EVAL, ...body);
  }

  // 21. INSERT_SORT_U32: [sorted_blob, x_num] -> [sorted_blob']
  def(FN.INSERT_SORT_U32,
    new Uint8Array(0), 'ROT', 'ROT', 'SWAP',
    'BEGIN',
      'DUP', 'SIZE', 'NIP', 'NOT',
      'IF',
        'DROP', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP', 'CAT',
        new Uint8Array(0), 1,
      'ELSE',
        4, 'SPLIT', 'SWAP', 'DUP', B0, 'CAT', 'BIN2NUM',
        3, 'PICK', '2DUP', 'NUMEQUAL',
        'IF',
          '2DROP', 'SWAP', 'CAT', 'ROT', 'SWAP', 'CAT', 'NIP',
          new Uint8Array(0), 1,
        'ELSE',
          'GREATERTHAN',
          'IF',
            'SWAP', 'CAT',
            'SWAP', 5, 'NUM2BIN', 4, 'SPLIT', 'DROP',
            'SWAP', 'CAT', 'CAT',
            new Uint8Array(0), 1,
          'ELSE',
            3, 'ROLL', 'SWAP', 'CAT', 'ROT', 'ROT',
            0,
          'ENDIF',
        'ENDIF',
      'ENDIF',
    'UNTIL',
    'DROP',
  );

  // 22. SQZ_Q_SORTED: [st, count, mask1] -> [st', sorted_u32_blob]
  def(FN.SQZ_Q_SORTED,
    'SWAP', 0, new Uint8Array(0), 'ROT',
    'BEGIN',
      4, 'PICK', Uint8Array.of(2), 'CAT', 3, 'PICK', 1, 'NUM2BIN', 'CAT', 'SHA256',
      'DUP', 'TOALTSTACK',
      'BEGIN',
        'OVER', 'IF',
          4, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
          5, 'PICK', 'MOD',
          3, 'ROLL', 'SWAP', FN.INSERT_SORT_U32, 'INVOKE',
          'ROT', '1SUB', 'ROT',
        'ELSE',
          'DROP', new Uint8Array(0),
        'ENDIF',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
      'DUP', 'IF', 'FROMALTSTACK', 'DROP', 'ENDIF',
      'ROT', '1ADD', 'ROT', 'ROT',
      'DUP', 'NOT',
    'UNTIL',
    'DROP', 'NIP', 'NIP', 'NIP', 'FROMALTSTACK', 'SWAP',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
