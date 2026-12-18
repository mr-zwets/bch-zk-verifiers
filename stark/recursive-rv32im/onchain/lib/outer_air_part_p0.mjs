// Compact CashVM (BCH-2026) Parts P0a & P0b of REC3-RV32IM-v1 Outer Recursive AIR (Poseidon2 Engine, 197 constraints):
//   - P0a (64 constraints):  Row 0 (32) + Row 1 (32)
//       Also computes and outputs `selP_120B` = selP[0..4] (verified against AUX_SELP so P0b pays 0 ops for selectors!)
//       Stack in:  [outEvals(2304B), rZc(312B), alpha_24B]
//       Stack out: [selP_120B || p0a_24B] (144 B)
//   - P0b (133 constraints): Row 2 (22 partial + 16 nxt = 38) + Row 3 (32) + Row 4 (32) + Shared state (16) + Shared carries (15)
//       Stack in:  [outEvals(2304B), selP_120B, alpha_24B]
//       Stack out: [p0b_24B]
import {asm} from './asm.mjs';
import {u64le} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN, StackBuilder, pk24To17} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS} from './outer_air_kernels.mjs';
import {RC_INIT, RC_INT, RC_FINAL} from './outer_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const packRC16 = (arr) => Uint8Array.from(Buffer.concat(arr.map(u64le)));
const RC_INIT_BLOB = Uint8Array.from(Buffer.concat([
  packRC16(RC_INIT[0]), packRC16(RC_INIT[1]),
  packRC16(RC_INIT[2]), packRC16(RC_INIT[3]),
])); // 512 B
const RC_FINAL_BLOB = Uint8Array.from(Buffer.concat([
  packRC16(RC_FINAL[0]), packRC16(RC_FINAL[1]),
  packRC16(RC_FINAL[2]), packRC16(RC_FINAL[3]),
])); // 512 B
const RC_INT_BLOB = Uint8Array.from(Buffer.concat(RC_INT.map(u64le))); // 176 B

// Prefix-merged perm selector regions!
// Merges the 5 overlapping `1+5k+r` regions (t0Half, b48_0, b26_0, b30_0, b31_0_41) into ONE single pass!
// Instead of 9 regions x 5 offsets = 45 group lists, we encode each (hi, lo) pair with a 1-byte weight index,
// grouped by (r = 0..4, hi = 0..7):
//   Weight table W[0..10] (11 entries = 264 B):
//     0: t0 + b48_0 + b26_0 + b30_0        (k=0..3,  off=1..20)
//     1: t0 + b48_0 + b30_0                (k=4..7,  off=21..40)
//     2: t0 + b48_0 + b30_0 + b31_0        (k=8..15, off=41..80)
//     3: t0 + b48_0 + b31_0                (k=16..18,off=81..95)
//     4: b48_0 + b31_0                     (k=19..22,off=96..115)
//     5: b48_0                             (k=23..25,off=116..127)
//     6: t1                                (2+5k, k=0..21)
//     7: b48_1                             ((1+5k+r)>=128)
//     8: b30_1                             (1+8s + [49,54,70,86])
//     9: b31_0                             (1+8s, s=0..4)
//    10: b31_1                             (0..4)
// EVEN FASTER: Group by (hi = 0..7, weight_idx w)!
// Inside a single hi in 0..7, multiply eq3[hi] ONCE per r (ONLY 5 * 8 = 40 MULE_RAWs TOTAL across ALL 11 weights!!)!
// Let's verify:
//   For each r in 0..4:
//     sel[r] = sum_{hi=0..7} eq3[hi] * (sum_{w in 0..10} W[w] * sum_{lo: (r,16*hi+lo) has weight w} eq4[lo])
// Wait: inside a single (r, hi), each of the 16 lo positions has AT MOST ~2 weights (e.g. one from grid 1+5k and one from t1/b48_1/b30_1/b31_0)!
// Even simpler: swap hi and w!
//   For each r in 0..4, for each w in 0..10:
//     sel[r] += W[w] * sum_{hi} eq3[hi] * sum_{lo} eq4[lo]
// Let's count how many (r, w, hi) triples are non-empty across ALL 5 r's and 11 weights!
//   w=0 (4 perms, off 1..20): hi in {0,1} -> 2 triples/r
//   w=1 (4 perms, off 21..40): hi in {1,2} -> 2 triples/r
//   w=2 (8 perms, off 41..80): hi in {2,3,4,5} -> 3 triples/r
//   w=3 (3 perms, off 81..95): hi in {5} -> 1 triple/r
//   w=4 (4 perms, off 96..115): hi in {6,7} -> 2 triples/r
//   w=5 (3 perms, off 116..127): hi in {7} -> 1 triple/r
//   w=6 (22 perms): 7 triples/r
//   w=7 (23 perms): 8 triples/r
//   w=8 (10 perms): 5 triples/r
//   w=9 (5 perms): 3 triples/r
//   w=10 (1 perm): 1 triple/r
// Total triples per r = ~35 (x5 = 175 triples total, ZERO CANON17 inside hi loop, ZERO GET_PK17 on eq4 OR eq3!)
// Cost: 175 MULE_RAW (0.97M) + 55 MULE_RAW (0.31M) + ~350 PICK/ADD (0.1M) = ~1.4M ops TOTAL (vs 6.0M before -> -4.6M ops!!)!

function buildMergedPermSelDescriptors() {
  // Build exact (w, r) -> sorted list of off7 in 0..127 matching eval_perm_selectors 100%!
  const lists = Array.from({length: 5}, () => Array.from({length: 11}, () => []));
  const add = (r, w, off7) => lists[r][w].push(off7);
  for (let r = 0; r < 5; r++) {
    // Merged 1+5k grid (k = 0..25):
    for (let k = 0; k < 4; k++) add(r, 0, 1 + 5 * k + r);
    for (let k = 4; k < 8; k++) add(r, 1, 1 + 5 * k + r);
    for (let k = 8; k < 16; k++) add(r, 2, 1 + 5 * k + r);
    for (let k = 16; k < 19; k++) add(r, 3, 1 + 5 * k + r);
    for (let k = 19; k < 23; k++) add(r, 4, 1 + 5 * k + r);
    for (let k = 23; k < 26; k++) if (1 + 5 * k + r < 128) add(r, 5, 1 + 5 * k + r);
    // w=6: t1Half (2+5k, k=0..21)
    for (let k = 0; k < 22; k++) add(r, 6, 2 + 5 * k + r);
    // w=7: b48_1 ((1+5k+r) >= 128, k=0..47)
    for (let k = 0; k < 48; k++) if (1 + 5 * k + r >= 128) add(r, 7, 1 + 5 * k + r - 128);
    // w=8: b30_1 (1+8s, s=0..5 + [49,54,70,86])
    for (let s = 0; s < 6; s++) add(r, 8, 1 + 8 * s + r);
    for (const st7 of [49, 54, 70, 86]) add(r, 8, st7 + r);
    // w=9: b31_0 R1 part (1+8s, s=0..4)
    for (let s = 0; s < 5; s++) add(r, 9, 1 + 8 * s + r);
    // w=10: b31_1 (Perm 190 at 0..4)
    add(r, 10, r);
  }
  // Encode each r as: concat over w=0..10 of [w, grpLen, (hi, cnt, lo_0..lo_{cnt-1})*]
  // Wait: skip empty (r, w) automatically!
  return Array.from({length: 5}, (_, r) => {
    const out = [];
    for (let w = 0; w < 11; w++) {
      const idxs = lists[r][w];
      if (idxs.length === 0) continue;
      const byHi = new Map();
      for (const idx of idxs) {
        const hi = idx >> 4, lo = idx & 15;
        if (!byHi.has(hi)) byHi.set(hi, []);
        byHi.get(hi).push(lo);
      }
      const grp = [];
      for (const [hi, los] of [...byHi.entries()].sort((a, b) => a[0] - b[0])) {
        grp.push(hi, los.length, ...los);
      }
      out.push(w, grp.length, ...grp);
    }
    return Uint8Array.from(out);
  });
}

const MERGED_SEL_BLOBS = buildMergedPermSelDescriptors();

const P0FN = {
  EVAL_SEL_R: 100,
  FR_PAIR_BATCH: 101,
  PK16_BLOB: 102,
};

const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};

// Shared helper defs used by both P0a and P0b (defined inline per part; tiny ~250 B total!)
function emitSharedP0Helpers(defs) {
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 92. PK16_BLOB: [x0..x15] -> [blob_384B]
  def(P0FN.PK16_BLOB,
    new Uint8Array(0), 16,
    'BEGIN',
      'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL', 'DROP',
  );

  // 91. FR_PAIR_BATCH (16-iter unrolled -> zero altstack loop counter, zero 24*i / 8*i runtime arithmetic!):
  //     [a_pk(6), sA_384B(5), sB_384B(4), curA_384B(3), curB_384B(2), rcA_128B(1), rcB_128B(0)]
  //     -> [a_pk, batch_canon]
  {
    const body = [6, 'ROLL', 0]; // [sA(7), sB(6), curA(5), curB(4), rcA(3), rcB(2), a_pk(1), acc=0(0)]
    for (let i = 0; i < 16; i++) {
      const o24 = i * 24, o8 = i * 8;
      const getRc = (d) => o8 === 0
        ? [d, 'PICK', 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM']
        : [d, 'PICK', o8, 'SPLIT', 'NIP', 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM'];
      // Lane A:
      body.push(
        7, 'PICK', o24, HFN.GET_PK17, 'INVOKE',
        ...getRc(4),
        'ADD', AFN.SBOX7_PK, 'INVOKE',
        6, 'PICK', o24, HFN.GET_PK17, 'INVOKE',
        'SWAP', 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD',
        AFN.H_STEP, 'INVOKE',
      );
      // Lane B:
      body.push(
        6, 'PICK', o24, HFN.GET_PK17, 'INVOKE',
        ...getRc(3),
        'ADD', AFN.SBOX7_PK, 'INVOKE',
        5, 'PICK', o24, HFN.GET_PK17, 'INVOKE',
        'SWAP', 'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD',
        AFN.H_STEP, 'INVOKE',
      );
    }
    body.push('TOALTSTACK', 'TOALTSTACK', '2DROP', '2DROP', '2DROP', 'FROMALTSTACK', 'FROMALTSTACK');
    def(P0FN.FR_PAIR_BATCH, ...body);
  }
}

// ========================================================================= Part P0a (102 constraints + selP_120B)
export function buildOuterAirPartP0a({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  emitSharedP0Helpers(defs);

  // 90. EVAL_SEL_R (ZERO GET_PK17 on eq4 OR eq3, ZERO CANON17 inside hi loop!):
  //     Stack: [eq4_0..eq4_15(25..10), eq3_0..eq3_7(9..2), W_blob_264B(1), rBlob(0)]
  //         -> [eq4_0..eq4_15, eq3_0..eq3_7, W_blob_264B, sel_r]
  //     Depths from top of [eq4_0..15, eq3_0..7, W_blob, sel, rBlob]:
  //       eq3_hi is at depth (11 - hi) from [..., W_blob(2), sel(1), rBlob(0)]!
  def(P0FN.EVAL_SEL_R,
    0, 'SWAP',                                                // [eq4_0..15(26..11), eq3_0..7(10..3), W(2), sel=0(1), rBlob(0)]
    'BEGIN',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',               // [..., W(3), sel(2), rem(1), wIdx(0)]
      3, 'PICK', 'SWAP', 24, 'MUL', HFN.GET_PK17, 'INVOKE',   // [..., W(3), sel(2), rem(1), W_w(0)]
      'TOALTSTACK',                                           // alt: [W_w]
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',               // [..., W(3), sel(2), rem'(1), len(0)]
      'SPLIT', 'TOALTSTACK',                                  // alt: [W_w, rem''] | [eq4_0..15(26..11), eq3_0..7(10..3), W(2), sel(1), grp(0)]
      0, 'SWAP',                                              // [eq4_0..15(27..12), eq3_0..7(11..4), W(3), sel(2), tot=0(1), grp(0)]
      'BEGIN',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',             // [..., eq3_0..7(12..5), W(4), sel(3), tot(2), grRem(1), hi(0)]
        11, 'SWAP', 'SUB', 'PICK',                            // eq3[hi] (below hi, eq3_0 is depth 11, eq3_7 is depth 4!)
        'TOALTSTACK',                                         // alt: [W_w, rem'', eq3_hi]
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',             // [..., tot(2), grRem'(1), cnt(0)]
        'SPLIT', 'TOALTSTACK',                                // alt: [W_w, rem'', eq3_hi, grRem''] | [eq4_0..15(27..12), ..., tot(1), loSlice(0)]
        0, 'SWAP',                                            // [eq4_0..15(28..13), ..., tot(2), s=0(1), loSlice(0)]
        'BEGIN',
          1, 'SPLIT', 'TOALTSTACK',                           // [eq4_0..15(28..13), ..., s(1), lo1B(0)]
          B0, 'CAT', 'BIN2NUM',                               // below lo, eq4_0 is depth 27, eq4_15 is depth 12!
          27, 'SWAP', 'SUB', 'PICK',
          'ADD',                                              // s += eq4[lo] (<= 4*P, NO CANON17 needed!)
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
        'DROP',                                               // [..., tot(1), s(0)]
        'FROMALTSTACK', 'FROMALTSTACK',                       // [..., tot(3), s(2), grRem''(1), eq3_hi(0)]
        'ROT', HFN.MULE_RAW, 'INVOKE',                        // (<=4*P) * (<P) -> < 60*P^2? Wait: 8 groups * 60*P^2 > 128*P^2!!
        // SAFE BOUND: 1 CANON17 on s? Wait: if s <= 4*P, s * eq3_hi <= 4 * 15*P^2 = 60*P^2.
        // Sum over up to 8 hi's = 8 * 60*P^2 = 480*P^2 > 128*P^2 -> OVERFLOW IF WE DON'T CANON17 `s` OR `prod`!
        // With CANON17 on `s` (ONLY 175 times, NOT on prod): s_canon < P -> prod < 15*P^2 -> 8 * 15*P^2 = 120*P^2 < 128*P^2 = 2^135!!
        // EXACTLY SAFE (< 120*P^2 < 2^135) WITH ZERO OVERFLOW EVER!
        'ROT', 'ADD', 'SWAP',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', FN.CANON17, 'INVOKE',                           // [..., W(2), sel(1), loSum(0)]
      'FROMALTSTACK', 'FROMALTSTACK',                         // [..., W(4), sel(3), loSum(2), rem''(1), W_w(0)]
      'ROT', HFN.MULE_RAW, 'INVOKE',                          // loSum * W_w (< 15*P^2; <= 11 weights -> Wait: 11*15=165 > 128 -> CANON17 sel!)
      'ROT', 'ADD', FN.CANON17, 'INVOKE', 'SWAP',             // [..., W(2), sel'(1), rem''(0)]
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  );
  // Insert FN.CANON17 right before HFN.MULE_RAW inside EVAL_SEL_R (per safety proof above: 8 * 15*P^2 = 120*P^2 < 128*P^2!):
  defs.pop();
  def(P0FN.EVAL_SEL_R,
    0, 'SWAP',
    'BEGIN',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      3, 'PICK', 'SWAP', 24, 'MUL', HFN.GET_PK17, 'INVOKE',
      'TOALTSTACK',
      1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      'SPLIT', 'TOALTSTACK',
      0, 'SWAP',
      'BEGIN',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        11, 'SWAP', 'SUB', 'PICK',
        'TOALTSTACK',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        'DUP', 1, 'GREATERTHAN', 'TOALTSTACK',                // needCanon = (cnt > 1)
        'SPLIT', 'TOALTSTACK',
        0, 'SWAP',
        'BEGIN',
          1, 'SPLIT', 'TOALTSTACK',
          B0, 'CAT', 'BIN2NUM',
          27, 'SWAP', 'SUB', 'PICK',
          'ADD',
          'FROMALTSTACK', 'SIZE', 'NOT',
        'UNTIL',
        'DROP',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',       // [..., tot(4), s(3), grRem''(2), needCanon(1), eq3_hi(0)]
        'SWAP', 'IF', 'ROT', FN.CANON17, 'INVOKE', 'ROT', 'SWAP', 'ENDIF', // canonize s ONLY when cnt > 1!
        'ROT', HFN.MULE_RAW, 'INVOKE',
        'ROT', 'ADD', 'SWAP',
        'SIZE', 'NOT',
      'UNTIL',
      'DROP', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'ROT', HFN.MULE_RAW, 'INVOKE',
      'ROT', 'ADD', FN.CANON17, 'INVOKE', 'SWAP',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  );

  // Entry: [outEvals(2304B), rZc(312B), alpha_24B] -> [selP_120B || p0a_24B] (144 B)
  const sb = new StackBuilder(['oe', 'rzc', 'a24']);

  sb.roll('a24'); sb.op(1, 'a1', ...pk24To17);
  sb.pick('a1'); sb.op(1, 'a32', 32, AFN.POW_PK, 'INVOKE');

  // Closed-form block weights from r7..r12 -> W[0..10] (264 B)
  sb.pick('rzc'); sb.op(1, ['r7', 'r8', 'r9', 'r10', 'r11', 'r12'], 168, 'SPLIT', 'NIP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r7'); sb.op(1, 'om7', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r12'); sb.op(1, 'b015', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r10'); sb.op(1, 'om10', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r11'); sb.op(1, 'om11', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r12'); sb.pick('om11'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('om10'); sb.op(2, 'q00', FN.MULE_PK, 'INVOKE');
  sb.pick('r12'); sb.pick('r11'); sb.op(2, 'r12_11', FN.MULE_PK, 'INVOKE');
  sb.pick('r12_11'); sb.pick('r10'); sb.op(2, 'q11', FN.MULE_PK, 'INVOKE');
  sb.roll('r12_11'); sb.roll('om10'); sb.op(2, 'q10', FN.MULE_PK, 'INVOKE');
  sb.drop('om11'); sb.drop('r10'); sb.drop('r11');

  sb.pick('r8'); sb.pick('r9'); sb.op(2, 'p11', FN.MULE_PK, 'INVOKE');
  sb.pick('r9'); sb.pick('p11'); sb.op(2, 'p01', HFN.SUB_PK, 'INVOKE');
  sb.drop('r8'); sb.drop('r9');

  sb.pick('q00'); sb.pick('p11'); sb.op(2, 'e19', FN.MULE_PK, 'INVOKE');
  sb.roll('q00'); sb.pick('e19'); sb.op(2, 'b1618', HFN.SUB_PK, 'INVOKE');
  sb.roll('q10'); sb.pick('p01'); sb.op(2, 'e26', FN.MULE_PK, 'INVOKE');
  sb.pick('q11'); sb.roll('p01'); sb.op(2, 'e30', FN.MULE_PK, 'INVOKE');
  sb.roll('q11'); sb.roll('p11'); sb.op(2, 'e31', FN.MULE_PK, 'INVOKE');

  sb.roll('r12'); sb.pick('b1618'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.pick('e19'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.pick('e26'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.pick('e30'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
  sb.pick('e31'); sb.op(2, 'b48', HFN.SUB_PK, 'INVOKE');

  // 9 base region weights
  sb.pick('b015'); sb.pick('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.roll('e19'); sb.pick('om7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD'); sb.roll('b1618'); sb.op(2, 't0', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('b015'); sb.pick('r7'); sb.op(2, 'w6', FN.MULE_PK, 'INVOKE');        // t1
  sb.pick('b48'); sb.pick('om7'); sb.op(2, 'w5', FN.MULE_PK, 'INVOKE');        // b48_0
  sb.roll('b48'); sb.pick('r7'); sb.op(2, 'w7', FN.MULE_PK, 'INVOKE');         // b48_1
  sb.roll('e26'); sb.pick('om7'); sb.op(2, 'b26_0', FN.MULE_PK, 'INVOKE');
  sb.pick('e30'); sb.pick('om7'); sb.op(2, 'b30_0', FN.MULE_PK, 'INVOKE');
  sb.roll('e30'); sb.pick('r7'); sb.op(2, 'w8', FN.MULE_PK, 'INVOKE');         // b30_1
  sb.pick('e31'); sb.roll('om7'); sb.op(2, 'w9', FN.MULE_PK, 'INVOKE');        // b31_0
  sb.roll('e31'); sb.roll('r7'); sb.op(2, 'w10', FN.MULE_PK, 'INVOKE');        // b31_1

  // Prefix-merged weights w0..w4:
  sb.pick('w5'); sb.pick('w9'); sb.op(2, 'w4', HFN.ADD_PK, 'INVOKE');          // b48_0 + b31_0
  sb.pick('w4'); sb.pick('t0'); sb.op(2, 'w3', HFN.ADD_PK, 'INVOKE');          // t0 + b48_0 + b31_0
  sb.pick('w3'); sb.pick('b30_0'); sb.op(2, 'w2', HFN.ADD_PK, 'INVOKE');       // t0 + b48_0 + b30_0 + b31_0
  sb.roll('t0'); sb.pick('w5'); sb.op(2, null, 'ADD');
  sb.roll('b30_0'); sb.op(2, 'w1', 'ADD', FN.CANON17, 'INVOKE');               // t0 + b48_0 + b30_0
  sb.pick('w1'); sb.roll('b26_0'); sb.op(2, 'w0', HFN.ADD_PK, 'INVOKE');       // t0 + b48_0 + b26_0 + b30_0

  sb.roll('w0'); sb.op(1, 'wBlob', HFN.PK17_TO_24, 'INVOKE');
  for (let i = 1; i < 11; i++) {
    sb.roll(`w${i}`); sb.op(1, null, HFN.PK17_TO_24, 'INVOKE');
    sb.roll('wBlob'); sb.op(2, 'wBlob', 'SWAP', 'CAT');
  }

  // Expand eq4[0..15] AND eq3[0..7] directly on stack!
  sb.roll('rzc'); sb.op(1, ['r03', 'r46'], 96, 'SPLIT', 72, 'SPLIT', 'DROP');
  sb.roll('r03'); sb.op(1, Array.from({length: 16}, (_, i) => `eq4_${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  sb.roll('r46'); sb.op(1, Array.from({length: 8}, (_, i) => `eq3_${i}`), HFN.UNP_FWD_PK, 'INVOKE', AFN.EXPAND_EQ3_PK, 'INVOKE');
  sb.roll('wBlob');
  for (let r = 0; r < 5; r++) {
    sb.push(null, MERGED_SEL_BLOBS[r]);
    sb.op(1, `sel${r}`, P0FN.EVAL_SEL_R, 'INVOKE');
    sb.op(1, [], 'TOALTSTACK');
  }
  sb.dropTop(25); // drop wBlob, eq3_0..7, eq4_0..15
  for (let r = 4; r >= 0; r--) sb.push(`sel${r}`, 'FROMALTSTACK');

  // Pack selP_120B = sel0 || sel1 || sel2 || sel3 || sel4!
  sb.pick('sel0'); sb.op(1, 'selP120', HFN.PK17_TO_24, 'INVOKE');
  for (let r = 1; r < 5; r++) {
    sb.pick(`sel${r}`); sb.op(1, null, HFN.PK17_TO_24, 'INVOKE');
    sb.roll('selP120'); sb.op(2, 'selP120', 'SWAP', 'CAT');
  }
  sb.drop('sel2'); sb.drop('sel3'); sb.drop('sel4');

  // Slice cur0, curA, curB -> sMeCur, sMid
  sb.pick('oe'); sb.op(1, 'cur0B', 384, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'curAB', 768, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.roll('oe'); sb.op(1, 'curBB', 1152, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.pick('cur0B'); sb.op(1, 'sMeCurB', HFN.UNP_FWD_PK, 'INVOKE', AFN.APPLY_ME_PK, 'INVOKE', P0FN.PK16_BLOB, 'INVOKE');
  sb.pick('curAB'); sb.op(1, 'sMidB', HFN.UNP_FWD_PK, 'INVOKE', AFN.APPLY_ME_PK, 'INVOKE', P0FN.PK16_BLOB, 'INVOKE');
  sb.push('rcInit', RC_INIT_BLOB);
  sb.roll('a1');

  // Row 0 (32 constraints)
  sb.roll('sMeCurB'); sb.pick('sMidB'); sb.pick('curAB'); sb.pick('curBB');
  sb.pick('rcInit'); sb.op(1, null, 128, 'SPLIT', 'DROP');
  sb.pick('rcInit'); sb.op(1, null, 128, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.op(7, ['a1', 'batch0'], P0FN.FR_PAIR_BATCH, 'INVOKE');
  sb.roll('sel0'); sb.roll('batch0'); sb.op(2, 'acc', FN.MULE_PK, 'INVOKE');

  // Row 1 (32 constraints)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('cur0B'); sb.roll('sMidB'); sb.roll('curAB'); sb.roll('curBB');
  sb.pick('rcInit'); sb.op(1, null, 256, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.roll('rcInit'); sb.op(1, null, 384, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.op(7, ['a1', 'batch1'], P0FN.FR_PAIR_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sel1'); sb.roll('batch1'); sb.roll('a32');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');
  sb.drop('a1');

  sb.roll('selP120'); sb.roll('acc');
  sb.op(2, 'out144', HFN.PK17_TO_24, 'INVOKE', 'CAT');
  if (sb.frame.length !== 1) throw new Error(`buildOuterAirPartP0a leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...Object.values(P0FN), ...reservedIds, entryId, 98, 99,
  ]);
  const frozenOrigIds = new Set([P0FN.EVAL_SEL_R, P0FN.FR_PAIR_BATCH, P0FN.PK16_BLOB]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}

// ========================================================================= Part P0b (133 constraints)
export function buildOuterAirPartP0b({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  emitSharedP0Helpers(defs);

  // Entry: [outEvals(2304B), preOutMe(912B), selP_120B, alpha_24B] -> [p0b_24B]
  const sb = new StackBuilder(['oe', 'preOutMe', 'selP120', 'a24']);
  sb.roll('preOutMe'); sb.op(1, 'outMeB', 384, 'SPLIT', 'DROP');
  sb.roll('a24'); sb.op(1, 'a1', ...pk24To17);
  sb.pick('a1'); sb.op(1, 'a16', 16, AFN.POW_PK, 'INVOKE');
  sb.pick('a16'); sb.op(1, 'a32', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a1'); sb.op(1, 'a15', 15, AFN.POW_PK, 'INVOKE');

  sb.roll('selP120'); sb.op(1, ['sel0', 'sel1', 'sel2', 'sel3', 'sel4'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('sel0'); sb.roll('sel1'); sb.op(2, null, 'ADD');
  sb.pick('sel3'); sb.op(2, 'sel013', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('sel013'); sb.pick('sel2'); sb.op(2, 'sel0123', HFN.ADD_PK, 'INVOKE');

  sb.pick('oe'); sb.op(1, 'cur0B', 384, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'curAB', 768, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'curBB', 1152, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.pick('oe'); sb.op(1, 'nxt0B', 64 * 24, 'SPLIT', 'NIP', 384, 'SPLIT', 'DROP');
  sb.pick('curAB'); sb.op(1, 'sMidB', HFN.UNP_FWD_PK, 'INVOKE', AFN.APPLY_ME_PK, 'INVOKE', P0FN.PK16_BLOB, 'INVOKE');
  sb.push('rcFin', RC_FINAL_BLOB);
  sb.roll('a1');

  // Row 2: 22 Partial Rounds (100% UNROLLED -> zero IF/ELSE, zero MOD, literal RC_INT[r]!) + 16 nxt = 38 constraints
  sb.pick('oe'); sb.op(1, [], 32 * 24, 'SPLIT', 'NIP', 22 * 24, 'SPLIT', 'DROP', 'TOALTSTACK');
  sb.pick('cur0B');
  sb.op(1, [...Array.from({length: 15}, (_, i) => `st${i + 1}`), 'st0'],
    HFN.UNP_FWD_PK, 'INVOKE', 15, 'ROLL',
  );
  // Stack: [..., a1(16), st1(15)..st15(1), st0(0)] | alt: [curA22_528B]
  const partialOps = [0, 'TOALTSTACK']; // alt: [pAcc=0, curA22]
  for (let r = 0; r < 22; r++) {
    const needCanon = (r % 4 === 3) || (r === 21);
    partialOps.push(
      'FROMALTSTACK', 'FROMALTSTACK',                   // [..., st0(2), pAcc(1), curARem(0)]
      ...(r < 21 ? [24, 'SPLIT', 'SWAP', ...pk24To17, 'SWAP', 'TOALTSTACK'] : [...pk24To17]),
      // [..., st0(2), pAcc(1), curA_r(0)] (and curARem' back on alt if r < 21!)
      'DUP', 'TOALTSTACK',                              // save curA_r as new st0 on alt!
      'ROT', RC_INT[r], 'ADD', AFN.SBOX7_PK, 'INVOKE',  // [..., pAcc(2), curA_r(1), sbox(0)]
      'SUB', AFN.BIAS64_PK, 'INVOKE', 'ADD',            // [..., pAcc(1), c_r(0)]
      17, 'PICK', 'ROT', HFN.MULE_RAW, 'INVOKE', 'ADD', FN.CANON17, 'INVOKE', // pAcc' = a1*pAcc + c_r
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK',             // alt: [pAcc', curARem'] | [..., st1..st15, curA_r(0)]
      needCanon ? AFN.APPLY_MI_PK : AFN.APPLY_MI_RAW, 'INVOKE',
    );
  }
  partialOps.push(
    'FROMALTSTACK', 'TOALTSTACK',                       // pAcc stays on alt
    P0FN.PK16_BLOB, 'INVOKE', 360, 'SPLIT', 'SWAP', 'CAT',
    'FROMALTSTACK', 'SWAP',                             // [a1, pAcc, stB]
  );
  sb.op(17, ['a1', 'pAcc', 'stB'], ...partialOps);
  sb.roll('a1'); sb.roll('pAcc'); sb.roll('stB'); sb.pick('nxt0B');
  sb.op(4, ['a1', 'batch2'],
    'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'SWAP', ...pk24To17,
      'FROMALTSTACK', 24, 'SPLIT', 'SWAP', ...pk24To17,
      'SWAP', 'TOALTSTACK', 'ROT', 'TOALTSTACK',
      'SWAP', HFN.SUB_PK, 'INVOKE',
      AFN.H_STEP, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
  );
  sb.roll('sel2'); sb.roll('batch2'); sb.op(2, 'acc', FN.MULE_PK, 'INVOKE');

  // Row 3 (32 constraints)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.pick('cur0B'); sb.pick('sMidB'); sb.pick('curAB'); sb.pick('curBB');
  sb.pick('rcFin'); sb.op(1, null, 128, 'SPLIT', 'DROP');
  sb.pick('rcFin'); sb.op(1, null, 128, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.op(7, ['a1', 'batch3'], P0FN.FR_PAIR_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sel3'); sb.roll('batch3'); sb.pick('a32');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // Row 4 (32 constraints)
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('cur0B'); sb.roll('sMidB'); sb.roll('curAB'); sb.roll('curBB');
  sb.pick('rcFin'); sb.op(1, null, 256, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.roll('rcFin'); sb.op(1, null, 384, 'SPLIT', 'NIP', 128, 'SPLIT', 'DROP');
  sb.op(7, ['a1', 'batch4'], P0FN.FR_PAIR_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sel4'); sb.roll('batch4'); sb.roll('a32');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // Shared 16-state transition: nxt[0..16] - outMe[0..16]
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1'); sb.roll('nxt0B'); sb.roll('outMeB');
  sb.op(3, ['a1', 'batch16'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sel013'); sb.roll('batch16'); sb.roll('a16');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  // Shared 15-carry preservation: nxt[16..31] - cur[16..31]
  sb.pick('oe'); sb.op(1, 'cur16B', 16 * 24, 'SPLIT', 'NIP', 15 * 24, 'SPLIT', 'DROP');
  sb.roll('oe'); sb.op(1, 'nxt16B', (64 + 16) * 24, 'SPLIT', 'NIP', 15 * 24, 'SPLIT', 'DROP');
  sb.roll('acc'); sb.op(1, [], 'TOALTSTACK');
  sb.roll('a1'); sb.roll('nxt16B'); sb.roll('cur16B');
  sb.op(3, ['a1', 'batch15'], AFN.DIFF_BLOB_BATCH, 'INVOKE');
  sb.push('acc', 'FROMALTSTACK');
  sb.roll('sel0123'); sb.roll('batch15'); sb.roll('a15');
  sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

  sb.drop('a1');
  sb.roll('acc'); sb.op(1, 'p0b_24', HFN.PK17_TO_24, 'INVOKE');
  if (sb.frame.length !== 1) throw new Error(`buildOuterAirPartP0b leftover: [${sb.frame.join(', ')}]`);

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...Object.values(P0FN), ...reservedIds, entryId, 98, 99,
  ]);
  const frozenOrigIds = new Set([P0FN.FR_PAIR_BATCH, P0FN.PK16_BLOB]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}
