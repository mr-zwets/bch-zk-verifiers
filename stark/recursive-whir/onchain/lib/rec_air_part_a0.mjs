// Ultra-Compact, High-Speed CashVM (BCH-2026) Outer Recursive AIR — Part A0 (`63` constraints):
//   Sec 1: Poseidon2 (20 full S-boxes + 11 partial S-boxes + 32 internal linear next transitions)
//   - ZERO `INNER_CHAL` dependency!
//   - ZERO `fastEq8`, ZERO `EXPAND_EQ_PK(5)`: exact 9-MULE eq5 shortcut + `EXPAND_EQ4_PK` (el/eh)
//     + merged `cT0[0..7], cT1[7..15], c28..30` (58 keys) + compact byte-table bilinear loop!
//   - Unrolled-8 `rc_i` dot product + `SBOX7_RAW` sub + `st0`-on-top `APPLY_MI_RAW` (0 ROLLs)!
// Stack in:  [r_zc(312B), col(1536B), next(768B), alphaAir(24B)]
// Stack out: [partA0_24B]
// 100% bit-exact with `prover/src/outer_air.rs::eval_part_a0` and `rec_air_ref.mjs`!
import {asm} from './asm.mjs';
import {u64le} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder} from './rec_air_kernels.mjs';
import {
  RC_FULL, RC_INT, TR_PERM_ROW,
  T0_PERM_STARTS, T1_PERM_STARTS, T0_MERKLE_LOAD_OFFS, T1_MERKLE_LOAD_OFFS,
} from './rec_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);
const pk24To17 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
  'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
];

export function buildRecAirPartA0({compact = true, reservedIds = new Set()} = {}) {
  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'al']);

  // 1. Hoist COLSK(alphaAir) -> A0, A1, A2
  sb.roll('al');
  sb.op(1, ['A0', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');

  // 2. Compute bT01, bT00, e20..e24 (11 MULE_PKs total!)
  sb.roll('rzc'); sb.op(1, ['r03', 'rzcR'], 96, 'SPLIT');
  sb.roll('rzcR'); sb.op(1, ['r47', 'r812'], 96, 'SPLIT');
  sb.roll('r812'); sb.op(1, ['r8', 'r9', 'r10', 'r11', 'r12'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r8'); sb.pick('r9'); sb.op(2, 'p11', FN.MULE_PK, 'INVOKE');
  sb.pick('r8'); sb.pick('p11'); sb.op(2, 'p10', HFN.SUB_PK, 'INVOKE');
  sb.roll('r9'); sb.pick('p11'); sb.op(2, 'p01', HFN.SUB_PK, 'INVOKE');
  sb.roll('r8'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.pick('p01'); sb.op(2, 'p00', HFN.SUB_PK, 'INVOKE');
  sb.pick('r11'); sb.op(1, 'om11', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r10'); sb.op(1, 'om10', HFN.ONE_M_PK, 'INVOKE');
  sb.pick('r12'); sb.pick('om11'); sb.op(2, 'r12om11', FN.MULE_PK, 'INVOKE');
  sb.pick('r12om11'); sb.pick('om10'); sb.op(2, 'k16', FN.MULE_PK, 'INVOKE');
  sb.pick('k16'); sb.pick('p00'); sb.op(2, 'eq16', FN.MULE_PK, 'INVOKE');
  sb.pick('r12'); sb.op(1, null, HFN.ONE_M_PK, 'INVOKE'); sb.pick('eq16'); sb.op(2, 'bT01', HFN.ADD_PK, 'INVOKE');
  sb.roll('k16'); sb.roll('eq16'); sb.op(2, 'bT00', HFN.SUB_PK, 'INVOKE');
  sb.roll('r12om11'); sb.roll('r10'); sb.op(2, 'k20', FN.MULE_PK, 'INVOKE');
  sb.pick('k20'); sb.pick('p00'); sb.op(2, 'e20', FN.MULE_PK, 'INVOKE');
  sb.pick('k20'); sb.roll('p10'); sb.op(2, 'e21', FN.MULE_PK, 'INVOKE');
  sb.pick('k20'); sb.roll('p01'); sb.op(2, 'e22', FN.MULE_PK, 'INVOKE');
  sb.roll('k20'); sb.roll('p11'); sb.op(2, 'e23', FN.MULE_PK, 'INVOKE');
  sb.roll('r12'); sb.roll('r11'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('om10'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('p00'); sb.op(2, 'e24', FN.MULE_PK, 'INVOKE');
  sb.drop('om11');

  // 3. Expand el[0..15] & eh[0..15] via fast EXPAND_EQ4_PK!
  sb.roll('r03'); sb.op(1, Array.from({length: 16}, (_, i) => `el${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  sb.roll('r47'); sb.op(1, Array.from({length: 16}, (_, i) => `eh${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');

  // 4. Compute SINGLE scalar B_tr = sum_{st in TR_PERM_ROW} eq5[st>>8] * eh[(st&255)>>4] (4 MULE_RAWs = 16k ops!)
  {
    const trByB = new Map();
    for (const st of TR_PERM_ROW) {
      const b = st >> 8, h = (st & 255) >> 4;
      if (!trByB.has(b)) trByB.set(b, []);
      trByB.get(b).push(h);
    }
    let firstB = true;
    for (const [b, hs] of trByB.entries()) {
      if (hs.length === 16) {
        sb.roll(`e${b}`);
      } else {
        sb.pick(`eh${hs[0]}`);
        for (let i = 1; i < hs.length; i++) { sb.pick(`eh${hs[i]}`); sb.op(2, null, 'ADD'); }
        if (hs.length > 1) sb.op(1, null, FN.CANON17, 'INVOKE');
        sb.roll(`e${b}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
      }
      if (!firstB) sb.op(2, null, 'ADD');
      firstB = false;
    }
    sb.op(1, 'B_tr', FN.CANON17, 'INVOKE');
  }

  // 5. Build ONLY 17 c-keys for T0/T1 right above el0..el15 (ZERO cTr keys -> saves 41 MULE_PK + 570 loop iters!):
  const cKeys = [];
  sb.pick('bT01'); sb.pick('bT00'); sb.op(2, 'bT0100', HFN.ADD_PK, 'INVOKE');
  for (let h = 0; h < 8; h++) {
    sb.pick('bT0100'); sb.pick(`eh${h}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.pick('bT00'); sb.pick(`eh${h + 8}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.op(2, `cT0_${h}`, 'ADD', FN.CANON17, 'INVOKE');
    cKeys.push(`cT0_${h}`);
  }
  for (let h = 7; h < 16; h++) {
    sb.pick('bT01'); sb.pick(`eh${h}`); sb.op(2, `cT1_${h}`, FN.MULE_PK, 'INVOKE');
    cKeys.push(`cT1_${h}`);
  }
  sb.drop('bT0100'); sb.drop('bT01'); sb.drop('bT00');
  for (let h = 0; h < 16; h++) sb.drop(`eh${h}`);

  // Move B_tr below el0..el15? No, keep B_tr right BELOW el0..el15! Actually B_tr is ALREADY below cKeys and above el0..el15!
  // Wait: el0..15 were pushed BEFORE B_tr, and cKeys AFTER B_tr -> stack top is [el0..15, B_tr, c_0..c_16]!
  const N_C = cKeys.length; // 17!
  const cDepth = new Map();
  cKeys.forEach((k, i) => cDepth.set(k, (N_C - 1) - i));

  // Build sparse 1-byte-header table for ONLY T0 + T1 (hdr = (l<<4)|cnt, 0 = end of selector; skips all cnt==0!)
  const tblBytes = [];
  const emitSelBuckets = (buckets) => {
    for (let l = 0; l < 16; l++) {
      const ks = buckets[l];
      if (ks.length === 0) continue;
      if (ks.length > 3) throw new Error(`A0 sel bucket cnt ${ks.length} > 3`);
      tblBytes.push((l << 4) | ks.length);
      for (const k of ks) tblBytes.push(cDepth.get(k) + 6);
    }
    tblBytes.push(0);
  };
  for (let slot = 0; slot < 10; slot++) {
    const buckets = Array.from({length: 16}, () => []);
    for (const st of T0_PERM_STARTS) { const o = st + slot; buckets[o & 15].push(`cT0_${o >> 4}`); }
    for (const st of T1_PERM_STARTS) { const o = st + slot; buckets[o & 15].push(`cT1_${o >> 4}`); }
    emitSelBuckets(buckets);
  }
  {
    const buckets = Array.from({length: 16}, () => []);
    for (const o of T0_MERKLE_LOAD_OFFS) buckets[(o - 1) & 15].push(`cT0_${(o - 1) >> 4}`);
    for (const o of T1_MERKLE_LOAD_OFFS) buckets[(o - 1) & 15].push(`cT1_${(o - 1) >> 4}`);
    emitSelBuckets(buckets);
  }
  const selNames = ['pf0', 'pf1', 'pf2', 'pf3', 'pp0', 'pp1', 'pf4', 'pf5', 'pf6', 'pf7', 'isPreMk'];
  // At `elBaseDepth SWAP SUB PICK`, stack above el0 is [el1..15(15), B_tr(1), c0..16(17), acc, step, remTbl'', s, (idx)]:
  //   el15 is at 5 + N_C, el0 is at 5 + N_C + 15!
  const elBaseDepth = 5 + N_C + 15;

  sb.push('selTbl', Uint8Array.from(tblBytes));
  sb.op(N_C + 1, [...selNames].reverse(),
    'BEGIN',
      0, 0,                                                   // [..., cTop(3), remTbl(2), acc=0(1), step=0(0)]
      'BEGIN',
        'ROT', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',      // [..., cTop(4), acc(3), step(2), remTbl'(1), hdr(0)]
        'DUP', 'IF',
          'DUP', 16, 'MOD',                                   // [..., acc(4), step(3), remTbl'(2), hdr(1), cnt(0)]
          'ROT', 'SWAP', 'SPLIT', 'SWAP',                     // [..., acc(4), step(3), hdr(2), remTbl''(1), idxBytes(0)]
          0, 'SWAP',                                          // [..., acc(5), step(4), hdr(3), remTbl''(2), s=0(1), idxBytes(0)]
          'BEGIN',
            1, 'SPLIT', 'SWAP', 'BIN2NUM', 'PICK',
            'ROT', 'ADD', 'SWAP',
            'SIZE', 'NOT',
          'UNTIL',
          'DROP',                                             // [..., acc(4), step(3), hdr(2), remTbl''(1), s(0)] (< 3*P!)
          'ROT', 4, 'RSHIFTNUM',                              // [..., acc(4), step(3), remTbl''(2), s(1), l(0)]
          elBaseDepth, 'SWAP', 'SUB', 'PICK',                 // el_l
          AFN.MULE_RAW, 'INVOKE',                             // < 45*P^2!
          3, 'ROLL', 'ADD',                                   // [..., step(2), remTbl''(1), acc'(0)]
          2, 'PICK', 5, 'MOD', 4, 'NUMEQUAL', 'IF', FN.CANON17, 'INVOKE', 'ENDIF', // <= 5*45 = 225*P^2 < 256*P^2!
          'ROT', '1ADD',                                      // [..., remTbl''(2), acc'(1), step'(0)]
          0,
        'ELSE',
          'DROP',                                             // [..., acc(2), step(1), remTbl'(0)]
          'ROT', FN.CANON17, 'INVOKE', 'TOALTSTACK',
          'NIP',                                              // [..., remTbl'(0)]
          1,
        'ENDIF',
      'UNTIL',
      'SIZE', 'NOT',
    'UNTIL',
    'DROP',
    N_C, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    ...Array(11).fill('FROMALTSTACK'),
  );
  // Add B_tr * el[slot] to pf0..pf3, pp0..pp1, pf4..pf7 (ONLY 10 MULE_RAWs = 40k ops!)
  for (let slot = 0; slot < 10; slot++) {
    const nm = selNames[slot];
    sb.roll(nm); sb.pick('B_tr'); sb.pick(`el${slot}`); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.op(2, nm, 'ADD', FN.CANON17, 'INVOKE');
  }
  sb.drop('B_tr');
  for (let l = 15; l >= 0; l--) sb.drop(`el${l}`);

  // 5. Compute isFullMid, isPartAny, isPermMid, pres2932
  sb.pick('pf0');
  for (let r = 1; r < 7; r++) { sb.pick(`pf${r}`); sb.op(2, null, 'ADD'); }
  sb.op(1, 'isFullMid', FN.CANON17, 'INVOKE');
  sb.pick('pp0'); sb.pick('pp1'); sb.op(2, 'isPartAny', HFN.ADD_PK, 'INVOKE');
  sb.pick('isFullMid'); sb.pick('isPartAny'); sb.op(2, 'isPermMid', HFN.ADD_PK, 'INVOKE');
  sb.pick('isPermMid'); sb.roll('isPreMk'); sb.op(2, 'pres2932', HFN.SUB_PK, 'INVOKE');

  // 6. Unpack col[32..51] (y0..19) & col[0..19] (st0..19) ONCE, then run Loop 1 (20 Full S-boxes)!
  //    Layout for Loop 1: [y0..y19, pp0, pp1, A0, A1, A2, st0..st19, pf0..pf7, acc]
  //    - After Loop 1 drops pf0..pf7, [pp0, pp1, A0, A1, A2, st0..st19] is ALREADY positioned for Loop 2!
  //    - Saves 40 EF unpacks (-130k ops!)
  const rcFullBlob = Buffer.concat(
    Array.from({length: 20}, (_, i) => Buffer.concat(Array.from({length: 8}, (_, r) => u64le(RC_FULL[r][i])))),
  );
  sb.pick('col');
  sb.op(1, Array.from({length: 20}, (_, i) => `y${i}`), 32 * 24, 'SPLIT', 'NIP', 480, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('pp0'); sb.roll('pp1');
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
  sb.pick('col');
  sb.op(1, Array.from({length: 20}, (_, i) => `st${i}`), 480, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  for (let r = 0; r < 8; r++) sb.roll(`pf${r}`);
  sb.push('acc', 0);
  sb.push('rcBlob', rcFullBlob);

  // Inside Loop 1, right after `FROMALTSTACK 64 SPLIT TOALTSTACK` pops chunk:
  //   Stack: [y0..y19(55..36), pp0(35), pp1(34), A0(33), A1(32), A2(31), st0..st19(30..11), pf0..pf7(10..3), acc(2), k(1), chunk(0)]
  //   pf0 is at 10, pf1 at 9, ..., pf7 at 3!
  const rcDot8 = [
    8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 11, 'PICK', 'MUL', 'SWAP',
  ];
  for (let r = 1; r < 7; r++) {
    rcDot8.push(
      8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      12 - r, 'PICK', 'MUL',
      'ROT', 'ADD', 'SWAP',
    );
  }
  rcDot8.push(B0, 'CAT', 'BIN2NUM', 4, 'PICK', 'MUL', 'ADD');

  sb.op(10, ['acc'],
    'TOALTSTACK', 20,                                         // alt: [rcBlob] | [..., pf0..7(9..2), acc(1), k=20(0)]
    'BEGIN',
      'FROMALTSTACK', 64, 'SPLIT', 'TOALTSTACK',
      ...rcDot8,                                              // [..., st0..19(30..11), pf0..7(10..3), acc(2), k(1), rcDot(0)]
      'OVER', 10, 'ADD', 'PICK', 'ADD', FN.CANON17, 'INVOKE', // + st_{20-k} (at depth k+10 -> st0 at 30, st19 at 11!)
      AFN.SBOX7_PK, 'INVOKE',                                 // raw x^7 (< 15*P^2)
      'OVER', 35, 'ADD', 'PICK',                              // y_{20-k} (at depth k+35 -> y0 at 55+1-1? Wait: after SBOX7, stack same height as rcDot -> +1 for OVER -> y0 is at 55 = 20+35!)
      'SWAP', 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD', 'TOALTSTACK', // alt: [rcBlob', diff] | [..., A0(32), A1(31), A2(30), ..., acc(1), k(0)]
      'SWAP',                                                 // [..., A0(32), A1(31), A2(30), ..., k(1), acc(0)]
      32, 'PICK', 32, 'PICK', 32, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',       // [..., k(1), acc'(0)]
      'SWAP', '1SUB', 'DUP', 'NOT',                           // [..., acc'(1), k'(0), done]
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',                           // drop k & empty rcBlob -> [..., pf0..7, acc]
    'TOALTSTACK', 8, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', 'FROMALTSTACK',
  );

  // 7. Loop 2: 11 Partial S-boxes with `st0` ON TOP (`[pp0, pp1, A0, A1, A2, st1..st19, st0]` -> ZERO unpacks!)
  const rcIntBlob = Buffer.concat(
    Array.from({length: 11}, (_, k) => Buffer.concat([u64le(RC_INT[k]), u64le(RC_INT[11 + k])])),
  );
  sb.op(21, [...Array.from({length: 19}, (_, i) => `st${i + 1}`), 'st0', 'acc'],
    'TOALTSTACK', 19, 'ROLL', 'FROMALTSTACK',
  );
  sb.pick('col'); sb.op(1, 'c52_62', 52 * 24, 'SPLIT', 'NIP', 11 * 24, 'SPLIT', 'DROP');
  sb.push('rcInt', rcIntBlob);
  sb.op(28, [...Array.from({length: 19}, (_, i) => `st${i + 1}`), 'st0', 'acc'],
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 0, 'TOALTSTACK',
    'BEGIN',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      16, 'SPLIT', 'TOALTSTACK',
      8, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
      29, 'PICK', 'MUL', 'SWAP', 28, 'PICK', 'MUL', 'ADD',
      4, 'PICK', 'ADD', FN.CANON17, 'INVOKE', AFN.SBOX7_PK, 'INVOKE',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
      'DUP', 'ROT', 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD', 'TOALTSTACK',
      25, 'PICK', 25, 'PICK', 25, 'PICK', 4, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',
      'NIP',
      'FROMALTSTACK', 'DUP', 3, 'MOD', 2, 'NUMEQUAL', 'OVER', 10, 'NUMEQUAL', 'BOOLOR',
      'SWAP', '1ADD', 'TOALTSTACK',
      'IF', AFN.APPLY_MI_PK, 'INVOKE', 'ELSE', AFN.APPLY_MI_RAW, 'INVOKE', 'ENDIF',
      'FROMALTSTACK', 'DUP', 'TOALTSTACK', 11, 'NUMEQUAL',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    5, 'BEGIN', 22, 'ROLL', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 8. Compute me0..19 = APPLY_ME_PK(y0..19) (ALREADY on stack!) & run 20 Next transitions with 2 MULE_RAWs/iter!
  //    Algebraic identity: isPermMid*nxt - isFullMid*me - isPartAny*st = isFullMid*(nxt-me) + isPartAny*(nxt-st)
  //    (eliminates 20 MULE_RAWs + 20 BIAS100_PKs + 20 unpacks + 20 20-ROLLs -> -220k ops!)
  sb.op(41, [...Array.from({length: 20}, (_, i) => `me${i}`), 'acc'],
    19, 'BEGIN', 3, 'ROLL', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', // alt (top->bot): [st1..st19]
    'SWAP', 'TOALTSTACK',                                     // alt: [st0, st1..st19]
    'TOALTSTACK',                                             // alt: [acc, st0, st1..st19]
    AFN.APPLY_ME_PK, 'INVOKE',                                // [me0..me19]
    'FROMALTSTACK',                                           // [me0..me19, acc] | alt: [st0, st1..st19]
  );

  sb.roll('isFullMid'); sb.roll('isPartAny');
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
  sb.roll('acc');
  sb.pick('nxt'); sb.op(1, 'n0_19', 480, 'SPLIT', 'DROP');
  sb.op(27, ['acc'],
    'TOALTSTACK', 20,                                         // alt: [n0_19, st0..st19] | [me0..19, isFullMid(6), isPartAny(5), A0(4), A1(3), A2(2), acc(1), rem(0)]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
      'DUP', 2, 'PICK', 8, 'ADD', 'ROLL',                     // me_i
      'SUB', FN.P_PK, 'INVOKE', 'ADD',
      8, 'PICK', AFN.MULE_RAW, 'INVOKE',                      // term1 = isFullMid * (nxt_i - me_i + P)
      'SWAP',
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',   // pop st_i from below nRem'
      'SUB', FN.P_PK, 'INVOKE', 'ADD',
      7, 'PICK', AFN.MULE_RAW, 'INVOKE', 'ADD',               // term = term1 + isPartAny * (nxt_i - st_i + P) (< 60*P^2)
      'TOALTSTACK', 'SWAP',
      4, 'PICK', 4, 'PICK', 4, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
    'TOALTSTACK', '2DROP', '2DROP', 'DROP', 'FROMALTSTACK',
  );

  // 9. Factored-Horner LOCAL_DIFF_LOOP (called 2x for 9 & 3 cols -> saves ~220 B & ~35k ops!):
  //    [nxtBlob, colBlob, A0, A1, A2] -> [canon(sum (nxt_i - col_i)*alpha^(n-1-i))]
  const LOCAL_DIFF_LOOP = 91;
  const diffDef = asm(asm(
    3, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK', 0,      // alt: [colBlob, nxtBlob] | [A0(3), A1(2), A2(1), acc=0(0)]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK', ...pk24To17,
      'FROMALTSTACK', 'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK', ...pk24To17,
      'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK',          // alt: [colRem, nxtRem, diff]
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE', 'FROMALTSTACK', 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'FROMALTSTACK', 'DROP',
    FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  ), LOCAL_DIFF_LOOP, 'DEFINE');

  const emitDiffLoop = (selName, colStart, count, powName) => {
    const byteOff = colStart * 24;
    const byteLen = count * 24;
    sb.pick('nxt'); sb.op(1, null, byteOff, 'SPLIT', 'NIP', byteLen, 'SPLIT', 'DROP');
    sb.pick('col'); sb.op(1, null, byteOff, 'SPLIT', 'NIP', byteLen, 'SPLIT', 'DROP');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
    sb.op(5, 'dSum', LOCAL_DIFF_LOOP, 'INVOKE');
    sb.roll('acc'); sb.op(1, null, FN.CANON17, 'INVOKE');
    sb.roll(powName); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.roll('dSum'); sb.roll(selName); sb.op(2, null, AFN.MULE_RAW, 'INVOKE');
    sb.op(2, 'acc', 'ADD');
  };
  // Compute alpha^3 and alpha^9 directly from A0 (=== alpha_pk!)
  sb.pick('A0'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.roll('a2'); sb.pick('A0'); sb.op(2, 'a3', FN.MULE_PK, 'INVOKE');
  sb.pick('a3'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a3'); sb.op(2, 'a9', FN.MULE_PK, 'INVOKE');
  emitDiffLoop('isPermMid', 20, 9, 'a9');
  emitDiffLoop('pres2932', 29, 3, 'a3');
  sb.roll('acc');
  sb.op(1, [], FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
  sb.dropTop(sb.frame.length);
  sb.push('out24', 'FROMALTSTACK');

  const raw = asm(...sb.finish());
  const fullDefs = Buffer.concat([diffDef, asm(raw, 98, 'DEFINE')]);
  if (!compact) return fullDefs;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...reservedIds, LOCAL_DIFF_LOOP, 98, 99]);
  return compactProgram(fullDefs, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, frozenOrigIds: new Set([LOCAL_DIFF_LOOP])}).bytecode;
}
