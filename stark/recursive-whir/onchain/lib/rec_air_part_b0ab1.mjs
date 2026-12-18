// Ultra-Compact CashVM (BCH-2026) Outer Recursive AIR — Merged Stride-16 Part B0a + Part B1 (`67 + 51 = 118` constraints):
//   - Returns 48 B = `partB0a_24B || partB1_24B`!
//   - Deduplicated dmeSel (8 unique) & dcurSel (2 unique), loopified accMeRange, Q4_POWS, laneValSum, chunk drops, raw SUB!
// Stack in:  [r_zc(312B), col(1536B), next(768B), pub96(96B), ctx32(32B), innerChal(2808B), clExp24(24B), alphaAir(24B)]
// Stack out: [partB0a_24B || partB1_24B] (48 B)
// 100% bit-exact with `prover/src/outer_air.rs::eval_part_b0a` & `eval_part_b1` and `rec_air_ref.mjs`!
import {asm} from './asm.mjs';
import {FN} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder} from './rec_air_kernels.mjs';
import {
  T, TAG_POW, DOMAIN_FS_IN, INNER_PROD_CFG,
  ROW_TR_BASE, TR_PERM_ROW, TR_POW_ROW, TR_Q0_CHK_ROW, TR_Q1_CHK_ROW,
  ROW_SUM_W0, ROW_TERMINAL, hasPostPowOrQchk,
  K0_IN, K1_IN, M_FINAL_IN, IN_LOG_ROWS, Q0_IN, Q1_IN,
} from './rec_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);

const LOCAL_ACC_ME3   = 91; // [m0, m1, m2, ichal, off, sel] -> [m0', m1', m2']
const LOCAL_ACC_U64   = 92; // [acc_{k-1}..acc_0, blob_8kB, sel] -> [acc'_{k-1}..acc'_0]
const LOCAL_FLUSH_SVR = 93; // [..., sel, val, rhs, elS, acc, A0, A1, A2, cnt] -> [acc']
const LOCAL_ACC_RANGE = 94; // [sel_{n-1}..sel_0, m0, m1, m2, blob_24nB] -> [m0', m1', m2']
const B0AB1_LOCAL_IDS = [91, 92, 93, 94];

const bhName = (r) => `c_${r >> 8}_${(r & 255) >> 4}`;

export function buildRecAirPartB0aB1(innerCfg = INNER_PROD_CFG, {compact = true, reservedIds = new Set()} = {}) {
  const header = [
    13n, 10n, 5n, 4n, 23n, 17n,
    BigInt(innerCfg.foldPow[0]), BigInt(innerCfg.foldPow[1]),
    BigInt(innerCfg.queryPow[0]), BigInt(innerCfg.queryPow[1]),
  ];
  const defs = [];
  const def = (id, body) => defs.push(asm(body, id, 'DEFINE'));

  // 91. LOCAL_ACC_ME3: [m0, m1, m2, ichal, off, sel] -> [m0', m1', m2']
  def(LOCAL_ACC_ME3, asm(
    'TOALTSTACK',
    'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'SWAP', 'OVER', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK',
    'SWAP', 'OVER', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK',
    'MUL', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK',
  ));

  // 92. LOCAL_ACC_U64: [acc_{k-1}..acc_0, blob_8kB, sel] -> [acc'_{k-1}..acc'_0]
  def(LOCAL_ACC_U64, asm(
    -1, 'TOALTSTACK',
    'BEGIN',
      'SWAP', 8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
      2, 'PICK', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK',
      'SWAP', 'OVER', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'IF', 'DROP', 1, 'ELSE', 0, 'ENDIF', 'UNTIL',
  ));

  // 93. LOCAL_FLUSH_SVR: [..., sel_0, val_0, rhs_0, R0, R1, R2, cnt] -> [canon(S)]
  //     Factored Horner: ZERO el9/el15 MULE_RAW, ZERO CANON17, ZERO trailing ROLLs inside loop (-250k ops!)
  def(LOCAL_FLUSH_SVR, asm(
    0, 'SWAP',                                                // [..., sel, val, rhs, R0(4), R1(3), R2(2), acc=0(1), cnt(0)]
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      6, 'ROLL', 6, 'ROLL', AFN.MULE_RAW, 'INVOKE',
      5, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'TOALTSTACK', // < 31*P^2
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',                                  // < 34*P^2 << 256*P^2
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  ));

  // 94. LOCAL_ACC_RANGE: [sel_{n-1}..sel_0, m0, m1, m2, blob_24nB] -> [m0', m1', m2']
  //     Consumes sel_0 with blob[0..24], sel_1 with blob[24..48], ..., sel_{n-1} with last 24B!
  def(LOCAL_ACC_RANGE, asm(
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', // [..., sel, m0, m1, m2, ef24] | alt: rem
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', // alt: rem, u2
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', // alt: rem, u2, u1
      B0, 'CAT', 'BIN2NUM',               // [..., sel, m0, m1, m2, u0]
      4, 'ROLL',                          // [..., m0, m1, m2, u0, sel]
      'TUCK', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK', // [..., m1, m2, sel] | alt: rem, u2, u1, m0'
      'DUP', 'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // [..., m1, m2, sel, sel, u1] | alt: rem, u2, m0'
      'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK',         // [..., m2, sel] | alt: rem, u2, m0', m1'
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', // [..., m2, sel, u2] | alt: rem, m0', m1'
      'MUL', 'ADD',                                  // [..., m2']
      'FROMALTSTACK', 'FROMALTSTACK', 'ROT',         // [..., m0', m1', m2']
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',
  ));

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'pub96', 'ctx32', 'ichal', 'clExp24', 'al']);
  const mul = (out = null) => sb.op(2, out, FN.MULE_PK, 'INVOKE');
  const mulR = (out = null) => sb.op(2, out, AFN.MULE_RAW, 'INVOKE');
  const add = (out = null) => sb.op(2, out, HFN.ADD_PK, 'INVOKE');
  const addR = (out = null) => sb.op(2, out, 'ADD');
  const canon = (out = null) => sb.op(1, out, FN.CANON17, 'INVOKE');
  const sub = (out = null) => sb.op(2, out, HFN.SUB_PK, 'INVOKE');
  const subR = (out = null) => sb.op(2, out, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
  const om = (out = null) => sb.op(1, out, HFN.ONE_M_PK, 'INVOKE');

  // ========================================================================= 1. Selectors: ql/qh/el, eq5[20..24], eh[0..15] -> 76 chunks c[20..24][h]
  sb.roll('rzc'); sb.op(1, ['r03', 'rzcR'], 96, 'SPLIT');
  sb.roll('rzcR'); sb.op(1, ['r47', 'r812'], 96, 'SPLIT');

  sb.roll('r03'); sb.op(1, ['r0', 'r1', 'r2', 'r3'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r0'); sb.pick('r1'); mul('ql3');
  sb.pick('r0'); sb.pick('ql3'); sub('ql1');
  sb.roll('r1'); sb.pick('ql3'); sub('ql2');
  sb.roll('r0'); om(); sb.pick('ql2'); sub('ql0');

  sb.pick('r2'); sb.pick('r3'); mul('qh3');
  sb.pick('r2'); sb.pick('qh3'); sub('qh1');
  sb.roll('r3'); sb.pick('qh3'); sub('qh2');
  sb.roll('r2'); om(); sb.pick('qh2'); sub('qh0');

  sb.pick('qh2'); sb.pick('ql1'); mul('el9');
  sb.pick('qh2'); sb.pick('ql2'); mul('el10');
  sb.pick('qh2'); sb.pick('ql3'); mul('el11');
  sb.pick('qh3'); sb.pick('ql0'); mul('el12');
  sb.pick('qh3'); sb.pick('ql1'); mul('el13');
  sb.pick('qh3'); sb.roll('ql3'); mul('el15');
  sb.pick('qh3'); sb.pick('el10'); addR(); sb.pick('el11'); addR(); canon('el10_15');
  sb.pick('el10_15'); sb.pick('el15'); sub('el10_14');
  sb.pick('el15'); om('omEl15');
  sb.pick('qh3'); om('omQh3');

  sb.roll('r812'); sb.op(1, ['r8', 'r9', 'r10', 'r11', 'r12'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r8'); sb.pick('r9'); mul('p11');
  sb.pick('r8'); sb.pick('p11'); sub('p10');
  sb.roll('r9'); sb.pick('p11'); sub('p01');
  sb.roll('r8'); om(); sb.pick('p01'); sub('p00');
  sb.pick('r11'); om('om11');
  sb.pick('r12'); sb.roll('om11'); mul(); sb.pick('r10'); mul('k20');
  sb.pick('k20'); sb.pick('p00'); mul('eq5_20');
  sb.pick('k20'); sb.roll('p10'); mul('eq5_21');
  sb.pick('k20'); sb.roll('p01'); mul('eq5_22');
  sb.roll('k20'); sb.roll('p11'); mul('eq5_23');
  sb.roll('r12'); sb.roll('r11'); mul(); sb.roll('r10'); om(); mul(); sb.roll('p00'); mul('eq5_24');

  // Keep eq5_20, eq5_21 for instant full-block sums!
  sb.roll('r47'); sb.op(1, Array.from({length: 16}, (_, i) => `eh_${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  for (let b = 20; b <= 23; b++) {
    for (let h = 0; h < 16; h++) sb.pick(`eh_${h}`);
    if (b <= 21) sb.pick(`eq5_${b}`); else sb.roll(`eq5_${b}`);
    sb.push(null, 16);
    sb.op(18, Array.from({length: 16}, (_, h) => `c_${b}_${h}`), AFN.SCALE_N, 'INVOKE');
  }
  for (let h = 0; h < 12; h++) sb.roll(`eh_${h}`);
  sb.roll('eq5_24'); sb.push(null, 12);
  sb.op(14, Array.from({length: 12}, (_, h) => `c_24_${h}`), AFN.SCALE_N, 'INVOKE');
  for (let h = 15; h >= 12; h--) sb.drop(`eh_${h}`);

  // Helper that automatically collapses full block 20 (all 16 h) or block 21 (all 16 h) into eq5_20 / eq5_21!
  const sumNames = (names, outName) => {
    const s = new Set(names);
    const out = [];
    for (const b of [20, 21]) {
      let full = true;
      for (let h = 0; h < 16; h++) if (!s.has(`c_${b}_${h}`)) { full = false; break; }
      if (full) {
        out.push(`eq5_${b}`);
        for (let h = 0; h < 16; h++) s.delete(`c_${b}_${h}`);
      }
    }
    for (const n of names) if (s.has(n)) { out.push(n); s.delete(n); }
    sb.pick(out[0]);
    for (let i = 1; i < out.length; i++) { sb.pick(out[i]); addR(); }
    canon(outName);
  };

  // ========================================================================= 2. Part B0a selectors & RHS (deduplicated!)
  const trAbsP1 = (p) => (p === 0 ? ROW_TR_BASE : (hasPostPowOrQchk(p - 1) ? TR_PERM_ROW[p] - 1 : TR_PERM_ROW[p - 1] + 9));
  const P = (p) => bhName(TR_PERM_ROW[p]);
  const A15 = (p) => bhName(trAbsP1(p));

  sb.pick('c_20_0'); sb.pick('el15'); mul('sTrP0');
  {
    const capMeChunks = [], capCurChunks = [];
    for (let p = 1; p < 57; p++) {
      if (hasPostPowOrQchk(p - 1)) capCurChunks.push(bhName(TR_PERM_ROW[p] - 1));
      else capMeChunks.push(P(p - 1));
    }
    sumNames(capMeChunks, 'sCapMe_noL');
    sb.roll('sCapMe_noL'); sb.pick('el9'); mul('sCapMe');
    sumNames(capCurChunks, 'sCapCur_noL');
    sb.roll('sCapCur_noL'); sb.pick('el15'); mul('sCapCur');
  }

  // Deduplicated dmeSel (only 9 unique!) & dcurSel (only 2 unique!)
  const dmeSelVar = new Array(15);
  const dcurSelVar = new Array(15);
  {
    const zcbPad = Array.from({length: IN_LOG_ROWS}, (_, r) => P(5 + 2 * r));
    const shRnds = Array.from({length: IN_LOG_ROWS}, (_, r) => P(27 + r));
    const mf123 = [1, 2, 3].map((s) => P(50 + s));
    const dcurPow = [...[1, 2, 3, 4].map((s) => A15(36 + s)), ...[0, 1, 2, 3].map((s) => A15(44 + s))];
    sumNames(zcbPad, 'sZcbPad');
    sumNames([...shRnds, P(34), ...mf123], 'sSh35Mf');
    sumNames(dcurPow, 'sDcurPow');
    sumNames([P(0), P(1), P(3), P(18), P(19), P(20), P(21), P(22), P(23), P(24), P(25), P(48), P(49)], 'dmeBase');
    sumNames(['c_20_0', A15(41), A15(43), A15(48), A15(56)], 'dcur0');
    sb.pick('dcur0'); sb.pick('sDcurPow'); add('dcur1');
    const seen = new Map();
    for (let i = 0; i < 15; i++) {
      const dm = ['dmeBase'];
      if (i < 5 || i >= 8) dm.push(P(2));
      if (i < 9) dm.push(P(26));
      if (i >= 9) dm.push('sZcbPad', P(50));
      if (i < 3) dm.push(P(41), P(50));
      if (i === 3 || i >= 5) dm.push(P(41));
      if (i >= 6) dm.push('sSh35Mf');
      if (i === 6 || i >= 8) dm.push(P(35));
      if (i === 0 || i >= 2) dm.push(P(54));
      const key = dm.join('|');
      if (!seen.has(key)) {
        const nm = `dmU_${seen.size}`;
        sumNames(dm, nm);
        seen.set(key, nm);
      }
      dmeSelVar[i] = seen.get(key);
      dcurSelVar[i] = (i === 6 || i >= 8) ? 'dcur1' : 'dcur0';
    }
    sb.drop('dmeBase'); sb.drop('sSh35Mf'); sb.drop('sZcbPad');

    // Stream dcurRhs[14..0] (af0b + rt1 + TAG_POW) via LOCAL_ACC_U64!
    const accU64Ichal = (k, byteOff, selName, targetPrefix) => {
      sb.pick('ichal');
      sb.op(1, null, ...(byteOff > 0 ? [byteOff, 'SPLIT', 'NIP'] : []), k * 8, 'SPLIT', 'DROP');
      sb.pick(selName);
      sb.op(k + 2, Array.from({length: k}, (_, i) => `${targetPrefix}${k - 1 - i}`), LOCAL_ACC_U64, 'INVOKE');
    };
    const canon15Loop = (prefix) => {
      sb.op(15, Array.from({length: 15}, (_, i) => `${prefix}${14 - i}`),
        15, 'BEGIN', 'SWAP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
        15, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      );
    };

    sb.pushMany(Array.from({length: 15}, (_, i) => `dcurRhs_${14 - i}`),
      15, 'BEGIN', 0, 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    );
    accU64Ichal(15, 80, A15(48), 'dcurRhs_');   // af0b[0..14]
    accU64Ichal(5, 40, A15(41), 'dcurRhs_');    // rt1[0..4]
    sb.roll('dcurRhs_6'); sb.roll('sDcurPow'); sb.op(2, 'dcurRhs_6', TAG_POW, 'MUL', 'ADD');
    // Put dcurRhs_14..0 back in order and canon15!
    for (let i = 14; i >= 0; i--) sb.roll(`dcurRhs_${i}`);
    canon15Loop('dcurRhs_');

    // Stream dmeRhs[14..0] (header + stmt[0..19] + rt0 + oy + af1b + af2b + af3b + TAG_POW + col/next) via LOCAL_ACC_U64!
    sb.roll('pub96'); sb.op(1, ['ph32', 'st64'], 32, 'SPLIT');
    sb.roll('ph32');
    sb.op(1, Array.from({length: 8}, (_, i) => `ph_${i}`),
      'BEGIN', 4, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP');
    // Initialize dmeRhs[14..0] (dmeRhs_14 bottom .. dmeRhs_0 top):
    for (let i = 14; i >= 0; i--) {
      if (i < 10) { sb.pick(P(0)); sb.op(1, null, header[i], 'MUL'); }
      else { sb.pick(P(0)); sb.roll(`ph_${i - 10}`); sb.op(2, null, 'MUL'); }
      if (i < 3) { sb.pick(P(1)); sb.roll(`ph_${5 + i}`); sb.op(3, null, 'MUL', 'ADD'); }
      if (i === 0) { sb.pick(P(54)); sb.op(2, null, TAG_POW, 'MUL', 'ADD'); }
      if (i === 3) { sb.pick(P(41)); sb.op(2, null, TAG_POW, 'MUL', 'ADD'); }
      if (i === 6) { sb.pick(P(35)); sb.op(2, null, TAG_POW, 'MUL', 'ADD'); }
      sb.renameTop(1, [`dmeRhs_${i}`]);
    }
    // Add P(1) * stmt[8..19] (= st64 || ctx32, 96 B = 12 u64le) into dmeRhs[3..14]!
    sb.op(3, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK'); // save dmeRhs_0, dmeRhs_1, dmeRhs_2
    sb.roll('st64'); sb.roll('ctx32'); sb.op(2, null, 'CAT');
    sb.pick(P(1));
    sb.op(14, Array.from({length: 12}, (_, i) => `dmeRhs_${14 - i}`), LOCAL_ACC_U64, 'INVOKE');
    sb.pushMany(['dmeRhs_2', 'dmeRhs_1', 'dmeRhs_0'], 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');

    // Stream rt0(5), oy(3), af3b(3), af1b(15), af2b(15), col_eval(8x15), next_tail(9) via LOCAL_ACC_U64!
    accU64Ichal(5, 0, P(2), 'dmeRhs_');       // rt0[0..4]
    accU64Ichal(3, 800, P(41), 'dmeRhs_');    // oy[0..2]
    accU64Ichal(3, 440, P(50), 'dmeRhs_');    // af3b[0..2]
    accU64Ichal(15, 200, P(48), 'dmeRhs_');   // af1b[0..14]
    accU64Ichal(15, 320, P(49), 'dmeRhs_');   // af2b[0..14]
    sb.pick('ichal'); sb.op(1, 'colBlob', 1776, 'SPLIT', 'NIP', 960, 'SPLIT', 'DROP');
    for (let p = 18; p <= 25; p++) sb.pick(P(p));
    sb.op(24, Array.from({length: 15}, (_, i) => `dmeRhs_${14 - i}`),
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'BEGIN',
        120, 'SPLIT', 'SWAP', 'FROMALTSTACK', 'ROT', 'TOALTSTACK',
        LOCAL_ACC_U64, 'INVOKE',
        'FROMALTSTACK', 'SIZE', 'NOT',
      'UNTIL',
      'DROP',
    );
    accU64Ichal(9, 2736, P(26), 'dmeRhs_');   // next_eval tail[0..8]
    canon15Loop('dmeRhs_');

    // meSel_noL & meRhs_noL (using LOCAL_ACC_RANGE for contiguous ichal blocks -> cuts ~500B!)
    const zcEx = Array.from({length: IN_LOG_ROWS}, (_, r) => P(6 + 2 * r));
    const shEx = Array.from({length: IN_LOG_ROWS}, (_, r) => P(28 + r));
    const k0Ex = Array.from({length: K0_IN}, (_, s) => P(36 + s));
    const k1Ex = Array.from({length: K1_IN}, (_, s) => P(44 + s));
    const mfEx = Array.from({length: M_FINAL_IN}, (_, s) => P(51 + s));

    sumNames([P(3), ...zcEx, P(27), ...shEx, P(35), P(41), ...mfEx], 'meSel0');
    sumNames([...k0Ex, ...k1Ex], 'meSelK01');
    sb.pick('meSel0'); sb.pick('meSelK01'); add('meSel12');
    sumNames([P(27), P(35), 'meSelK01'], 'meSel3');
    sb.pick(P(27)); sb.pick(P(35)); add('meSel45');
    sb.pick(P(4)); sb.renameTop(1, ['meSel68']);
    sb.pick(P(43)); sb.renameTop(1, ['meSel911']);
    sb.drop('meSelK01');

    const accMeOne = (accNames, selName, byteOff) => {
      sb.roll(accNames[0]); sb.roll(accNames[1]); sb.roll(accNames[2]);
      sb.pick('ichal'); sb.push(null, byteOff); sb.pick(selName);
      sb.op(6, accNames, LOCAL_ACC_ME3, 'INVOKE');
    };
    const accMeRange = (accNames, sels, byteOff) => {
      for (let i = sels.length - 1; i >= 0; i--) sb.pick(sels[i]);
      sb.roll(accNames[0]); sb.roll(accNames[1]); sb.roll(accNames[2]);
      sb.pick('ichal'); sb.op(1, null, byteOff, 'SPLIT', 'NIP', sels.length * 24, 'SPLIT', 'DROP');
      sb.op(sels.length + 4, accNames, LOCAL_ACC_RANGE, 'INVOKE');
    };

    sb.push('mr0', 0); sb.push('mr1', 0); sb.push('mr2', 0);
    accMeOne(['mr0', 'mr1', 'mr2'], P(3), 1280);
    accMeOne(['mr0', 'mr1', 'mr2'], P(27), 1328);
    accMeOne(['mr0', 'mr1', 'mr2'], P(35), 1304);
    accMeOne(['mr0', 'mr1', 'mr2'], P(41), 776);
    accMeRange(['mr0', 'mr1', 'mr2'], zcEx, 944);
    accMeRange(['mr0', 'mr1', 'mr2'], shEx, 1112);
    accMeRange(['mr0', 'mr1', 'mr2'], mfEx, 680);

    sb.push('mrk0', 0); sb.push('mrk1', 0); sb.push('mrk2', 0);
    accMeRange(['mrk0', 'mrk1', 'mrk2'], [...k0Ex, ...k1Ex], 464);

    sb.push('mr3', 0); sb.push('mr4', 0); sb.push('mr5', 0);
    accMeOne(['mr3', 'mr4', 'mr5'], P(27), 1400);
    accMeOne(['mr3', 'mr4', 'mr5'], P(35), 1352);

    sb.push('mr6', 0); sb.push('mr7', 0); sb.push('mr8', 0);
    accMeOne(['mr6', 'mr7', 'mr8'], P(4), 1376);

    sb.push('mr9', 0); sb.push('mr10', 0); sb.push('mr11', 0);
    accMeOne(['mr9', 'mr10', 'mr11'], P(43), 824);

    sb.roll('mr1'); sb.roll('mrk0'); addR(); sb.renameTop(1, ['mr1']);
    sb.roll('mr2'); sb.roll('mrk1'); addR(); sb.renameTop(1, ['mr2']);
    sb.roll('mr3'); sb.roll('mrk2'); addR(); sb.renameTop(1, ['mr3']);
    for (let i = 0; i < 12; i++) { sb.roll(`mr${i}`); canon(`meRhs_${i}`); }
  }

  // ========================================================================= 3. Part B1 selectors, sLane[0..14], idxValSum (Stride-16!)
  const limbZeroVar = new Array(8).fill(null);
  const limbBoolVar = new Array(8).fill(null);
  {
    sumNames([36, 37, 38, 39, 40].map(P), 'Bp_f0');
    sb.pick(P(42)); sb.renameTop(1, ['Bp_q0']);
    sumNames([44, 45, 46, 47].map(P), 'Bp_f1');
    sb.pick(P(55)); sb.renameTop(1, ['Bp_q1']);
    sumNames(['Bp_f0', 'Bp_q0', 'Bp_f1', 'Bp_q1'], 'B_pow');
    sb.pick('B_pow'); sb.roll('el10'); mul('sR0');
    sb.pick('B_pow'); sb.roll('el11'); mul('sR1');
    sb.pick('B_pow'); sb.pick('el12'); mul('sR2');
    sb.roll('B_pow'); sb.pick('el13'); mul('sR3');

    const powGroups = [
      ['Bp_f0', innerCfg.foldPow[0]],
      ['Bp_q0', innerCfg.queryPow[0]],
      ['Bp_f1', innerCfg.foldPow[1]],
      ['Bp_q1', innerCfg.queryPow[1]],
    ];
    for (let g = 0; g < 4; g++) {
      sb.pick(powGroups[g][0]); sb.op(1, null, 1n << BigInt(powGroups[g][1]), 'MUL');
      if (g > 0) addR();
    }
    canon(); sb.pick('el13'); mul('sPowScale');

    // Deduplicate identical (g2, g3) limb selectors & reuse sR2/sR3 directly (saves ~220 B & ~100k ops in prod!)
    const limbSelCache = new Map([
      ['Bp_f0,Bp_q0,Bp_f1,Bp_q1|', 'sR2'],
      ['|Bp_f0,Bp_q0,Bp_f1,Bp_q1', 'sR3'],
    ]);
    for (let k = 0; k < 8; k++) {
      const z2 = [], z3 = [], b2 = [], b3 = [];
      for (const [gn, bits] of powGroups) {
        const rem = 32 - bits;
        if (2 * k >= rem) z2.push(gn);
        else if (2 * k + 1 === rem) b2.push(gn);
        if (k < 4) {
          const lo = 16 + 2 * k;
          if (lo >= rem) z3.push(gn);
          else if (lo + 1 === rem) b3.push(gn);
        }
      }
      const getLimbSel = (g2, g3, tag) => {
        if (g2.length === 0 && g3.length === 0) return null;
        const key = `${g2.join(',')}|${g3.join(',')}`;
        if (limbSelCache.has(key)) return limbSelCache.get(key);
        const outName = `sL_${tag}`;
        let has = false;
        if (g2.length > 0) {
          sb.pick(g2[0]); for (let i = 1; i < g2.length; i++) { sb.pick(g2[i]); addR(); }
          if (g2.length > 1) canon();
          sb.pick('el12'); mulR();
          has = true;
        }
        if (g3.length > 0) {
          sb.pick(g3[0]); for (let i = 1; i < g3.length; i++) { sb.pick(g3[i]); addR(); }
          if (g3.length > 1) canon();
          sb.pick('el13'); mulR();
          if (has) addR();
        }
        canon(outName);
        limbSelCache.set(key, outName);
        return outName;
      };
      limbZeroVar[k] = getLimbSel(z2, z3, `z${k}`);
      limbBoolVar[k] = getLimbSel(b2, b3, `b${k}`);
    }
    sb.drop('Bp_f0'); sb.drop('Bp_q0'); sb.drop('Bp_f1'); sb.drop('Bp_q1');
    sb.drop('el13');

    sb.pick('c_24_11'); sb.roll('el12'); mul('sTerm');

    const stMasks = new Map(), clMasks = new Map();
    const markM = (m, r) => { const k = bhName(r); m.set(k, (m.get(k) || 0) | (1 << (r & 15))); };
    for (const rb of TR_POW_ROW) for (let o = 0; o < 4; o++) { markM(stMasks, rb + o); markM(clMasks, rb + o); }
    for (let p = 0; p < 57; p++) {
      const st = TR_PERM_ROW[p];
      if ((p >= 36 && p <= 40) || (p >= 44 && p <= 47)) { markM(stMasks, st + 14); markM(clMasks, st + 14); }
      else if (p === 42 || p === 55) {
        for (let o = 14; o < 16; o++) { markM(stMasks, st + o); markM(clMasks, st + o); }
        const qb = st + 16;
        for (let k = 0; k < 14; k++) { markM(stMasks, qb + 4 * k + 3); markM(clMasks, qb + 4 * k + 3); }
        for (let r = qb + 56; r < qb + 63; r++) { markM(stMasks, r); markM(clMasks, r); }
      } else if (p === 43) {
        for (let o = 10; o < 16; o++) { markM(stMasks, st + o); markM(clMasks, st + o); }
        const qb = st + 16;
        for (let k = 0; k < 9; k++) { markM(stMasks, qb + 4 * k + 3); markM(clMasks, qb + 4 * k + 3); }
        for (let r = qb + 36; r < qb + 47; r++) { markM(stMasks, r); markM(clMasks, r); }
      } else if (p === 56) {
        for (let o = 10; o < 16; o++) { markM(stMasks, st + o); markM(clMasks, st + o); }
        const qb = st + 16;
        for (let k = 0; k < 3; k++) { markM(stMasks, qb + 4 * k + 3); markM(clMasks, qb + 4 * k + 3); }
        for (let r = qb + 12; r < qb + 15; r++) { markM(stMasks, r); markM(clMasks, r); }
        markM(clMasks, qb + 15);
      } else {
        for (let o = 10; o < 16; o++) { markM(stMasks, st + o); if (p >= 34) markM(clMasks, st + o); }
      }
    }
    for (let r = ROW_SUM_W0; r < ROW_TERMINAL; r++) markM(clMasks, r);
    for (const rb of [...TR_Q0_CHK_ROW, ...TR_Q1_CHK_ROW]) for (let o = 0; o < 3; o++) { markM(stMasks, rb + o); markM(clMasks, rb + o); }

    const maskVar = {0xffff: null, 0x7fff: 'omEl15', 0x0fff: 'omQh3', 0xfc00: 'el10_15', 0x7c00: 'el10_14'};
    const emitMaskSum = (mMap, outName) => {
      const byMask = new Map();
      for (const [k, m] of mMap.entries()) {
        if (!byMask.has(m)) byMask.set(m, []);
        byMask.get(m).push(k);
      }
      let has = false;
      for (const [m, ks] of byMask.entries()) {
        sumNames(ks, '_ms_tmp');
        sb.roll('_ms_tmp');
        if (maskVar[m] !== null) { sb.pick(maskVar[m]); mulR(); }
        if (has) addR();
        has = true;
      }
      canon(outName);
    };
    emitMaskSum(stMasks, 'sPresSt');
    emitMaskSum(clMasks, 'sPresCl');
    sb.drop('el10_15'); sb.drop('el10_14'); sb.drop('omEl15'); sb.drop('omQh3');
    sb.drop('eq5_21'); sb.drop('eq5_20');

    const allQ = [
      ...TR_Q0_CHK_ROW.map((rb, k) => ({rb, lane: k < 14 ? 1 + k : k - 14, qVar: `q0i_${k}`})),
      ...TR_Q1_CHK_ROW.map((rb, k) => ({rb, lane: k < 14 ? 1 + k : k - 14, qVar: `q1i_${k}`})),
    ];
    for (let j = 0; j < 4; j++) {
      const ks = allQ.filter((q) => ((q.rb & 15) >> 2) === j).map((q) => bhName(q.rb));
      sumNames(ks, '_bq_tmp');
      sb.roll('_bq_tmp'); sb.pick(`qh${j}`); mulR();
      if (j > 0) addR();
    }
    canon('B_q');
    sb.pick('B_q'); sb.roll('ql0'); mul('sQ0');
    sb.pick('B_q'); sb.roll('ql1'); mul('sQ1');
    sb.roll('B_q'); sb.pick('ql2'); mul('sQ2');

    for (let lane = 0; lane < 15; lane++) {
      const byJ = new Map();
      for (const q of allQ) {
        if (q.lane !== lane) continue;
        const j = (q.rb & 15) >> 2;
        if (!byJ.has(j)) byJ.set(j, []);
        byJ.get(j).push(bhName(q.rb));
      }
      let has = false;
      for (const [j, ks] of byJ.entries()) {
        sb.pick(ks[0]);
        for (let i = 1; i < ks.length; i++) { sb.pick(ks[i]); addR(); }
        if (ks.length > 1) canon();
        sb.pick(`qh${j}`); mulR();
        if (has) addR();
        has = true;
      }
      canon(`sLane_${lane}`);
    }

    sb.roll('ichal'); sb.op(1, null, 1456, 'SPLIT', 'NIP', 320, 'SPLIT', 'DROP');
    sb.op(1, [
      ...Array.from({length: Q0_IN}, (_, k) => `q0i_${k}`),
      ...Array.from({length: Q1_IN}, (_, k) => `q1i_${k}`),
    ], 'BEGIN', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP');
    for (let j = 0; j < 4; j++) {
      const items = allQ.filter((q) => ((q.rb & 15) >> 2) === j);
      for (let i = 0; i < items.length; i++) {
        sb.pick(bhName(items[i].rb)); sb.roll(items[i].qVar); sb.op(2, null, 'MUL');
        if (i > 0) addR();
      }
      canon(); sb.roll(`qh${j}`); mulR();
      if (j > 0) addR();
    }
    canon(); sb.pick('ql2'); mul('idxValSum');

    // Drop ALL 76 c[b][h] chunks in ONE tiny 15-byte loop (instead of 76 explicit ROLL DROPs = -220B!)
    // c_20_0..c_24_11 are contiguous at a fixed depth!
    const firstCIdx = sb.frame.indexOf('c_20_0');
    const aboveC = sb.frame.length - (firstCIdx + 76);
    if (sb.frame[firstCIdx + 75] !== 'c_24_11') throw new Error('c_b_h not contiguous!');
    // Move `aboveC` items to alt, drop 76 items via loop, restore `aboveC` items!
    sb.emit(
      aboveC, 'BEGIN', 'SWAP', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      76, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      aboveC, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    );
    sb.frame.splice(firstCIdx, 76);
  }

  // ========================================================================= 4. Unpack col[0..51], cur_63, nxt[0..19], nxt[26..31], me, raw, dme, dcur (raw SUB!)
  sb.roll('col');
  sb.op(1, ['col0_52', 'colTail'], 52 * 24, 'SPLIT');
  sb.roll('colTail'); sb.op(1, 'cur_63', 11 * 24, HFN.GET_PK17, 'INVOKE');
  sb.roll('col0_52'); sb.op(1, Array.from({length: 52}, (_, i) => `cur_${i}`), HFN.UNP_FWD_PK, 'INVOKE');

  sb.roll('nxt');
  sb.op(1, ['nxt0_20', 'nxtTail'], 20 * 24, 'SPLIT');
  sb.roll('nxtTail'); sb.op(1, 'nxt26_32', 6 * 24, 'SPLIT', 'NIP');
  sb.roll('nxt0_20'); sb.op(1, Array.from({length: T}, (_, i) => `nxt_${i}`), HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('nxt26_32'); sb.op(1, Array.from({length: 6}, (_, i) => `nxt_${26 + i}`), HFN.UNP_FWD_PK, 'INVOKE');

  for (let i = 0; i < T; i++) sb.roll(`cur_${32 + i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `me_${i}`), AFN.APPLY_ME_PK, 'INVOKE');
  for (let i = 0; i < T; i++) sb.pick(`nxt_${i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `raw_${i}`), AFN.APPLY_ME_INV_PK, 'INVOKE');
  // Raw dme & dcur (< 2*P -> safe for MULE_RAW < 30*P^2 -> saves 30 CANON17 = -100k ops!)
  for (let i = 0; i < 15; i++) {
    sb.pick(`raw_${i}`); sb.pick(`me_${i}`); subR(`dme_${i}`);
    sb.roll(`raw_${i}`); sb.pick(`cur_${i}`); subR(`dcur_${i}`);
  }

  sb.roll('al');
  sb.op(1, 'al_pk', HFN.UNPF_FAST, 'INVOKE', 272, 'LSHIFTNUM', 'SWAP', 136, 'LSHIFTNUM', 'ADD', 'ADD');
  sb.pick('al_pk'); sb.op(1, ['A0', 'A1', 'A2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('al_pk'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a2'); sb.op(1, ['A2_0', 'A2_1', 'A2_2'], FN.UNPK_SK, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a4'); sb.op(1, 'a8', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a8'); sb.pick('a4'); mul('a12');
  sb.pick('a12'); sb.roll('al_pk'); mul('a13');
  sb.pick('a8'); sb.op(1, 'a16', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a16'); sb.roll('a4'); mul('a20');
  sb.pick('a16'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE');
  sb.roll('a8'); mul(); sb.roll('a2'); mul('a42');

  const hornerPush = () => {
    sb.roll('acc');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
    sb.op(4, 'acc', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
    sb.op(2, 'acc', 'ADD');
  };

  // ========================================================================= 5. Flush Part B0a (67 pushes -> partB0a_24!)
  sb.push('acc', 0);
  for (let i = 0; i < 4; i++) {
    sb.pick('sTrP0'); sb.pick(`cur_${i}`); mulR();
    sb.pick('sTrP0'); sb.op(2, null, DOMAIN_FS_IN[i], 'MUL', 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
    hornerPush();
  }
  // Pushes 4..19: factor sTrP0 OUTSIDE 16-iter Horner (-50k ops!)
  for (let i = 19; i >= 4; i--) sb.pick(`cur_${i}`);
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 0); sb.push(null, 16);
  sb.op(16 + 5, 'sTrSum',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      4, 'ROLL', 'ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  );
  sb.roll('acc'); canon(); sb.roll('a16'); mulR();
  sb.roll('sTrSum'); sb.pick('sTrP0'); mulR();
  sb.op(2, 'acc', 'ADD');

  for (let i = 19; i >= 15; i--) { sb.roll(`raw_${i}`); sb.pick(`cur_${i}`); sb.roll(`me_${i}`); }
  sb.roll('acc'); sb.roll('sTrP0'); sb.roll('sCapCur'); sb.roll('sCapMe');
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 5);
  sb.op(15 + 8, ['acc'],
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      9, 'PICK', 6, 'PICK', AFN.MULE_RAW, 'INVOKE', 'TOALTSTACK',
      9, 'PICK', 9, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 5, 'PICK', AFN.MULE_RAW, 'INVOKE', 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
      8, 'ROLL', 8, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 4, 'PICK', AFN.MULE_RAW, 'INVOKE', 'FROMALTSTACK', 'ADD', 'TOALTSTACK',
      6, 'ROLL', 3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',
      6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', '2DROP', '2DROP',
  );

  // Pushes 25..66: Factor el9 & el15 OUT of ALL 42 SVR pushes using alpha^2 & alpha (-250k ops & -120 B!)
  //   acc_67 = acc_25 * a42 + el9 * (a13 * S_dme + S_me) + (el15 * a12) * S_dcur
  for (let i = 14; i >= 0; i--) {
    sb.pick(dmeSelVar[i]); sb.roll(`dme_${i}`); sb.roll(`dmeRhs_${i}`);
  }
  sb.pick('A2_0'); sb.pick('A2_1'); sb.pick('A2_2'); sb.push(null, 15);
  sb.op(45 + 4, 'S_dme', LOCAL_FLUSH_SVR, 'INVOKE');

  for (let i = 14; i >= 0; i--) {
    sb.pick(dcurSelVar[i]); sb.roll(`dcur_${i}`); sb.roll(`dcurRhs_${i}`);
  }
  sb.roll('A2_0'); sb.roll('A2_1'); sb.roll('A2_2'); sb.push(null, 15);
  sb.op(45 + 4, 'S_dcur', LOCAL_FLUSH_SVR, 'INVOKE');

  const meSelMap = ['meSel0', 'meSel12', 'meSel12', 'meSel3', 'meSel45', 'meSel45', 'meSel68', 'meSel68', 'meSel68', 'meSel911', 'meSel911', 'meSel911'];
  for (let i = 11; i >= 0; i--) {
    sb.pick(meSelMap[i]); sb.roll(`me_${i}`); sb.roll(`meRhs_${i}`);
  }
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 12);
  sb.op(36 + 4, 'S_me', LOCAL_FLUSH_SVR, 'INVOKE');

  sb.roll('acc'); canon(); sb.roll('a42'); mulR();
  sb.roll('S_dme'); sb.roll('a13'); mulR(); sb.roll('S_me'); addR(); canon();
  sb.roll('el9'); mulR(); addR();
  sb.roll('el15'); sb.roll('a12'); mul(); sb.roll('S_dcur'); mulR(); addR();
  sb.op(1, 'partB0a_24', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  // ========================================================================= 6. Flush Part B1 (51 pushes -> partB1_24!)
  sb.push('acc', 0);

  for (let k = 0; k < 8; k++) {
    const zVar = limbZeroVar[k], bVar = limbBoolVar[k];
    if (!zVar && !bVar) {
      sb.push(null, 0);
    } else {
      if (zVar) { sb.pick(zVar); sb.pick(`cur_${20 + k}`); mulR(); }
      if (bVar) {
        sb.pick(`cur_${20 + k}`); sb.pick(`cur_${20 + k}`); sb.op(1, null, 1, HFN.SUB_PK, 'INVOKE'); mul();
        sb.pick(bVar); mulR();
        if (zVar) addR();
      }
    }
    hornerPush();
  }

  // Pushes 8..15: 8-iter loop for Q4_POWS(cur[20+k]) * sk!
  sb.pick('sR0'); sb.pick('sR1'); addR(); sb.pick('sR2'); addR(); sb.pick('sQ0'); addR(); sb.pick('sQ1'); addR(); canon('s8L');
  sb.pick('s8L'); sb.pick('sQ2'); add('s8Q');
  sb.pick('s8Q'); sb.pick('sR3'); add('s8QR');
  for (let k = 7; k >= 0; k--) {
    sb.pick(`cur_${20 + k}`);
    sb.pick(k < 4 ? 's8QR' : (k < 7 ? 's8Q' : 's8L'));
  }
  sb.roll('acc'); sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 8);
  // [..., cur_k, sel_k, acc, A0, A1, A2, cnt]
  sb.op(16 + 5, ['acc'],
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      // [cur=5, sel=4, acc=3, A0=2, A1=1, A2=0]
      5, 'ROLL', AFN.Q4_POWS, 'INVOKE', 'TOALTSTACK', '2DROP', 'FROMALTSTACK',
      5, 'ROLL', AFN.MULE_RAW, 'INVOKE', 'TOALTSTACK',
      3, 'ROLL', 3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', 'DROP',
  );
  sb.drop('s8QR'); sb.drop('s8Q'); sb.drop('s8L');

  // sum4, sum7, sum8
  sb.pick('cur_20');
  for (let k = 1; k < 4; k++) { sb.pick(`cur_${20 + k}`); sb.op(2, null, 2 * k, 'LSHIFTNUM', 'ADD'); }
  canon('sum4');
  sb.pick('sum4');
  for (let k = 4; k < 7; k++) { sb.pick(`cur_${20 + k}`); sb.op(2, null, 2 * k, 'LSHIFTNUM', 'ADD'); }
  canon('sum7');
  sb.pick('sum7'); sb.pick('cur_27'); sb.op(2, null, 14, 'LSHIFTNUM', 'ADD'); canon('sum8');

  // laneValSum = ql2 * sum_{lane=0..14} sLane[lane] * cur[lane] (15-iter loop -> saves ~300B!)
  for (let lane = 14; lane >= 0; lane--) { sb.roll(`sLane_${lane}`); sb.pick(`cur_${lane}`); }
  sb.push(null, 0); sb.push(null, 15);
  sb.op(32, 'lvSum',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      // [..., sL=2, cur=1, sum=0]
      'ROT', 'ROT', AFN.MULE_RAW, 'INVOKE', 'ADD',
      'FROMALTSTACK', 'DUP', 8, 'NUMEQUAL', 'IF', 'SWAP', FN.CANON17, 'INVOKE', 'SWAP', 'ENDIF',
      'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE',
  );
  sb.roll('lvSum'); sb.roll('ql2'); mul('laneValSum');

  // Pushes 16..21: 6 merged PoW + qChk checks!
  sb.pick('cur_26'); sb.roll('sum4'); sb.op(2, null, 16, 'LSHIFTNUM', 'ADD'); canon('qLo');
  sb.pick('cur_27'); sb.push(null, 0xffffffffn); sub('diffMaxP');
  sb.pick('cur_28'); sb.push(null, 0xffffffffn); sub('diffMaxQ');
  sb.pick('cur_28'); sb.op(1, null, 32, 'LSHIFTNUM');
  sb.pick('sum7'); sb.op(2, null, 18, 'LSHIFTNUM', 'ADD'); canon('lhsRecomp');

  sb.pick('cur_28'); sb.pick('qLo'); subR(); sb.pick('sR3'); mulR();
  sb.pick('idxValSum'); sb.pick('cur_27'); mulR(); addR(); hornerPush();

  sb.pick('cur_24'); sb.pick('cur_24'); sb.op(1, null, 1, HFN.SUB_PK, 'INVOKE'); mul(); sb.pick('sR3'); mulR();
  sb.pick('cur_27'); sb.pick('cur_27'); sb.op(1, null, 1, HFN.SUB_PK, 'INVOKE'); mul(); sb.pick('sQ2'); mulR();
  addR(); hornerPush();

  sb.pick('diffMaxP'); sb.pick('cur_24'); mul(); sb.pick('sR3'); mulR();
  sb.pick('diffMaxQ'); sb.pick('cur_27'); mul(); sb.pick('sQ2'); mulR();
  addR(); hornerPush();

  sb.roll('diffMaxP'); sb.pick('cur_25'); mul(); sb.pick('cur_24'); om(); subR(); sb.pick('sR3'); mulR();
  sb.roll('diffMaxQ'); sb.roll('cur_63'); mul(); sb.pick('cur_27'); om(); subR(); sb.pick('sQ2'); mulR();
  addR(); hornerPush();

  sb.pick('cur_24'); sb.pick('qLo'); mul(); sb.pick('sR3'); mulR();
  sb.pick('cur_27'); sb.roll('sum7'); mul(); sb.pick('sQ2'); mulR();
  addR(); hornerPush();

  sb.pick('cur_0'); sb.pick('cur_27'); sb.op(1, null, 32, 'LSHIFTNUM', FN.CANON17, 'INVOKE'); subR();
  sb.roll('sR3'); mulR();
  sb.roll('laneValSum'); addR();
  sb.roll('sPowScale'); sb.roll('qLo'); mulR();
  sb.roll('sQ2'); sb.roll('lhsRecomp'); mulR(); addR();
  sb.roll('idxValSum'); addR();
  sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

  // Pushes 22..24: sTerm * (cur[29+c] - clExp[c])
  sb.roll('clExp24');
  sb.op(1, ['ce_0', 'ce_1', 'ce_2'], 8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  for (let c = 0; c < 3; c++) {
    sb.pick(`cur_${29 + c}`); sb.roll(`ce_${c}`); subR();
    if (c < 2) sb.pick('sTerm'); else sb.roll('sTerm');
    mulR(); hornerPush();
  }

  // Pushes 25..44: factor sPresSt OUTSIDE 20-iter Horner (-65k ops!)
  for (let i = T - 1; i >= 0; i--) { sb.roll(`nxt_${i}`); sb.roll(`cur_${i}`); }
  sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 0); sb.push(null, T);
  sb.op(2 * T + 5, 'sPstSum',
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL',
    'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
  );
  sb.roll('acc'); canon(); sb.roll('a20'); mulR();
  sb.roll('sPstSum'); sb.roll('sPresSt'); mulR();
  sb.op(2, 'acc', 'ADD');

  sb.roll('nxt_26'); sb.pick('sum8'); subR(); sb.pick('sR2'); mulR(); hornerPush();
  sb.roll('nxt_27'); sb.pick('cur_28'); subR(); sb.roll('sR2'); mulR(); hornerPush();
  sb.roll('sR0'); sb.roll('sQ0'); add('sHi0');
  sb.roll('sR1'); sb.roll('sQ1'); add('sHi1');
  sb.pick('sHi0'); sb.pick('sHi1'); add(); sb.roll('nxt_28'); mulR();
  sb.roll('sHi0'); sb.pick('sum8'); mulR();
  sb.roll('sHi1'); sb.pick('cur_28'); sb.roll('sum8'); sb.op(2, null, 16, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  mulR(); addR();
  sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD'); hornerPush();

  for (let c = 0; c < 3; c++) {
    sb.roll(`nxt_${29 + c}`); sb.roll(`cur_${29 + c}`); subR();
    if (c < 2) sb.pick('sPresCl'); else sb.roll('sPresCl');
    mulR(); hornerPush();
  }

  sb.roll('acc');
  sb.op(1, 'partB1_24', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  sb.roll('partB0a_24'); sb.roll('partB1_24'); sb.op(2, 'out48', 'CAT');
  const nRem = sb.frame.length - 1;
  sb.op(nRem + 1, ['out48'],
    'TOALTSTACK',
    nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
  );
  if (sb.frame.length !== 1 || sb.frame[0] !== 'out48') {
    throw new Error(`Part B0aB1 stack leak: [${sb.frame.join(', ')}]`);
  }

  const raw = asm(...sb.finish());
  const fullDefs = Buffer.concat([...defs, asm(raw, 98, 'DEFINE')]);
  if (!compact) return fullDefs;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...B0AB1_LOCAL_IDS, ...reservedIds, 98, 99]);
  const frozen = new Set([LOCAL_ACC_ME3, LOCAL_ACC_U64, LOCAL_FLUSH_SVR, LOCAL_ACC_RANGE]);
  return compactProgram(fullDefs, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, frozenOrigIds: frozen}).bytecode;
}
