// Modular CashVM (BCH-2026) Split Parts P3a & P3b of REC3-RV32IM-v1 Outer Recursive AIR (297 constraints total):
//   - P3a blob (entries 120, 98, 99, 100, 121):
//       120 (P3_PREP): [oe(2304B), rzc(312B)] -> [preEq37(888B), preOutMe(912B)] (computed ONCE!)
//        98 (P3_1, 57c): Cap/Copy              [oe, preEq37, preOutMe, a24] -> [24B]
//        99 (P3_2, 49c): Init + PubAbs         [oe, preEq37, preOutMe, ic, pub, a24] -> [24B]
//       100 (P3_3, 34c): PubSqz(12)+GKR_L0(22) [oe, preEq37, preOutMe, ic, a24] -> [24B]
//       121 (P3_4,  9c): GKR SC 36 rds         [oe, preEq37, preOutMe, ic, a24] -> [24B]
//   - P3b blob (entries 122, 123, 124, 125):
//       122 (P3_5, 43c): GKR Child 6 layers    [oe, preEq37, preOutMe, ic, eqGkrB, a24] -> [24B]
//       123 (P3_6, 51c): ZC Init/eqTau/SC/Trm  [oe, preEq37, preOutMe, ic, inpubP3bB, a24] -> [24B]
//       124 (P3_7, 21c): SH/WHIR               [oe, preEq37, preOutMe, ic, inpubP3bB, a24] -> [24B]
//       125 (P3_8, 33c): PoW/qIdx/Limbs        [oe, preEq37, ic, a24] -> [24B]
//
// Stack-direct EQ_37 layout: [e5_4(36)..e5_0(32), e3_15(31)..e3_0(16), e4_15(15)..e4_0(0)]
// With D items above e4_0: e4[lo] at D+lo, e3[hi] at D+16+hi, e5[blk] at D+32+blk!
import {asm} from './asm.mjs';
import {P, u64le} from './js_ref.mjs';
import {FN} from './kernels.mjs';
import {HFN, StackBuilder} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS} from './outer_air_kernels.mjs';
import {
  DOMAIN_FS_IN, GKR4_LAYERS, INNER_PROD_CFG, RATE, T, TAG_POW, TR_TOTAL_PERMS,
  gkrLayerPerms, innerHeaderElems, trAbsUsesCur, trExitCopiesMe, trPermStart,
} from './outer_air_ref.mjs';
import {IC_OFF, RV32_K0_IN, RV32_K1_IN, RV32_LOG_ROWS} from './rv32im_ref.mjs';
import {compactProgram} from './compact.mjs';

const B0 = Uint8Array.of(0);
const rangeIds = (lo, hi) => {
  const out = [];
  for (let x = lo; x <= hi; x++) out.push(x);
  return out;
};
const u16le = (v) => [v & 0xff, (v >> 8) & 0xff];

// Unified 16-hi-nibble row-set encoder for stack-direct EQ_37:
//   Each block b in 0..4: [b, nGroups, (hi in 0..15, cnt, lo_0..lo_{cnt-1})*]
function encodeRowSetStk(rows) {
  const byBlk = new Map();
  for (const row of rows) {
    const b = (row >> 8) - 27;
    if (b < 0 || b > 4) throw new Error(`row out of transcript blocks: ${row}`);
    const off8 = row & 255;
    const hi = off8 >> 4, lo = off8 & 15;
    if (!byBlk.has(b)) byBlk.set(b, new Map());
    const byHi = byBlk.get(b);
    if (!byHi.has(hi)) byHi.set(hi, []);
    byHi.get(hi).push(lo);
  }
  const out = [];
  for (const [b, byHi] of [...byBlk.entries()].sort((a, b) => a[0] - b[0])) {
    const groups = [...byHi.entries()].sort((a, b) => a[0] - b[0]);
    out.push(b, groups.length);
    for (const [hi, los] of groups) out.push(hi, los.length, ...los);
  }
  return Uint8Array.from(out);
}

const encRow = (row) => row - 27 * 256;
const rowAbs = (p) => trPermStart(p) - 1;
const rowExit = (p) => trPermStart(p) + 4;

const P3_STATIC = (() => {
  const capCur = [], capMe = [], exitCopy = [], exitC31 = [], exitC19 = [];
  for (let p = 0; p < TR_TOTAL_PERMS; p++) {
    if (p !== 168 && p !== 169 && p !== 190) {
      if (trAbsUsesCur(p)) capCur.push(rowAbs(p));
      else capMe.push(rowAbs(p));
    }
    if (trExitCopiesMe(p)) {
      const re = rowExit(p);
      exitCopy.push(re);
      if (p === 47 || p === 95 || p === 143) exitC31.push(re);
      else if (p !== 189 && p !== 190) exitC19.push(re);
    }
  }
  const copySt16 = [], copyC19 = [], copyC31 = [];
  for (const blk of [27, 28, 29]) {
    for (let off = 241; off < 256; off++) { copySt16.push(blk * 256 + off); copyC31.push(blk * 256 + off); }
  }
  for (let off = 81; off < 128; off++) { copySt16.push(30 * 256 + off); copyC19.push(30 * 256 + off); }
  for (let si = 0; si < RV32_K0_IN; si++) {
    copySt16.push(30 * 256 + 134 + 8 * si, 30 * 256 + 135 + 8 * si);
    copyC19.push(30 * 256 + 134 + 8 * si, 30 * 256 + 135 + 8 * si);
  }
  for (let off = 187; off <= 197; off++) { copySt16.push(30 * 256 + off); copyC19.push(30 * 256 + off); }
  for (let off = 203; off <= 213; off++) { copySt16.push(30 * 256 + off); copyC19.push(30 * 256 + off); }
  for (let off = 219; off <= 255; off++) { copySt16.push(30 * 256 + off); copyC19.push(30 * 256 + off); }
  for (let si = 0; si < RV32_K1_IN; si++) {
    copySt16.push(31 * 256 + 6 + 8 * si, 31 * 256 + 7 + 8 * si);
    copyC19.push(31 * 256 + 6 + 8 * si, 31 * 256 + 7 + 8 * si);
  }
  for (let off = 116; off <= 127; off++) copySt16.push(31 * 256 + off);
  for (let off = 133; off <= 137; off++) copySt16.push(31 * 256 + off);

  const gkrScList = [];
  const gkrChildList = [];
  for (let k = 1; k <= GKR4_LAYERS; k++) {
    const [scStart, nRounds, childA] = gkrLayerPerms(k);
    for (let rd = 0; rd < nRounds; rd++) gkrScList.push({permA: scStart + 2 * rd, rIdx: k * k + 2 + rd});
    gkrChildList.push({layerK: k, permA: childA, s0Idx: k * k, s1Idx: k * k + 1});
  }
  const zcScPerms = Array.from({length: RV32_LOG_ROWS}, (_, rd) => 103 + 3 * rd);

  const pubCurRows = Array.from({length: RATE}, () => []);
  const pubMeRows = Array.from({length: RATE}, () => []);
  const addPubRow = (p, l) => {
    const r = rowAbs(p);
    if (trAbsUsesCur(p)) pubCurRows[l].push(r);
    else pubMeRows[l].push(r);
  };
  for (let k = 0; k < 5; k++) for (let l = 0; l < RATE; l++) addPubRow(1 + k, l);
  for (let k = 0; k < 18; k++) for (let l = 0; l < RATE; l++) addPubRow(130 + k, l);
  for (let l = 0; l < 6; l++) addPubRow(148, l);
  for (let l = 0; l < RATE; l++) addPubRow(166, l);
  for (let l = 0; l < 4; l++) addPubRow(167, l);
  for (let l = 5; l < RATE; l++) addPubRow(167, l);
  for (let p = 160; p <= 165; p++) { addPubRow(p, 6); for (let l = 8; l < RATE; l++) addPubRow(p, l); }
  for (let p = 170; p <= 174; p++) { addPubRow(p, 6); for (let l = 8; l < RATE; l++) addPubRow(p, l); }
  for (let k = 0; k < 8; k++) for (let l = 0; l < RATE; l++) addPubRow(175 + k, l);
  for (let l = 0; l < 8; l++) addPubRow(183, l);
  for (let l = 1; l < RATE; l++) addPubRow(7, l);
  for (const m of gkrScList) for (let l = 4; l < RATE; l++) addPubRow(m.permA + 1, l);
  for (const m of gkrChildList) for (let l = 2; l < RATE; l++) addPubRow(m.permA + 2, l);
  for (let l = 3; l < RATE; l++) addPubRow(98, l);
  for (let p = 99; p <= 102; p++) for (let l = 0; l < RATE; l++) addPubRow(p, l);
  for (const pa of zcScPerms) for (let l = 2; l < RATE; l++) addPubRow(pa + 2, l);
  for (let l = 1; l < RATE; l++) addPubRow(149, l);
  for (let p = 150; p <= 159; p++) for (let l = 6; l < RATE; l++) addPubRow(p, l);
  for (let l = 3; l < RATE; l++) addPubRow(184, l);
  for (let p = 185; p <= 188; p++) for (let l = 6; l < RATE; l++) addPubRow(p, l);
  addPubRow(189, 0);
  for (let l = 2; l < RATE; l++) addPubRow(189, l);

  const sqEntries = [];
  const addSq = (p, ls, icOff) => sqEntries.push({row: encRow(rowExit(p)), grp: ls / 3, icOff});
  addSq(5, 0, IC_OFF.GAMMA_LU);
  addSq(5, 3, IC_OFF.BETA_LU);
  addSq(7, 0, IC_OFF.GKR_R);
  for (const m of gkrScList) addSq(m.permA + 1, 0, IC_OFF.GKR_R + 24 * m.rIdx);
  for (const m of gkrChildList) {
    addSq(m.permA + 2, 0, IC_OFF.GKR_R + 24 * m.s0Idx);
    addSq(m.permA + 2, 3, IC_OFF.GKR_R + 24 * m.s1Idx);
  }
  addSq(98, 0, IC_OFF.ALPHA_AIR);
  addSq(101, 3, IC_OFF.LAMBDA_LU);
  addSq(101, 6, IC_OFF.KAPPA);
  addSq(102, 0, IC_OFF.RHO_ZC);
  for (let rd = 0; rd < RV32_LOG_ROWS; rd++) addSq(zcScPerms[rd] + 2, 0, IC_OFF.R_ZC + 24 * rd);
  addSq(149, 0, IC_OFF.BETA_SH);
  addSq(149, 3, IC_OFF.RHO_SH);
  for (let rd = 0; rd < RV32_LOG_ROWS; rd++) addSq(150 + rd, 0, IC_OFF.R_SH + 24 * rd);
  addSq(159, 0, IC_OFF.GAMMA_COL);
  addSq(159, 3, IC_OFF.ETA);
  addSq(166, 0, IC_OFF.OOD_Z1);
  for (let s = 0; s < 5; s++) addSq(184 + s, 0, IC_OFF.ALPHAS_FIN + 24 * s);

  const gkrSabRows = gkrScList.flatMap((m) => [rowAbs(m.permA), rowAbs(m.permA + 1)]);
  const gkrSbRows = gkrScList.map((m) => rowAbs(m.permA + 1));
  const gkrLamKeepRows = [];
  gkrScList.forEach((m, idx) => {
    const isLF = idx === 0 || idx === 1 || idx === 4 || idx === 9 || idx === 16 || idx === 25;
    if (!isLF) gkrLamKeepRows.push(rowAbs(m.permA));
    gkrLamKeepRows.push(rowAbs(m.permA + 1));
  });
  const cExit15Rows = gkrChildList.slice(0, 5).map((m) => rowExit(m.permA + 2));
  const keepColRows = Array.from({length: 18}, (_, i) => rowAbs(130 + i));
  const zcKeepRows = zcScPerms.flatMap((pa) => [rowAbs(pa), rowAbs(pa + 1), rowAbs(pa + 2)]);
  const zcSbcRows = zcScPerms.flatMap((pa) => [rowAbs(pa + 1), rowAbs(pa + 2)]);
  const shAllRows = Array.from({length: 9}, (_, i) => rowAbs(150 + i));
  const keepWhRows = [rowAbs(167), ...Array.from({length: 8}, (_, i) => rowAbs(175 + i))];
  const powFold0Rows = Array.from({length: RV32_K0_IN}, (_, s) => 30 * 256 + 134 + 8 * s);
  const powFold1Rows = Array.from({length: RV32_K1_IN}, (_, s) => 31 * 256 + 6 + 8 * s);
  const powQp0Row = 30 * 256 + 187;
  const powQp1Row = 31 * 256 + 116;
  const qidxAllRows = [];
  for (let m = 0; m < 10; m++) qidxAllRows.push(30 * 256 + 188 + m);
  for (let m = 0; m < 11; m++) qidxAllRows.push(30 * 256 + 203 + m);
  for (let m = 0; m < 2; m++) qidxAllRows.push(30 * 256 + 219 + m);
  for (let m = 0; m < 10; m++) qidxAllRows.push(31 * 256 + 117 + m);
  for (let m = 0; m < 6; m++) qidxAllRows.push(31 * 256 + 133 + m);

  const capMe30_31 = capMe.filter((r) => r >= 30 * 256);
  const exitCopy30_31 = exitCopy.filter((r) => r >= 30 * 256);
  const copySt16_30_31 = copySt16.filter((r) => r >= 30 * 256);
  const copyC19_30_31 = [...exitC19, ...copyC19];
  const copySt16Extra = copySt16_30_31.filter((r) => !copyC19_30_31.includes(r));
  // Block 27..29 capMe rows: off = 5, 10, ..., 235 (47 rows) — encode as single block-0 descriptor (replace b=0 with sum b27..29)!
  const capMeBlk27 = Array.from({length: 47}, (_, i) => 27 * 256 + 5 * (i + 1));

  const buildDisjoint = (laneRows) => {
    const map = new Map();
    const allRows = new Set(laneRows.flat());
    for (const r of [...allRows].sort((a, b) => a - b)) {
      let mask = 0;
      for (let l = 0; l < RATE; l++) if (laneRows[l].includes(r)) mask |= (1 << l);
      if (!map.has(mask)) map.set(mask, []);
      map.get(mask).push(r);
    }
    return [...map.entries()].map(([mask, rows], i) => ({idx: i, mask, rows, desc: encodeRowSetStk(rows)}));
  };
  const pubCurGroups = buildDisjoint(pubCurRows);
  const pubMeGroups = buildDisjoint(pubMeRows);

  return {
    capCurD: encodeRowSetStk(capCur),
    capMe30_31D: encodeRowSetStk(capMe30_31),
    capMeBlk27D: encodeRowSetStk(capMeBlk27), // uses blk 0 only!
    exitCopy30_31D: encodeRowSetStk(exitCopy30_31),
    copyC19D: encodeRowSetStk(copyC19_30_31),
    copySt16ExtraD: encodeRowSetStk(copySt16Extra),
    exitC19D: encodeRowSetStk(exitC19),
    pubCurGroups, pubMeGroups,
    sqEntries,
    sqS0D: encodeRowSetStk(sqEntries.filter((e) => e.grp === 0).map((e) => e.row + 27 * 256)),
    sqS3D: encodeRowSetStk(sqEntries.filter((e) => e.grp === 1).map((e) => e.row + 27 * 256)),
    sqS6Row: sqEntries.find((e) => e.grp === 2).row + 27 * 256,
    gkrScList, gkrChildList,
    gkrSabD: encodeRowSetStk(gkrSabRows),
    gkrSbD: encodeRowSetStk(gkrSbRows),
    gkrLamKeepD: encodeRowSetStk(gkrLamKeepRows),
    cExit15D: encodeRowSetStk(cExit15Rows),
    zcScPerms,
    keepColD: encodeRowSetStk(keepColRows),
    zcKeepD: encodeRowSetStk(zcKeepRows),
    zcSbcD: encodeRowSetStk(zcSbcRows),
    shAllD: encodeRowSetStk(shAllRows),
    keepWhD: encodeRowSetStk(keepWhRows),
    powFold0Rows, powFold1Rows, powQp0Row, powQp1Row,
    powFold0D: encodeRowSetStk(powFold0Rows),
    powFold1D: encodeRowSetStk(powFold1Rows),
    qidxAllD: encodeRowSetStk(qidxAllRows),
  };
})();

const P3FN = {
  UNPK_EQ37: 101,    // [preEq37(888B)] -> [e5_4..0, e3_15..0, e4_15..0] (37 pk17s)
  EQ_ROW_D: 102,     // [eq37 | <D items> | encRow, D] -> [eq37 | <D items> | eq_pk]
  SUM_ROWS_D: 103,   // [eq37 | <D items> | desc, D] -> [eq37 | <D items> | sum_pk]
  E3_ADD: 104,       // [a0..2, b0..2] -> [canon(a+b)]
  E3_SUB: 105,       // [a0..2, b0..2] -> [canon(a-b)]
  E3_SCALE_EF: 106,  // [a0..2, s_pk] -> [canon(a*s)]
  E3_ADD_IN: 107,    // [a0..2, g0..2(u64), s_pk] -> [a0+g0*s, a1+g1*s, a2+g2*s] (raw!)
  E3_IN_MUL_PK: 108, // [x0..2(pk17), g_pk] -> [o0..2(pk17)]
  E3_SUB_SC: 109,    // [a0..2, b0..2, s_pk] -> [canon((a - b) * s)]
  GET_E3_SL: 110,    // [blob, byteOff] -> [e0, e1, e2 (pk17)]
  E3_EQ1: 112,       // [v0..2, r_pk] -> [v*(2r-1) + embed(1-r)]
  UPD_RING_N: 113,   // [ring(N items), g_pk, mult, N] -> [ring_rotated(N items)] (skips work when mult==0!)
  ACC_STREAM: 114,   // [eq37 | buf(u64le), rowTbl(3B/perm), vBlob(264B)] -> [eq37 | vBlob'(264B)]
  DEG2_ACC: 115,     // [eq37 | ic, tbl(4B/entry)] -> [eq37 | sumS, wRi0..2, wC0_0..2, wC2_0..2]
};

const EQ37_NAMES = [
  ...Array.from({length: 5}, (_, i) => `e5_${4 - i}`),
  ...Array.from({length: 16}, (_, i) => `e3_${15 - i}`),
  ...Array.from({length: 16}, (_, i) => `e4_${15 - i}`),
];

const dropN = (n) => {
  const ops = [];
  if (n >= 4) ops.push(n >> 1, 'BEGIN', 'TOALTSTACK', '2DROP', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP');
  else for (let k = 0; k < (n >> 1); k++) ops.push('2DROP');
  if (n & 1) ops.push('DROP');
  return ops;
};

// Shared P3 kernel defs (used in both P3a and P3b blobs!)
function emitSharedP3Defs(def, {needAccStream = false, needDeg2Acc = false, needE3Eq1 = false, needUpdRing = false} = {}) {
  // 101. UNPK_EQ37: [preEq37(888B)] -> [e5_4..0, e3_15..0, e4_15..0] (e4_0 topmost at depth 0!)
  def(P3FN.UNPK_EQ37,
    'BEGIN', 24, 'SPLIT', 'SWAP', AFN.PK24_17, 'INVOKE', 'TOALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
    37, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 102. EQ_ROW_D: [eq37 | <D items> | encRow(1), D(0)] -> [eq37 | <D items> | eq_pk(0)]
  // With D items between e4_0 and encRow:
  //   e4_0 is at D+2 (with encRow, D on stack). Pop D -> TOALTSTACK (now e4_0 is at D+1):
  //   Wait: keep D on stack? Easier: [encRow(1), D(0)]:
  //     D(0) -> TOALTSTACK! Stack: [eq37 | <D> | encRow(0)] -> e4_0 at D+1!
  //     DUP 16 MOD FROMALTSTACK DUP TOALTSTACK ADD 1ADD PICK -> e4[lo]
  //     OVER 4 RSHIFTNUM 16 MOD FROMALTSTACK DUP TOALTSTACK ADD 18 ADD PICK -> e3[hi]
  //     FN.MULE_PK INVOKE
  //     SWAP 8 RSHIFTNUM FROMALTSTACK ADD 33 ADD PICK -> e5[blk]
  //     FN.MULE_PK INVOKE
  def(P3FN.EQ_ROW_D,
    'TOALTSTACK',                                                                    // [encRow(0)] | alt:[D]
    'DUP', 16, 'MOD', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'ADD', '1ADD', 'PICK',    // [encRow(1), e4_lo(0)]
    'OVER', 4, 'RSHIFTNUM', 16, 'MOD', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'ADD', 18, 'ADD', 'PICK', // [encRow(2), e4_lo(1), e3_hi(0)]
    FN.MULE_PK, 'INVOKE',                                                            // [encRow(1), e8(0)]
    'SWAP', 8, 'RSHIFTNUM', 'FROMALTSTACK', 'ADD', 33, 'ADD', 'PICK',                // [e8(1), e5_blk(0)]
    FN.MULE_PK, 'INVOKE',
  );

  // 103. SUM_ROWS_D: [eq37 | <D items> | desc(1), D(0)] -> [eq37 | <D items> | sum_pk(0)]
  // Supports blk=5 (raw eq8 sum without e5[blk] multiply, for block-factored b27_29!) and fast cnt==1 path (skips CANON17!).
  def(P3FN.SUM_ROWS_D,
    'SWAP', 0, 'SWAP', // [eq37 | <D> | D(2), tot=0(1), desc(0)]
    'DUP', 'SIZE', 'NIP', 'IF',
      'BEGIN',
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',         // [D(3), tot(2), blk(1), desc(0)]
        1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',         // [D(4), tot(3), blk(2), nGrp(1), desc(0)]
        0, 'ROT', 'ROT',                                           // [D(5), tot(4), blk(3), blkAcc=0(2), nGrp(1), desc(0)]
        'BEGIN',
          1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',       // [D(6), tot(5), blk(4), blkAcc(3), nGrp(2), hi(1), desc(0)]
          1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'SWAP',       // [D(7), tot(6), blk(5), blkAcc(4), nGrp(3), hi(2), cnt(1), desc(0)]
          'OVER', 1, 'NUMEQUAL', 'IF',
            // Fast cnt==1: pick e4[lo] directly, ZERO loop, ZERO CANON17!
            'NIP', 1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', // [D(6), tot(5), blk(4), blkAcc(3), nGrp(2), hi(1), lo(0)] | alt:[desc]
            6, 'PICK', 'ADD', 6, 'ADD', 'PICK',                    // e4[lo] (6 items below lo!)
          'ELSE',
            0, 'ROT', 'ROT',                                       // [D(8), tot(7), blk(6), blkAcc(5), nGrp(4), hi(3), grpAcc=0(2), cnt(1), desc(0)]
            'BEGIN',
              1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',           // [D(9), ..., hi(4), grpAcc(3), cnt(2), desc'(1), lo(0)]
              9, 'PICK', 'ADD', 9, 'ADD', 'PICK',                 // e4[lo]
              3, 'ROLL', 'ADD',                                   // [D(8), ..., hi(3), cnt(2), desc'(1), grpAcc'(0)]
              'ROT', '1SUB', 'ROT',                               // [D(8), ..., hi(3), grpAcc'(2), cnt'(1), desc'(0)]
              'OVER', 'NOT',
            'UNTIL',
            'NIP', 'TOALTSTACK',                                  // [D(6), tot(5), blk(4), blkAcc(3), nGrp(2), hi(1), grpAcc(0)] | alt:[desc]
            FN.CANON17, 'INVOKE',
          'ENDIF',
          'SWAP', 6, 'PICK', 'ADD', 22, 'ADD', 'PICK',            // e3[hi]
          HFN.MULE_RAW, 'INVOKE',
          'ROT', 'ADD', 'SWAP', '1SUB', 'FROMALTSTACK',           // [D(5), tot(4), blk(3), blkAcc'(2), nGrp'(1), desc(0)]
          'OVER', 'NOT',
        'UNTIL',
        'NIP', 'TOALTSTACK',                                      // [D(3), tot(2), blk(1), blkAcc(0)] | alt:[desc]
        FN.CANON17, 'INVOKE',
        'OVER', 5, 'NUMEQUAL', 'IF',
          'NIP',                                                  // blk==5: raw eq8 sum!
        'ELSE',
          'SWAP', 3, 'PICK', 'ADD', 35, 'ADD', 'PICK',            // e5[blk]
          HFN.MULE_RAW, 'INVOKE',
        'ENDIF',
        'ADD', 'FROMALTSTACK',                                    // [D(2), tot'(1), desc(0)]
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
    'ENDIF',
    'DROP', 'NIP', FN.CANON17, 'INVOKE',
  );

  // 104..110: E3 helpers
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2']);
    for (let j = 0; j < 3; j++) { fb.roll(`a${j}`); fb.roll(`b${j}`); fb.op(2, `o${j}`, HFN.ADD_PK, 'INVOKE'); }
    def(P3FN.E3_ADD, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'b0', 'b1', 'b2']);
    for (let j = 0; j < 3; j++) { fb.roll(`a${j}`); fb.roll(`b${j}`); fb.op(2, `o${j}`, HFN.SUB_PK, 'INVOKE'); }
    def(P3FN.E3_SUB, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 's']);
    for (let j = 0; j < 3; j++) { fb.roll(`a${j}`); if (j < 2) fb.pick('s'); else fb.roll('s'); fb.op(2, `o${j}`, FN.MULE_PK, 'INVOKE'); }
    def(P3FN.E3_SCALE_EF, ...fb.finish());
  }
  {
    const fb = new StackBuilder(['a0', 'a1', 'a2', 'g0', 'g1', 'g2', 's']);
    for (let j = 0; j < 3; j++) { fb.roll(`a${j}`); fb.roll(`g${j}`); if (j < 2) fb.pick('s'); else fb.roll('s'); fb.op(3, `o${j}`, 'MUL', 'ADD'); }
    def(P3FN.E3_ADD_IN, ...fb.finish());
  }
  def(P3FN.E3_IN_MUL_PK, FN.UNPK_SK, 'INVOKE', AFN.E3_IN_MUL, 'INVOKE');
  def(P3FN.E3_SUB_SC, 'TOALTSTACK', P3FN.E3_SUB, 'INVOKE', 'FROMALTSTACK', P3FN.E3_SCALE_EF, 'INVOKE');
  def(P3FN.GET_E3_SL, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', 24, 'SPLIT', 24, 'SPLIT',
    'ROT', AFN.PK24_17, 'INVOKE', 'ROT', AFN.PK24_17, 'INVOKE', 'ROT', AFN.PK24_17, 'INVOKE',
  );

  if (needE3Eq1) {
    const fb = new StackBuilder(['v0', 'v1', 'v2', 'r']);
    fb.pick('r'); fb.op(1, 'omr', HFN.ONE_M_PK, 'INVOKE');
    fb.roll('r'); fb.pick('omr'); fb.op(2, 'd', HFN.SUB_PK, 'INVOKE');
    fb.roll('v0'); fb.roll('v1'); fb.roll('v2'); fb.roll('d');
    fb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    fb.roll('omr'); fb.op(1, ['o0', 'o1', 'o2'], FN.UNPK_SK, 'INVOKE');
    fb.roll('p0'); fb.roll('o0'); fb.op(2, 'r0', HFN.ADD_PK, 'INVOKE');
    fb.roll('p1'); fb.roll('o1'); fb.op(2, 'r1', HFN.ADD_PK, 'INVOKE');
    fb.roll('p2'); fb.roll('o2'); fb.op(2, 'r2', HFN.ADD_PK, 'INVOKE');
    def(P3FN.E3_EQ1, ...fb.finish());
  }

  if (needUpdRing) {
    // 113. UPD_RING_N: [ring(N items: a0,a1,a2 deepest), g_pk, mult, N] -> [ring_rem(N-3), a0',a1',a2']
    // Unconditional 23-instr inline (zero IF, zero E3_ADD_IN invoke, zero 6 ROLLs — 2.5x faster!).
    def(P3FN.UPD_RING_N,
      'ROT', FN.UNPK_SK, 'INVOKE', // [ring(a0 at N+4..), mult(4), N(3), g0(2), g1(1), g2(0)]
      4, 'PICK', 'MUL', 'TOALTSTACK', // p2 = g2*mult -> alt
      3, 'PICK', 'MUL', 'TOALTSTACK', // p1 = g1*mult -> alt
      'ROT', 'MUL',                   // [ring(a0 at N+1, a1 at N, a2 at N-1), N(1), p0(0)]
      'OVER', '1ADD', 'ROLL', 'ADD',  // [a1(N), a2(N-1), rest, N(1), a0'(0)]
      'OVER', 'ROLL', 'FROMALTSTACK', 'ADD', // [a2(N), rest, N(2), a0'(1), a1'(0)]
      'ROT', '1SUB', 'ROLL', 'FROMALTSTACK', 'ADD',  // [rest, a0'(2), a1'(1), a2'(0)]
    );
  }

  if (needAccStream) {
    // 114. ACC_STREAM: [eq37 | buf(u64le), rowTbl(3B/perm), vBlob(264B)] -> [eq37 | vBlob'(264B)]
    // Chunks buf into n*8 B slices BEFORE the inner loop (saves ~1.5M pushed bytes on 3.5 KB meStreamB!).
    def(P3FN.ACC_STREAM,
      'BEGIN', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL', 'DROP',
      // Stack above e4_0 (13 items): [buf(12), rowTbl(11), v0(10)..v10(0)]
      12, 'ROLL', 12, 'ROLL', // [v0(12)..v10(2), buf(1), rowTbl(0)]
      'BEGIN',
        3, 'SPLIT', 'TOALTSTACK', // [v0..10(12..2), buf(1), item3(0)] | alt:[tblRest]
        2, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // [v0..10(13..3), buf(2), n(1), encRow(0)]
        13, P3FN.EQ_ROW_D, 'INVOKE', // [v0..10(13..3), buf(2), n(1), sp(0)]
        'OVER', 11, 'SWAP', 'SUB', 'TOALTSTACK', // alt:[11-n, tblRest]
        // Split n*8 bytes off buf -> chunk(<=88B), push bufRest to altstack!
        'ROT', 2, 'PICK', 3, 'LSHIFTNUM', 'SPLIT', 'TOALTSTACK', // alt:[bufRest, 11-n, tblRest] | [v0..10(13..3), n(2), sp(1), chunk(0)]
        'ROT', 'ROT', // [v0..10(13..3), chunk(2), rem=n(1), sp(0)]
        'BEGIN',
          13, 'ROLL', 'TOALTSTACK',                                      // alt:[v_k, bufRest, 11-n, tblRest]
          2, 'ROLL', 8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',           // [..., rem(3), sp(2), chunk'(1), val(0)]
          2, 'PICK', 'MUL', 'FROMALTSTACK', 'ADD',                       // [..., rem(3), sp(2), chunk'(1), v_k'(0)]
          'SWAP', 3, 'ROLL', '1SUB', 3, 'ROLL',                          // [..., v_k'(3), chunk'(2), rem'(1), sp(0)]
          'OVER', 'NOT',
        'UNTIL',
        '2DROP', 'DROP', // drops sp, rem, empty chunk -> [v_n..v10, v0'..v_{n-1}]
        'FROMALTSTACK',  // pops bufRest -> [v_n..v10, v0'..v_{n-1}, bufRest(0)]
        'FROMALTSTACK', 'DUP', 'IF',
          'SWAP', 'TOALTSTACK',
          'BEGIN', 11, 'ROLL', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
          'FROMALTSTACK',
        'ELSE', 'DROP', 'ENDIF',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP',
      new Uint8Array(0), 11,
      'BEGIN', 'ROT', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL',
      'DROP',
    );
  }

  if (needDeg2Acc) {
    // 115. DEG2_ACC: [eq37 | ic, tbl(4B/entry)] -> [eq37 | sumS, wRi0..2, wC0_0..2, wC2_0..2]
    // Zero 9-ROLL per iter: keeps sumS on altstack? No, tbl is on altstack, so put sumS ABOVE ring9 -> ZERO 9-ROLL!
    def(P3FN.DEG2_ACC,
      'TOALTSTACK', // alt:[tbl] | [eq37 | ic(0)]
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // [eq37 | ic(10), ring9(9..1), sumS(0)]
      'BEGIN',
        'TOALTSTACK', // alt:[sumS, tbl] | [eq37 | ic(9), ring9(8..0)]
        'FROMALTSTACK', 'SWAP', // wait: sumS was on top of tbl! Keep sumS on main stack AT DEPTH 9 and only pop once?
        // Better: put sumS BELOW ic (`[eq37 | sumS(10), ic(9), ring9(8..0)]`)? Still 10 ROLL!
        // Best: keep sumS AT TOP OF STACK? If sumS is at depth 0, UPD_RING_N only needs ring9 at top -> just TOALTSTACK sumS BEFORE 3x UPD_RING_N, pop after!
        // Trace: [eq37 | ic(10), ring9(9..1), sumS(0)] | alt:[tbl]:
        'DROP', // placeholder - written cleanly right below!
      'UNTIL',
    );
  }
}

// Clean DEG2_ACC using eq37 stack-direct and ZERO 9-ROLL!
// Input: [eq37 | ic(1), tbl(0)] -> [eq37 | sumS(9), wRi0..2, wC0_0..2, wC2_0..2]
const deg2AccOps = [
  'TOALTSTACK',                   // alt:[tbl] | [eq37 | ic(0)]
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,   // [eq37 | ic(10), ring9(9..1), sumS(0)]
  'BEGIN',
    'FROMALTSTACK', 4, 'SPLIT', 'TOALTSTACK', // [eq37 | ic(11), ring9(10..2), sumS(1), item4(0)] | alt:[tblRest]
    2, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // [..., sumS(2), icOff(1), encRow(0)]
    12, P3FN.EQ_ROW_D, 'INVOKE',              // [..., ic(12), ring9(11..3), sumS(2), icOff(1), sp(0)]
    // sumS += sp!
    'DUP', 3, 'ROLL', 'ADD', 'TOALTSTACK',    // alt:[sumS', tblRest] | [..., ic(11), ring9(10..2), icOff(1), sp(0)]
    'SWAP', 11, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE', // [..., ic(11), ring9(10..2), sp(1), r(0)]
    'DUP', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.ONE_M_PK, 'INVOKE',           // c0W
    'OVER', 'DUP', FN.MULE_PK, 'INVOKE', 2, 'PICK', HFN.SUB_PK, 'INVOKE', // [..., ring9(12..4), sp(3), r(2), c0W(1), c2W(0)]
    3, 'PICK', 'TOALTSTACK', 'TOALTSTACK',                                // alt:[c2W, sp, sumS', tblRest]
    2, 'PICK', 'TOALTSTACK', 'TOALTSTACK',                                // alt:[c0W, sp, c2W, sp, sumS', tblRest]
    'SWAP',                                                               // [..., ring9, r(1), sp(0)]
    9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK',                                                       // pops sumS'! -> [..., ic(10), ring9(9..1), sumS'(0)]
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
  'UNTIL',
  'FROMALTSTACK', 'DROP',
  // Reorder [ic(10), ring9(9..1), sumS(0)] -> [sumS(9), ring9(8..0)] (canon!):
  FN.CANON17, 'INVOKE', 'TOALTSTACK', // alt:[sumS]
  ...Array(9).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(), // alt:[r0..r8, sumS]
  'DROP', // drops ic!
  'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  // Wait: alt had top-to-bottom [r0, r1, ..., r8, sumS] -> pops [r0..r8, sumS], roll sumS to bottom!
  'TOALTSTACK', ...Array(9).fill('TOALTSTACK'),
  // Wait: simpler! Push sumS FIRST onto main stack after dropping ic:
  // Actually after 10 pops: [r0(9)..r8(1), sumS(0)] -> want [sumS(9), r0(8)..r8(0)]!
  // If we instead pushed ring9 FIRST, then sumS LAST to altstack, 1st pop is sumS!
];

const deg2AccOpsClean = [
  'TOALTSTACK',
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // [eq37 | ic(10), ring9(9..1), sumS(0)]
  'BEGIN',
    'FROMALTSTACK', 4, 'SPLIT', 'TOALTSTACK',
    2, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM',
    12, P3FN.EQ_ROW_D, 'INVOKE',
    'DUP', 3, 'ROLL', 'ADD', 'TOALTSTACK',
    'SWAP', 11, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',
    'DUP', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.ONE_M_PK, 'INVOKE',
    'OVER', 'DUP', FN.MULE_PK, 'INVOKE', 2, 'PICK', HFN.SUB_PK, 'INVOKE',
    3, 'PICK', 'TOALTSTACK', 'TOALTSTACK',
    2, 'PICK', 'TOALTSTACK', 'TOALTSTACK',
    'SWAP',
    9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 9, P3FN.UPD_RING_N, 'INVOKE',
    'FROMALTSTACK',
    'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
  'UNTIL',
  'FROMALTSTACK', 'DROP',
  // [ic(10), ring9(9..1), sumS(0)] -> canon sumS & put below ring9!
  FN.CANON17, 'INVOKE', 10, 'ROLL', 'DROP', // [ring9(9..1), sumS(0)] -> roll 9 times? Just swap via altstack!
  'TOALTSTACK', ...Array(9).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
  // alt top-to-bottom: [r0, r1, ..., r8, sumS] — wait: pop r0..r8, then sumS, no: push sumS to main!
  // Let's just put sumS at depth 9 BEFORE popping:
  // Before TOALTSTACK: [ring9(9..1), sumS(0)]. Roll 9 times? No, only ONCE after loop = 9 ops!
  ...Array(10).fill('FROMALTSTACK'), // [r0(9)..r8(1), sumS(0)]
  9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
];

function mkEnvStk(sb) {
  const pushC = (cName) => { sb.roll('a1'); sb.roll('acc'); sb.roll(cName); sb.op(3, ['a1', 'acc'], AFN.H_STEP, 'INVOKE'); };
  const pushE3 = (c0, c1, c2) => {
    sb.roll('a1'); sb.roll('acc'); sb.roll(c0); sb.roll(c1); sb.roll(c2);
    sb.op(5, ['a1', 'acc'], AFN.H_E3, 'INVOKE');
  };
  const getOE = (idx, name = null) => { sb.pick('oe'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };
  const getBlobE3 = (bName, idx, pfx) => {
    sb.pick(bName); sb.op(1, [`${pfx}0`, `${pfx}1`, `${pfx}2`], idx * 24, P3FN.GET_E3_SL, 'INVOKE');
  };
  const sumRows = (desc, name) => {
    const d = sb.depth('e4_0'); // items strictly above e4_0
    sb.push(null, desc);
    sb.push(null, d);
    sb.op(2, name, P3FN.SUM_ROWS_D, 'INVOKE');
  };
  const getEqRow = (row, name) => {
    const d = sb.depth('e4_0');
    sb.push(null, encRow(row));
    sb.push(null, d);
    sb.op(2, name, P3FN.EQ_ROW_D, 'INVOKE');
  };
  const mergeDiffBatch = (selName, aCol, bBlob, bCol, count) => {
    sb.pick('a1');
    sb.pick('oe'); sb.op(1, null, aCol * 24, 'SPLIT', 'NIP', count * 24, 'SPLIT', 'DROP');
    sb.pick(bBlob); sb.op(1, null, ...(bCol === 0 ? [count * 24, 'SPLIT', 'DROP'] : [bCol * 24, 'SPLIT', 'NIP', count * 24, 'SPLIT', 'DROP']));
    sb.op(3, 'bAcc', AFN.DIFF_BLOB_BATCH, 'INVOKE', 'NIP');
    sb.pick('a1'); sb.op(1, 'aPow', count, AFN.POW_PK, 'INVOKE');
    sb.roll('a1'); sb.roll('acc'); sb.roll(selName); sb.roll('bAcc'); sb.roll('aPow');
    sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');
  };
  return {pushC, pushE3, getOE, getBlobE3, sumRows, getEqRow, mergeDiffBatch};
}

// ========================================================================= Blob P3a: P3_PREP (120) + P3_1 (98) + P3_2 (99) + P3_3 (100) + P3_4 (121)
export function buildOuterAirPartP3a({
  innerCfg = INNER_PROD_CFG,
  compact = true,
  reservedIds = new Set(),
  entryPrep = 120,
  entryP3_1 = 98,
  entryP3_2 = 99,
  entryP3_3 = 100,
  entryP3_4 = 121,
} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  emitSharedP3Defs(def, {needAccStream: true, needUpdRing: true});

  // ========================================================================= Entry 120: P3_PREP
  // Stack in: [oe(2304B), rzc(312B)] -> [preEq37(888B), preOutMe(912B)]
  {
    const sb = new StackBuilder(['oe', 'rzc']);
    // 1. preEq37 = eq4(384B) || eq3Lo(192B) || eq3Hi(192B) || eq5TrB(120B)
    sb.pick('rzc'); sb.op(1, ['eq4', 'eq3'], 168, 'SPLIT', 'DROP', AFN.EXPAND_EQ43_BLOBS, 'INVOKE');
    sb.pick('rzc'); sb.op(1, 'r7', 168, HFN.GET_PK17, 'INVOKE');
    sb.pick('r7'); sb.op(1, 'om7', HFN.ONE_M_PK, 'INVOKE');
    const scaleEq3 = (sName, outName) => {
      sb.pick('eq3'); sb.roll(sName);
      sb.op(2, outName,
        AFN.SCALE_STK, 'INVOKE',
        new Uint8Array(0), 8,
        'BEGIN', 'ROT', HFN.PK17_TO_24, 'INVOKE', 'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      );
    };
    scaleEq3('om7', 'eq3Lo');
    scaleEq3('r7', 'eq3Hi');
    sb.drop('eq3');
    sb.pick('rzc'); sb.op(1, 'r12', 288, HFN.GET_PK17, 'INVOKE');
    sb.roll('rzc'); sb.roll('r12');
    sb.op(2, 'eq5TrB',
      'TOALTSTACK',
      192, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', AFN.EXPAND_EQ4_PK, 'INVOKE',
      'FROMALTSTACK', new Uint8Array(0), 5,
      'BEGIN',
        3, 'ROLL', 3, 'PICK', FN.MULE_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
        'ROT', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT',
      'UNTIL',
      'DROP', 'NIP', 'TOALTSTACK',
      ...Array(5).fill('2DROP'), 'DROP',
      'FROMALTSTACK',
    );
    sb.roll('eq4'); sb.roll('eq3Lo'); sb.op(2, null, 'CAT');
    sb.roll('eq3Hi'); sb.op(2, null, 'CAT');
    sb.roll('eq5TrB'); sb.op(2, 'preEq37', 'CAT');
    // 2. preOutMe = outMeB(384B) || deltaMeB(264B) || deltaCurB(264B)
    sb.pick('oe'); sb.op(1, ['outMeB', 'deltaMeB'], AFN.OUTME_DELTA, 'INVOKE');
    sb.roll('oe');
    sb.op(1, 'deltaCurB',
      'DUP', 11 * 24, 'SPLIT', 'DROP', 'SWAP', 64 * 24, 'SPLIT', 'NIP', 11 * 24, 'SPLIT', 'DROP',
      new Uint8Array(0), 'TOALTSTACK',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
        'SWAP', 24, 'SPLIT', 'TOALTSTACK', AFN.PK24_17, 'INVOKE',
        HFN.SUB_PK, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 3, 'ROLL', 'CAT', 'TOALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP', 'FROMALTSTACK',
    );
    sb.roll('outMeB'); sb.roll('deltaMeB'); sb.op(2, null, 'CAT');
    sb.roll('deltaCurB'); sb.op(2, 'preOutMe', 'CAT');
    if (sb.frame.length !== 2) throw new Error(`P3_PREP leftover: [${sb.frame.join(', ')}]`);
    def(entryPrep, ...sb.finish());
  }

  // ========================================================================= Entry 98: P3_1 (57c: Cap/Copy)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), a24] -> [p3_1_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, 'outMeB', 384, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushC, getOE, sumRows, mergeDiffBatch} = mkEnvStk(sb);

    // b27_29 = e5_0 + e5_1 + e5_2; block-factored b27_29 * sum_{k=1..47} eq8[5*k] (blk=5 raw mode!)
    sb.pick('e5_0'); sb.pick('e5_1'); sb.pick('e5_2');
    sb.op(3, 'b27_29', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    sumRows(P3_STATIC.capMe30_31D, 'capMe30_31');
    const capMeRaw47D = Uint8Array.from(P3_STATIC.capMeBlk27D);
    capMeRaw47D[0] = 5;
    sumRows(capMeRaw47D, 'capMe47');
    sb.pick('b27_29'); sb.roll('capMe47'); sb.op(2, 'capMe27_29', FN.MULE_PK, 'INVOKE');
    sb.roll('capMe27_29'); sb.roll('capMe30_31'); sb.op(2, 'selCapMe', HFN.ADD_PK, 'INVOKE');
    sumRows(P3_STATIC.capCurD, 'selCapCur');

    for (let i = 11; i < T; i++) {
      getOE(64 + i); getOE(i); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
      sb.pick('selCapCur'); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
      getOE(64 + i); sb.pick('outMeB'); sb.op(1, null, i * 24, HFN.GET_PK17, 'INVOKE');
      sb.op(2, null, HFN.SUB_PK, 'INVOKE');
      sb.pick('selCapMe'); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
    }
    sb.drop('selCapCur'); sb.drop('selCapMe');

    sb.roll('b27_29'); sb.pick('e3_15'); sb.op(2, 'selCarry1931', FN.MULE_PK, 'INVOKE');
    sb.pick('selCarry1931'); sb.pick('e4_0'); sb.op(2, 'exitC31', FN.MULE_PK, 'INVOKE');
    sb.pick('selCarry1931'); sb.pick('exitC31'); sb.op(2, 'copyC31', HFN.SUB_PK, 'INVOKE');

    sumRows(P3_STATIC.exitCopy30_31D, 'ex30');
    sb.roll('exitC31'); sb.roll('ex30'); sb.op(2, 'selExitCopy', HFN.ADD_PK, 'INVOKE');
    mergeDiffBatch('selExitCopy', 64, 'outMeB', 0, 16);

    sumRows(P3_STATIC.copyC19D, 'selC19All');
    sumRows(P3_STATIC.exitC19D, 'selExitC19');
    sumRows(P3_STATIC.copySt16ExtraD, 'selSt16Ext');
    sb.roll('copyC31'); sb.pick('selC19All'); sb.roll('selExitC19'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.op(2, null, 'ADD'); sb.roll('selSt16Ext'); sb.op(2, 'selCopySt16', 'ADD', FN.CANON17, 'INVOKE');
    mergeDiffBatch('selCopySt16', 64, 'oe', 0, 16);
    sb.pick('selCarry1931'); sb.roll('selC19All'); sb.op(2, 'selCarry1619', HFN.ADD_PK, 'INVOKE');
    mergeDiffBatch('selCarry1619', 64 + 16, 'oe', 16, 3);
    mergeDiffBatch('selCarry1931', 64 + 19, 'oe', 19, 12);

    sb.drop('outMeB'); sb.drop('oe'); sb.drop('a1');
    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_1, ...sb.ops);
  }

  // ========================================================================= Entry 99: P3_2 (49c: Init + PubAbs)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), pub(180B), a24] -> [p3_2_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'pub', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['deltaMeB', 'deltaCurB'], 384, 'SPLIT', 'NIP', 264, 'SPLIT');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushC, getOE, sumRows, getEqRow} = mkEnvStk(sb);

    // 2. Init (Perm 0, 27 constraints)
    getEqRow(rowAbs(0), 'selP0');
    sb.pick('a1'); sb.push('bAcc', 0); sb.renameTop(2, ['ba', 'bAcc']);
    for (let i = 0; i < T; i++) {
      sb.roll('ba'); sb.roll('bAcc'); getOE(i); sb.op(3, ['ba', 'bAcc'], AFN.H_STEP, 'INVOKE');
    }
    for (let i = 0; i < 4; i++) {
      sb.roll('ba'); sb.roll('bAcc');
      getOE(64 + i); sb.push(null, DOMAIN_FS_IN[i]); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
      sb.op(3, ['ba', 'bAcc'], AFN.H_STEP, 'INVOKE');
    }
    for (let i = 4; i < RATE; i++) {
      sb.roll('ba'); sb.roll('bAcc'); getOE(64 + i); sb.op(3, ['ba', 'bAcc'], AFN.H_STEP, 'INVOKE');
    }
    sb.drop('ba');
    sb.pick('a1'); sb.op(1, 'aPow', 27, AFN.POW_PK, 'INVOKE');
    sb.roll('a1'); sb.roll('acc'); sb.roll('selP0'); sb.roll('bAcc'); sb.roll('aPow');
    sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

    const hdrConst96 = Uint8Array.from(Buffer.concat(innerHeaderElems(innerCfg).map(u64le)));
    sb.roll('pub');
    sb.op(1, 'pubElems304',
      40, 'SPLIT', 'TOALTSTACK',
      'FROMALTSTACK', 4, 'SPLIT', 'SWAP', new Uint8Array(4), 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP',
      4, 'SPLIT', 'SWAP', new Uint8Array(4), 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP',
      1, 'SPLIT', 'SWAP', new Uint8Array(7), 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP',
      1, 'SPLIT', 'SWAP', new Uint8Array(7), 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP',
      2, 'SPLIT', 'NIP',
      96, 'SPLIT', 'TOALTSTACK',
      'BEGIN', 4, 'SPLIT', 'TOALTSTACK', new Uint8Array(4), 'CAT', 'CAT', 'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'UNTIL',
      'DROP', 'FROMALTSTACK', 'CAT',
    );
    sb.pick('ic'); sb.op(1, 'rt0In40', IC_OFF.RT0_IN, 'SPLIT', 'NIP', 40, 'SPLIT', 'DROP');
    sb.push(null, hdrConst96); sb.roll('pubElems304'); sb.roll('rt0In40');
    sb.op(3, 'hdrBuf440', 'CAT', 'CAT', new Uint8Array(8), 'CAT');

    sb.pick('ic'); sb.op(1, 'meCol14', IC_OFF.COL_EVAL, 'SPLIT', 'NIP', 14 * 88, 'SPLIT', 'DROP');
    sb.pick('ic'); sb.op(1, 'meCol39', IC_OFF.COL_EVAL + 15 * 88, 'SPLIT', 'NIP', 39 * 8, 'SPLIT', 'DROP');
    sb.pick('ic'); sb.op(1, 'meOod', IC_OFF.OOD_Y1, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', u64le(TAG_POW), 'CAT');
    sb.pick('ic'); sb.op(1, 'meAfin', IC_OFF.A_FINAL + 88, 'SPLIT', 'NIP', 85 * 8, 'SPLIT', 'DROP');
    sb.roll('hdrBuf440'); sb.roll('meCol14'); sb.op(2, null, 'CAT');
    sb.roll('meCol39'); sb.op(2, null, 'CAT'); sb.roll('meOod'); sb.op(2, null, 'CAT');
    sb.roll('meAfin'); sb.op(2, 'meStreamB', 'CAT');
    sb.pick('ic'); sb.op(1, 'cCol', IC_OFF.COL_EVAL + 14 * 88, 'SPLIT', 'NIP', 88, 'SPLIT', 'DROP');
    sb.pick('ic'); sb.op(1, 'cRt1', IC_OFF.RT1_IN, 'SPLIT', 'NIP', 40, 'SPLIT', 'DROP');
    sb.roll('ic'); sb.op(1, 'cAfin', IC_OFF.A_FINAL, 'SPLIT', 'NIP', 88, 'SPLIT', 'DROP');
    sb.roll('cCol'); sb.roll('cRt1'); sb.op(2, null, 'CAT'); sb.roll('cAfin'); sb.op(2, 'curStreamB', 'CAT');

    const packRowTbl = (pairs) => Uint8Array.from(pairs.flatMap(([p, n]) => [...u16le(encRow(rowAbs(p))), n]));
    // ACC_STREAM expects eq37 directly below [buf, rowTbl, vBlob]!
    // Currently above e4_0: ['deltaMeB', 'deltaCurB', 'a1', 'acc', 'meStreamB', 'curStreamB'] (6 items!)
    // Roll them to altstack, run ACC_STREAM twice directly on top of eq37!
    const accTop = ['deltaMeB', 'deltaCurB', 'a1', 'acc'];
    sb.roll('meStreamB'); sb.push(null, packRowTbl([
      [1, 11], [2, 11], [3, 11], [4, 11], [5, 11],
      ...Array.from({length: 14}, (_, k) => [130 + k, 11]),
      [145, 11], [146, 11], [147, 11], [148, 6],
      [167, 4],
      [176, 11], [177, 11], [178, 11], [179, 11], [180, 11], [181, 11], [182, 11], [183, 8],
    ])); sb.push(null, new Uint8Array(264));
    for (const nm of [...accTop, 'curStreamB']) sb.roll(nm);
    sb.op(5, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    sb.op(3, 'pubMeV', P3FN.ACC_STREAM, 'INVOKE');
    sb.op(0, [...accTop, 'curStreamB'], 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');

    sb.roll('curStreamB'); sb.push(null, packRowTbl([[144, 11], [166, 5], [175, 11]])); sb.push(null, new Uint8Array(264));
    for (const nm of [...accTop, 'pubMeV']) sb.roll(nm);
    sb.op(5, [], 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    sb.op(3, 'pubCurV', P3FN.ACC_STREAM, 'INVOKE');
    sb.op(0, [...accTop, 'pubMeV'], 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');

    for (const g of P3_STATIC.pubCurGroups) {
      if (g.rows.length === 1) getEqRow(g.rows[0], `pcg_${g.idx}`);
      else sumRows(g.desc, `pcg_${g.idx}`);
    }
    for (const g of P3_STATIC.pubMeGroups) {
      if (g.rows.length === 1) getEqRow(g.rows[0], `pmg_${g.idx}`);
      else sumRows(g.desc, `pmg_${g.idx}`);
    }
    const tpCurIdx = P3_STATIC.pubCurGroups.find((g) => g.mask === 0x740).idx;
    const tpMeIdx = P3_STATIC.pubMeGroups.find((g) => g.mask === 0x7fd).idx;
    const emitSumGroups = (groups, pfx, l) => {
      const hit = groups.filter((g) => (g.mask & (1 << l)) !== 0);
      sb.pick(`${pfx}${hit[0].idx}`);
      for (let i = 1; i < hit.length; i++) { sb.pick(`${pfx}${hit[i].idx}`); sb.op(2, null, 'ADD'); }
      if (hit.length > 1) sb.op(1, null, FN.CANON17, 'INVOKE');
    };
    for (let l = 0; l < RATE; l++) {
      emitSumGroups(P3_STATIC.pubCurGroups, 'pcg_', l);
      sb.pick('deltaCurB'); sb.op(1, null, l * 24, HFN.GET_PK17, 'INVOKE');
      sb.op(2, null, FN.MULE_PK, 'INVOKE');
      sb.pick('pubCurV'); sb.op(1, null, l * 24, HFN.GET_PK17, 'INVOKE');
      if (l === 6) { sb.pick(`pcg_${tpCurIdx}`); sb.op(2, null, TAG_POW, 'MUL', 'ADD', FN.CANON17, 'INVOKE'); }
      sb.op(2, 'c', HFN.SUB_PK, 'INVOKE'); pushC('c');

      emitSumGroups(P3_STATIC.pubMeGroups, 'pmg_', l);
      sb.pick('deltaMeB'); sb.op(1, null, l * 24, HFN.GET_PK17, 'INVOKE');
      sb.op(2, null, FN.MULE_PK, 'INVOKE');
      sb.pick('pubMeV'); sb.op(1, null, l * 24, HFN.GET_PK17, 'INVOKE');
      if (l === 0) { sb.pick(`pmg_${tpMeIdx}`); sb.op(2, null, TAG_POW, 'MUL', 'ADD', FN.CANON17, 'INVOKE'); }
      sb.op(2, 'c', HFN.SUB_PK, 'INVOKE'); pushC('c');
    }
    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_2, ...sb.ops);
  }

  // ========================================================================= Entry 100: P3_3 (34c: PubSqz 12 + GKR L0 22)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), a24] -> [p3_3_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushC, pushE3, getOE, getBlobE3, sumRows, getEqRow, mergeDiffBatch} = mkEnvStk(sb);

    // 3. PubSqz (12c) — split by grp=0 (74), grp=1 (11), grp=2 (1): ZERO sumRows(sqS0D/sqS3D), ZERO 3-way IF!
    const SQ_IC_BASE = IC_OFF.ALPHAS_FIN;
    sb.pick('ic'); sb.op(1, 'icSq', SQ_IC_BASE, 'SPLIT', 'NIP', IC_OFF.COL_EVAL - SQ_IC_BASE, 'SPLIT', 'DROP');
    const emitSqGrp = (entries, sName, v0, v1, v2) => {
      const tbl = Uint8Array.from(entries.flatMap((e) => [...u16le(e.row), ...u16le(e.icOff - SQ_IC_BASE)]));
      sb.pick('icSq');
      const d = sb.depth('e4_0'); // includes icSq_copy!
      sb.push(v0, 0); sb.push(v1, 0); sb.push(v2, 0); sb.push(sName, 0);
      sb.push('_tbl', tbl);
      // Stack above e4_0: [..., icSq(5), v0(4), v1(3), v2(2), s(1), tbl(0)]
      sb.op(6, [v0, v1, v2, sName],
        'BEGIN',
          4, 'SPLIT', 'TOALTSTACK',
          2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
          d + 5, P3FN.EQ_ROW_D, 'INVOKE', // [..., icSq(6), v0(5), v1(4), v2(3), s(2), icOff2(1), sp(0)]
          'DUP', 3, 'ROLL', 'ADD', 'TOALTSTACK', // alt:[s', tblRest] | [..., icSq(5), v0(4), v1(3), v2(2), icOff2(1), sp(0)]
          'SWAP', B0, 'CAT', 'BIN2NUM',
          5, 'PICK', 'SWAP', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
          3, 'ROLL', // [..., v0(6), v1(5), v2(4), g0(3), g1(2), g2(1), sp(0)]
          'DUP', 2, 'ROLL', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK', // v2'
          'DUP', 2, 'ROLL', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK', // v1'
          'MUL', 'ADD',                                             // v0'
          'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [..., icSq(4), v0'(3), v1'(2), v2'(1), s'(0)]
          'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        'DROP',
        FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
        FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
        'DROP', // drops icSq_copy
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      );
    };
    emitSqGrp(P3_STATIC.sqEntries.filter((e) => e.grp === 0), 'sqS0', 'sqV0', 'sqV1', 'sqV2');
    emitSqGrp(P3_STATIC.sqEntries.filter((e) => e.grp === 1), 'sqS3', 'sqV3', 'sqV4', 'sqV5');
    // Single grp=2 entry (p=101, KAPPA):
    const sq2 = P3_STATIC.sqEntries.find((e) => e.grp === 2);
    getEqRow(sq2.row + 27 * 256, 'sqS6');
    sb.roll('icSq'); sb.op(1, ['g6_0', 'g6_1', 'g6_2'], sq2.icOff - SQ_IC_BASE, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
    for (let j = 0; j < 3; j++) {
      sb.pick('sqS6'); sb.roll(`g6_${j}`); sb.op(2, `sqV${6 + j}`, 'MUL', FN.CANON17, 'INVOKE');
    }
    for (let l = 0; l < 9; l++) {
      sb.pick(l < 3 ? 'sqS0' : l < 6 ? 'sqS3' : 'sqS6');
      sb.pick('outMeB'); sb.op(1, null, l * 24, HFN.GET_PK17, 'INVOKE');
      sb.op(2, null, FN.MULE_PK, 'INVOKE');
      sb.roll(`sqV${l}`); sb.op(2, 'c', HFN.SUB_PK, 'INVOKE'); pushC('c');
    }
    sb.drop('sqS0'); sb.drop('sqS3'); sb.drop('sqS6');

    getEqRow(30 * 256 + 220, 'selG0');
    getBlobE3('oe', 2, 'c2');
    sb.pick('ic'); sb.op(1, ['g0_0', 'g0_1', 'g0_2'], IC_OFF.GAMMA_0, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE');
    sb.roll('selG0');
    sb.op(7, ['e0', 'e1', 'e2'], P3FN.E3_SUB_SC, 'INVOKE');
    pushE3('e0', 'e1', 'e2');

    // 4. GKR Layer 0 (22 constraints)
    getEqRow(rowAbs(6), 'selL0A');
    getBlobE3('deltaMeB', 0, 'pl0_');
    getBlobE3('deltaMeB', 3, 'ql0_');
    getBlobE3('deltaMeB', 6, 'pr0_');
    sb.pick('deltaMeB'); sb.op(1, 'qr0_0', 9 * 24, HFN.GET_PK17, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'qr0_1', 10 * 24, HFN.GET_PK17, 'INVOKE');
    getOE(64 + 28, 'qr0_2');
    getBlobE3('oe', 16, 'invD');
    sb.roll('ic'); sb.op(1, 's00', IC_OFF.GKR_R, HFN.GET_PK17, 'INVOKE');
    sb.pick('s00'); sb.op(1, 'omS0', HFN.ONE_M_PK, 'INVOKE');
    for (const nm of ['pl0_0', 'pl0_1', 'pl0_2', 'qr0_0', 'qr0_1', 'qr0_2']) sb.pick(nm);
    sb.op(6, ['t0', 't1', 't2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['pr0_0', 'pr0_1', 'pr0_2', 'ql0_0', 'ql0_1', 'ql0_2']) sb.pick(nm);
    sb.op(6, ['u0', 'u1', 'u2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['t0', 't1', 't2', 'u0', 'u1', 'u2']) sb.roll(nm);
    sb.op(6, ['t0', 't1', 't2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selL0A'); sb.op(4, ['t0', 't1', 't2'], P3FN.E3_SCALE_EF, 'INVOKE');
    pushE3('t0', 't1', 't2');
    for (const nm of ['ql0_0', 'ql0_1', 'ql0_2', 'qr0_0', 'qr0_1', 'qr0_2']) sb.pick(nm);
    sb.op(6, ['t0', 't1', 't2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['invD0', 'invD1', 'invD2']) sb.roll(nm);
    sb.op(6, ['t0', 't1', 't2'], AFN.E3_MUL, 'INVOKE');
    sb.push('o0', 1); sb.push('o1', 0); sb.push('o2', 0);
    sb.pick('selL0A'); sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    pushE3('t0', 't1', 't2');
    getBlobE3('oe', 64 + 16, 'n16_');
    for (const nm of ['pl0_0', 'pl0_1', 'pl0_2']) sb.roll(nm); sb.pick('omS0'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    for (const nm of ['pr0_0', 'pr0_1', 'pr0_2']) sb.roll(nm); sb.pick('s00'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['p0', 'p1', 'p2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selL0A'); sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    pushE3('t0', 't1', 't2');
    getBlobE3('oe', 64 + 19, 'n19_');
    for (const nm of ['ql0_0', 'ql0_1', 'ql0_2']) sb.roll(nm); sb.roll('omS0'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    for (const nm of ['qr0_0', 'qr0_1', 'qr0_2']) sb.roll(nm); sb.roll('s00'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['q0', 'q1', 'q2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('selL0A'); sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    pushE3('t0', 't1', 't2');

    getEqRow(rowAbs(7), 'selL0B');
    sb.roll('deltaMeB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE');
    getOE(28); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selL0B'); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
    mergeDiffBatch('selL0B', 64 + 16, 'oe', 16, 6);

    getEqRow(rowExit(7), 'selL0Exit');
    getBlobE3('oe', 64 + 19, 'nL');
    getBlobE3('outMeB', 3, 'lam1_');
    sb.roll('selL0Exit');
    sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    pushE3('t0', 't1', 't2');

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_3, ...sb.ops);
  }

  // ========================================================================= Entry 121: P3_4 (9c: GKR SC ALL 36 rds in 1 input!)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), a24] -> [p3_4_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB', 'deltaCurB'], 384, 'SPLIT', 264, 'SPLIT');
    sb.roll('ic'); sb.op(1, 'icGkr', IC_OFF.GKR_R, 'SPLIT', 'NIP', 49 * 24, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushE3, getBlobE3, sumRows, getEqRow} = mkEnvStk(sb);

    // ZERO SUM_ROWS_D calls! Accumulate sumSa, sumSb directly inside 36-round loop & sumLfSa in 5-round lf loop!
    // 6-slot unconditional ring (ZERO flags, ZERO IF, ZERO c0/lf in main 36-round loop!):
    //   [icGkr(21), sumSa(20), sumSb(19), ring18(18..1), gkrTbl(0)]
    const gkrTbl = Uint8Array.from(P3_STATIC.gkrScList.flatMap((m) => [
      ...u16le(encRow(rowAbs(m.permA))), ...u16le(encRow(rowAbs(m.permA + 1))), ...u16le(24 * m.rIdx),
    ]));
    const ringNames = [
      'rSa0', 'rSa1', 'rSa2', 'r2Sa0', 'r2Sa1', 'r2Sa2', 'r3Sa0', 'r3Sa1', 'r3Sa2',
      'r4Sa0', 'r4Sa1', 'r4Sa2', 'c4b0', 'c4b1', 'c4b2', 'c5_0', 'c5_1', 'c5_2',
    ];
    sb.pick('icGkr');
    const dGkr = sb.depth('e4_0'); // items above e4_0 including icGkr_copy!
    for (const nm of ringNames) sb.push(nm, 0);
    sb.push('sumSa', 0); sb.push('sumSb', 0);
    sb.push('gkrTbl', gkrTbl);
    // Stack above e4_0: [..., icGkr(21), ring18(20..3), sumSa(2), sumSb(1), gkrTbl(0)] (dGkr + 21 items)
    sb.op(22, [...ringNames, 'sumSa', 'sumSb'],
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 6, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dGkr + 21, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // alt:[sa, tbl]
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dGkr + 21, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // alt:[sb, sa, tbl]
        B0, 'CAT', 'BIN2NUM',
        21, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',       // r (icGkr at 21!)
        'FROMALTSTACK', 'FROMALTSTACK',                   // [..., ring18(22..5), sumSa(4), sumSb(3), r(2), sb(1), sa(0)]
        'DUP', 5, 'ROLL', 'ADD', 'TOALTSTACK',            // sumSa' -> alt | [sumSb(3), r(2), sb(1), sa(0)]
        'OVER', 4, 'ROLL', 'ADD', 'TOALTSTACK',           // sumSb' -> alt | [ring18(20..3), r(2), sb(1), sa(0)]
        2, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',           // r2
        'DUP', 4, 'PICK', FN.MULE_PK, 'INVOKE',           // r3
        'DUP', 5, 'PICK', FN.MULE_PK, 'INVOKE',           // r4
        'DUP', 6, 'PICK', FN.MULE_PK, 'INVOKE',           // r5
        6, 'PICK', HFN.SUB_PK, 'INVOKE',                  // c5W = r5 - r
        5, 'PICK', 'TOALTSTACK', 'TOALTSTACK',            // alt:[c5W, sb]
        'DUP', 6, 'PICK', HFN.SUB_PK, 'INVOKE',           // c4W = r4 - r
        5, 'ROLL', 'TOALTSTACK', 'TOALTSTACK',            // alt:[c4W, sb, c5W, sb]
        3, 'PICK', 'TOALTSTACK', 'TOALTSTACK',            // alt:[r4, sa]
        2, 'PICK', 'TOALTSTACK', 'TOALTSTACK',            // alt:[r3, sa]
        1, 'PICK', 'TOALTSTACK', 'TOALTSTACK',            // alt:[r2, sa] -> stack: [r(1), sa(0)]!
        18, P3FN.UPD_RING_N, 'INVOKE',
        ...Array(5).fill(['FROMALTSTACK', 'FROMALTSTACK', 18, P3FN.UPD_RING_N, 'INVOKE']).flat(),
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',           // [..., icGkr(20), ring18(19..2), sumSa'(1), sumSb'(0)]
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      ...Array(20).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      'DROP', // drops icGkr_copy
      ...Array(20).fill('FROMALTSTACK'),
    );

    // 5-round lf sum + sumLfSa: idx in [1, 4, 9, 16, 25]
    const lfTbl = Uint8Array.from([1, 4, 9, 16, 25].flatMap((idx) => {
      const m = P3_STATIC.gkrScList[idx];
      return [...u16le(encRow(rowAbs(m.permA))), ...u16le(24 * m.rIdx)];
    }));
    sb.pick('icGkr');
    const dLf = sb.depth('e4_0');
    sb.push('lf0', 0); sb.push('lf1', 0); sb.push('lf2', 0); sb.push('sumLfSa', 0);
    sb.push('lfTbl', lfTbl);
    sb.op(6, ['lf0', 'lf1', 'lf2', 'sumLfSa'],
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 4, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dLf + 5, P3FN.EQ_ROW_D, 'INVOKE', // [..., icGkr(6), lf0..2(5..3), sumLfSa(2), rOff2(1), sa(0)]
        'DUP', 3, 'ROLL', 'ADD', 'TOALTSTACK', // alt:[sumLfSa', tbl] | [..., icGkr(5), lf0..2(4..2), rOff2(1), sa(0)]
        'SWAP', B0, 'CAT', 'BIN2NUM',
        5, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE', 'SWAP',
        3, P3FN.UPD_RING_N, 'INVOKE',
        'FROMALTSTACK', // sumLfSa' back on top!
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      ...Array(4).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      'DROP', ...Array(4).fill('FROMALTSTACK'),
    );

    // Derive sumSab, selGkrLam, c0, rc, c2, c3, c4a algebraically (ZERO SUM_ROWS_D!):
    getEqRow(rowAbs(8), 'sa8');
    sb.pick('sumSa'); sb.pick('sumSb'); sb.op(2, 'sumSab', HFN.ADD_PK, 'INVOKE');
    sb.pick('sumSab'); sb.pick('sa8'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.roll('sumLfSa'); sb.op(2, 'selGkrLam', HFN.SUB_PK, 'INVOKE');
    sb.pick('icGkr'); sb.op(1, 'r3', 24 * 3, HFN.GET_PK17, 'INVOKE');
    sb.pick('r3'); sb.op(1, ['r3_0', 'r3_1', 'r3_2'], FN.UNPK_SK, 'INVOKE');
    for (let j = 0; j < 3; j++) {
      sb.pick('sa8'); sb.roll(`r3_${j}`); sb.op(2, `rs0_${j}`, 'MUL', FN.CANON17, 'INVOKE');
    }
    // c0_0 = sumSa - 2*rSa0; c0_1 = -2*rSa1; c0_2 = -2*rSa2
    sb.roll('sumSa'); sb.pick('rSa0'); sb.op(2, 'c0_0', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');
    sb.push(null, 0); sb.pick('rSa1'); sb.op(2, 'c0_1', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');
    sb.push(null, 0); sb.pick('rSa2'); sb.op(2, 'c0_2', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');
    // rc = rSa - lf - rs0; c2 = r2Sa - rSa; c3 = r3Sa - rSa; c4a = r4Sa - rSa
    for (let j = 0; j < 3; j++) {
      sb.pick(`rSa${j}`); sb.pick(`lf${j}`); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
      sb.roll(`rs0_${j}`); sb.op(2, `rc${j}`, HFN.SUB_PK, 'INVOKE');
      sb.roll(`r2Sa${j}`); sb.pick(`rSa${j}`); sb.op(2, `c2_${j}`, HFN.SUB_PK, 'INVOKE');
      sb.roll(`r3Sa${j}`); sb.pick(`rSa${j}`); sb.op(2, `c3_${j}`, HFN.SUB_PK, 'INVOKE');
      sb.roll(`r4Sa${j}`); sb.roll(`rSa${j}`); sb.op(2, `c4a${j}`, HFN.SUB_PK, 'INVOKE');
    }

    getBlobE3('oe', 64 + 16, 'nCl'); sb.roll('sumSab');
    sb.op(4, ['g0', 'g1', 'g2'], P3FN.E3_SCALE_EF, 'INVOKE');
    const subTerm = (wPfx, emitX) => {
      sb.roll(`${wPfx}0`); sb.roll(`${wPfx}1`); sb.roll(`${wPfx}2`);
      emitX();
      sb.op(6, ['p0', 'p1', 'p2'], AFN.E3_MUL, 'INVOKE');
      sb.roll('g0'); sb.roll('g1'); sb.roll('g2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
      sb.op(6, ['g0', 'g1', 'g2'], P3FN.E3_SUB, 'INVOKE');
    };
    getBlobE3('oe', 16, 'cc'); sb.roll('sumSb'); sb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_SCALE_EF, 'INVOKE');
    sb.roll('g0'); sb.roll('g1'); sb.roll('g2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
    sb.op(6, ['g0', 'g1', 'g2'], P3FN.E3_SUB, 'INVOKE');
    subTerm('lf', () => {
      getBlobE3('oe', 16, 'cc');
      getBlobE3('outMeB', 6, 'om6'); getBlobE3('oe', 19, 'cl');
      sb.op(6, ['m0', 'm1', 'm2'], AFN.E3_MUL, 'INVOKE');
      sb.op(6, ['x0', 'x1', 'x2'], P3FN.E3_ADD, 'INVOKE');
    });
    subTerm('rc', () => getBlobE3('oe', 16, 'cc'));
    subTerm('c0_', () => getBlobE3('deltaMeB', 0, 'd0'));
    subTerm('c2_', () => getBlobE3('deltaMeB', 3, 'd3'));
    subTerm('c3_', () => getBlobE3('deltaMeB', 6, 'd6'));
    subTerm('c4a', () => {
      sb.pick('deltaMeB'); sb.op(1, 'd9', 9 * 24, HFN.GET_PK17, 'INVOKE');
      sb.pick('deltaMeB'); sb.op(1, 'd10', 10 * 24, HFN.GET_PK17, 'INVOKE');
      sb.push('d11', 0);
    });
    subTerm('c4b', () => {
      sb.push('z0', 0); sb.push('z1', 0);
      sb.pick('deltaMeB'); sb.op(1, 'dm0', 0, HFN.GET_PK17, 'INVOKE');
    });
    subTerm('c5_', () => getBlobE3('deltaMeB', 1, 'dm1'));
    {
      getBlobE3('oe', 16, 'cc');
      getBlobE3('outMeB', 3, 'om3'); getBlobE3('oe', 19, 'cl');
      sb.op(6, ['m0', 'm1', 'm2'], AFN.E3_MUL, 'INVOKE');
      sb.op(6, ['cl1_0', 'cl1_1', 'cl1_2'], P3FN.E3_ADD, 'INVOKE');
      sb.roll('r3');
      sb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
      sb.roll('sa8'); sb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_SCALE_EF, 'INVOKE');
      sb.roll('g0'); sb.roll('g1'); sb.roll('g2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
      sb.op(6, ['g0', 'g1', 'g2'], P3FN.E3_SUB, 'INVOKE');
    }
    {
      // m48 diff fixup: deltaCur - deltaMe (since c4b/c5 included all 36 rounds with deltaMe!)
      const m48 = P3_STATIC.gkrScList.find((m) => m.permA + 1 === 48);
      getEqRow(rowAbs(48), 'sb48');
      sb.roll('icGkr'); sb.op(1, 'r48', 24 * m48.rIdx, HFN.GET_PK17, 'INVOKE');
      sb.pick('r48'); sb.op(1, 'r2', 'DUP', FN.MULE_PK, 'INVOKE');
      sb.roll('r2'); sb.op(1, 'r4', 'DUP', FN.MULE_PK, 'INVOKE');
      sb.pick('r4'); sb.pick('r48'); sb.op(2, 'c4W', HFN.SUB_PK, 'INVOKE');
      sb.roll('r4'); sb.pick('r48'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
      sb.roll('r48'); sb.op(2, 'c5W', HFN.SUB_PK, 'INVOKE');
      sb.push('z0', 0); sb.push('z1', 0);
      sb.pick('deltaCurB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE');
      sb.pick('deltaMeB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE');
      sb.op(2, 'dd0', HFN.SUB_PK, 'INVOKE');
      sb.roll('c4W'); sb.op(4, ['u0', 'u1', 'u2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
      getBlobE3('deltaCurB', 1, 'dc1'); getBlobE3('deltaMeB', 1, 'dm1');
      sb.op(6, ['dd1', 'dd2', 'dd3'], P3FN.E3_SUB, 'INVOKE');
      sb.roll('c5W'); sb.op(4, ['v0', 'v1', 'v2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
      sb.op(6, ['p0', 'p1', 'p2'], P3FN.E3_ADD, 'INVOKE');
      sb.roll('sb48'); sb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_SCALE_EF, 'INVOKE');
      sb.roll('g0'); sb.roll('g1'); sb.roll('g2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
      sb.op(6, ['g0', 'g1', 'g2'], P3FN.E3_SUB, 'INVOKE');
    }
    pushE3('g0', 'g1', 'g2');

    getBlobE3('oe', 64 + 19, 'nL'); getBlobE3('oe', 19, 'cL'); sb.roll('selGkrLam');
    sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('t0', 't1', 't2');

    sumRows(P3_STATIC.cExit15D, 'selCExit15');
    getBlobE3('oe', 64 + 19, 'nL'); getBlobE3('outMeB', 6, 'om6'); sb.roll('selCExit15');
    sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('t0', 't1', 't2');

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_4, ...sb.ops);
  }

  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...Object.values(P3FN), ...reservedIds,
    entryPrep, entryP3_1, entryP3_2, entryP3_3, entryP3_4,
    98, 99, 100, 120, 121,
  ]);
  const frozenOrigIds = new Set(Object.values(P3FN));
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}

// ========================================================================= Blob P3b: P3_5 (122) + P3_6 (123) + P3_7 (124) + P3_8 (125)
export function buildOuterAirPartP3b({
  innerCfg = INNER_PROD_CFG,
  compact = true,
  reservedIds = new Set(),
  entryP3_5 = 122,
  entryP3_6 = 123,
  entryP3_7 = 124,
  entryP3_8 = 125,
} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));
  emitSharedP3Defs(def, {needE3Eq1: true, needUpdRing: true});
  def(P3FN.DEG2_ACC, ...deg2AccOpsClean);

  // ========================================================================= Entry 122: P3_5 (43c: GKR Child 6 layers)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), eqGkrB(144B), a24] -> [p3_5_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'eqGkrB', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['deltaMeB', 'deltaCurB'], 384, 'SPLIT', 'NIP', 264, 'SPLIT');
    sb.roll('ic'); sb.op(1, 'icGkr', IC_OFF.GKR_R, 'SPLIT', 'NIP', 49 * 24, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushC, pushE3, getOE, getBlobE3, sumRows, mergeDiffBatch} = mkEnvStk(sb);

    const childTbl = Uint8Array.from(P3_STATIC.gkrChildList.flatMap((m) => [
      ...u16le(encRow(rowAbs(m.permA))),
      ...u16le(encRow(rowAbs(m.permA + 1))),
      ...u16le(encRow(rowAbs(m.permA + 2))),
      ...u16le(24 * m.s0Idx),
      trAbsUsesCur(m.permA + 1) ? 1 : 0,
    ]));
    sumRows(encodeRowSetStk(P3_STATIC.gkrChildList.map((m) => rowAbs(m.permA))), 'selCa');
    sumRows(encodeRowSetStk(P3_STATIC.gkrChildList.filter((m) => !trAbsUsesCur(m.permA + 1)).map((m) => rowAbs(m.permA + 1))), 'selCbMe');
    sumRows(encodeRowSetStk(P3_STATIC.gkrChildList.filter((m) => trAbsUsesCur(m.permA + 1)).map((m) => rowAbs(m.permA + 1))), 'selCbCur');
    sumRows(encodeRowSetStk(P3_STATIC.gkrChildList.map((m) => rowAbs(m.permA + 2))), 'selCc');

    const chNames = ['eg0', 'eg1', 'eg2', 'w0_0', 'w0_1', 'w0_2', 'w1_0', 'w1_1', 'w1_2', 'w2m0', 'w2m1', 'w2m2', 'w3m0', 'w3m1', 'w3m2', 'w2c0', 'w2c1', 'w2c2', 'w3c0', 'w3c1', 'w3c2'];
    sb.roll('icGkr'); sb.roll('eqGkrB');
    const dCh = sb.depth('e4_0'); // items above e4_0 including icGkr, eqGkrB
    for (const nm of chNames) sb.push(nm, 0);
    sb.push('childTbl', childTbl);
    // Stack above e4_0: [..., icGkr(23), eqGkrB(22), ring21(21..1), childTbl(0)] (dCh + 22 items)
    sb.op(24, chNames,
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 9, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dCh + 22, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // alt:[sa, tbl]
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dCh + 22, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // alt:[sb, sa, tbl]
        2, 'SPLIT', 'NIP',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', // [..., icGkr(24), eqGkrB(23), ring21(22..2), isCur1(1), icOffS0(0)]
        24, 'PICK', 'OVER', HFN.GET_PK17, 'INVOKE', 'SWAP', 24, 'ADD', 25, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE',
        'ROT', B0, 'CAT', 'BIN2NUM', // [s0(2), s1(1), isCur(0)]
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', // [s0(5), s1(4), isCur(3), sb(2), sa(1), tblRest(0)]
        'SIZE', 'NIP', 45, 'SWAP', 'SUB', 9, 'DIV', 24, 'MUL',
        27, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE', // eqGkr_k!
        5, 'PICK', 5, 'PICK', FN.MULE_PK, 'INVOKE',
        5, 'PICK', 'OVER', HFN.SUB_PK, 'INVOKE',
        7, 'PICK', 2, 'PICK', HFN.SUB_PK, 'INVOKE',
        7, 'PICK', HFN.ONE_M_PK, 'INVOKE', 'OVER', HFN.SUB_PK, 'INVOKE',
        7, 'PICK', 'IF', 6, 'PICK', 0, 'ELSE', 0, 7, 'PICK', 'ENDIF',
        'OVER', 'TOALTSTACK', 5, 'PICK', 'TOALTSTACK',
        'SWAP', 'TOALTSTACK', 3, 'PICK', 'TOALTSTACK',
        'DUP', 'TOALTSTACK', 4, 'PICK', 'TOALTSTACK',
        'TOALTSTACK', 2, 'PICK', 'TOALTSTACK',
        5, 'PICK', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
        4, 'PICK', 'TOALTSTACK', 'TOALTSTACK',
        '2DROP',
        'SWAP', 'TOALTSTACK', 'TOALTSTACK',
        '2DROP', '2DROP',
        ...Array(7).fill(['FROMALTSTACK', 'FROMALTSTACK', 21, P3FN.UPD_RING_N, 'INVOKE']).flat(),
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      ...Array(21).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      '2DROP',
      ...Array(21).fill('FROMALTSTACK'),
    );

    // Emit GKR Child constraints (identical 43 constraints)
    getBlobE3('deltaMeB', 0, 'p0_'); getBlobE3('deltaMeB', 3, 'q0_');
    getBlobE3('deltaMeB', 6, 'p1_');
    sb.pick('deltaMeB'); sb.op(1, 'q1_0', 9 * 24, HFN.GET_PK17, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'q1_1', 10 * 24, HFN.GET_PK17, 'INVOKE');
    getOE(64 + 28, 'q1_2');
    getBlobE3('oe', 64 + 16, 'p23_'); getBlobE3('oe', 64 + 19, 'q23_');
    for (const nm of ['p0_0', 'p0_1', 'p0_2', 'q1_0', 'q1_1', 'q1_2']) sb.pick(nm);
    sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['p1_0', 'p1_1', 'p1_2', 'q0_0', 'q0_1', 'q0_2']) sb.pick(nm);
    sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
    sb.op(6, ['p01_0', 'p01_1', 'p01_2'], P3FN.E3_ADD, 'INVOKE');
    for (const nm of ['q0_0', 'q0_1', 'q0_2', 'q1_0', 'q1_1', 'q1_2']) sb.pick(nm);
    sb.op(6, ['q01_0', 'q01_1', 'q01_2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['p01_0', 'p01_1', 'p01_2', 'q23_0', 'q23_1', 'q23_2']) sb.pick(nm);
    sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['p23_0', 'p23_1', 'p23_2', 'q01_0', 'q01_1', 'q01_2']) sb.roll(nm);
    sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
    sb.op(6, ['po0', 'po1', 'po2'], P3FN.E3_ADD, 'INVOKE');
    for (const nm of ['q0_0', 'q0_1', 'q0_2', 'q1_0', 'q1_1', 'q1_2']) sb.pick(nm);
    sb.op(6, ['q01_0', 'q01_1', 'q01_2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['q23_0', 'q23_1', 'q23_2']) sb.roll(nm);
    sb.op(6, ['qo0', 'qo1', 'qo2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['p01_0', 'p01_1', 'p01_2']) sb.drop(nm);
    getBlobE3('oe', 19, 'cL');
    sb.op(6, ['t0', 't1', 't2'], AFN.E3_MUL, 'INVOKE');
    sb.roll('po0'); sb.roll('po1'); sb.roll('po2'); sb.roll('t0'); sb.roll('t1'); sb.roll('t2');
    sb.op(6, ['s0', 's1', 's2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('eg0'); sb.roll('eg1'); sb.roll('eg2');
    sb.op(6, ['rhs0', 'rhs1', 'rhs2'], AFN.E3_MUL, 'INVOKE');
    getBlobE3('oe', 16, 'cCl'); sb.pick('selCa'); sb.op(4, ['lhs0', 'lhs1', 'lhs2'], P3FN.E3_SCALE_EF, 'INVOKE');
    sb.roll('rhs0'); sb.roll('rhs1'); sb.roll('rhs2');
    sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');
    getBlobE3('oe', 64 + 22, 'n22'); sb.pick('selCa'); sb.op(4, ['lhs0', 'lhs1', 'lhs2'], P3FN.E3_SCALE_EF, 'INVOKE');
    for (const nm of ['w0_0', 'w0_1', 'w0_2']) sb.pick(nm);
    for (const nm of ['p0_0', 'p0_1', 'p0_2']) sb.roll(nm);
    sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['w1_0', 'w1_1', 'w1_2']) sb.pick(nm);
    for (const nm of ['p1_0', 'p1_1', 'p1_2']) sb.roll(nm);
    sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
    sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
    sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');
    getBlobE3('oe', 64 + 25, 'n25'); sb.roll('selCa'); sb.op(4, ['lhs0', 'lhs1', 'lhs2'], P3FN.E3_SCALE_EF, 'INVOKE');
    for (const nm of ['w0_0', 'w0_1', 'w0_2', 'q0_0', 'q0_1', 'q0_2']) sb.roll(nm);
    sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
    for (const nm of ['w1_0', 'w1_1', 'w1_2', 'q1_0', 'q1_1', 'q1_2']) sb.roll(nm);
    sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
    sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
    sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    for (const [selNm, dB, w2P, w3P] of [['selCbMe', 'deltaMeB', 'w2m', 'w3m'], ['selCbCur', 'deltaCurB', 'w2c', 'w3c']]) {
      sb.pick(dB); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE'); getOE(28); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
      sb.pick(selNm); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
      getBlobE3(dB, 1, 'p2_'); getBlobE3(dB, 4, 'q2_'); getBlobE3(dB, 7, 'p3_');
      sb.pick(dB); sb.op(1, 'q3_0', 10 * 24, HFN.GET_PK17, 'INVOKE');
      getOE(64 + 22, 'q3_1'); getOE(64 + 23, 'q3_2');
      getBlobE3('oe', 16, 'c16');
      for (const nm of ['p2_0', 'p2_1', 'p2_2', 'q3_0', 'q3_1', 'q3_2']) sb.pick(nm);
      sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
      for (const nm of ['p3_0', 'p3_1', 'p3_2', 'q2_0', 'q2_1', 'q2_2']) sb.pick(nm);
      sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
      sb.op(6, ['s0', 's1', 's2'], P3FN.E3_ADD, 'INVOKE');
      sb.pick(selNm); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');
      getBlobE3('oe', 19, 'c19');
      for (const nm of ['q2_0', 'q2_1', 'q2_2', 'q3_0', 'q3_1', 'q3_2']) sb.pick(nm);
      sb.op(6, ['s0', 's1', 's2'], AFN.E3_MUL, 'INVOKE');
      sb.pick(selNm); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');
      getBlobE3('oe', 64 + 16, 'n16'); getBlobE3('oe', 22, 'c22'); sb.pick(selNm);
      sb.op(7, ['lhs0', 'lhs1', 'lhs2'], P3FN.E3_SUB_SC, 'INVOKE');
      for (const nm of [`${w2P}0`, `${w2P}1`, `${w2P}2`]) sb.pick(nm);
      for (const nm of ['p2_0', 'p2_1', 'p2_2']) sb.roll(nm);
      sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
      for (const nm of [`${w3P}0`, `${w3P}1`, `${w3P}2`]) sb.pick(nm);
      for (const nm of ['p3_0', 'p3_1', 'p3_2']) sb.roll(nm);
      sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
      sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
      sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');
      getBlobE3('oe', 64 + 19, 'n19'); getBlobE3('oe', 25, 'c25'); sb.roll(selNm);
      sb.op(7, ['lhs0', 'lhs1', 'lhs2'], P3FN.E3_SUB_SC, 'INVOKE');
      for (const nm of [`${w2P}0`, `${w2P}1`, `${w2P}2`, 'q2_0', 'q2_1', 'q2_2']) sb.roll(nm);
      sb.op(6, ['a0', 'a1', 'a2'], AFN.E3_MUL, 'INVOKE');
      for (const nm of [`${w3P}0`, `${w3P}1`, `${w3P}2`, 'q3_0', 'q3_1', 'q3_2']) sb.roll(nm);
      sb.op(6, ['b0', 'b1', 'b2'], AFN.E3_MUL, 'INVOKE');
      sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
      sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');
    }

    sb.pick('deltaMeB'); sb.op(1, null, 0, HFN.GET_PK17, 'INVOKE'); getOE(22); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selCc'); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
    sb.roll('deltaMeB'); sb.op(1, null, 24, HFN.GET_PK17, 'INVOKE'); getOE(23); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('selCc'); sb.op(2, 'c', FN.MULE_PK, 'INVOKE'); pushC('c');
    mergeDiffBatch('selCc', 64 + 16, 'oe', 16, 6);

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_5, ...sb.ops);
  }

  // ========================================================================= Entry 123: P3_6 (51c: ZC Init/eqTau/SC/Trm)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), inpubP3bB(168B), a24] -> [p3_6_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'inpub', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['outMeB', 'deltaMeB'], 384, 'SPLIT', 264, 'SPLIT', 'DROP');
    const ZC_IC_BASE = IC_OFF.LAMBDA_LU;
    sb.roll('ic'); sb.op(1, 'icZc', ZC_IC_BASE, 'SPLIT', 'NIP', IC_OFF.R_SH - ZC_IC_BASE, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushE3, getBlobE3, sumRows, getEqRow, mergeDiffBatch} = mkEnvStk(sb);
    const getIcPk = (off, name) => { sb.pick('icZc'); sb.op(1, name, off - ZC_IC_BASE, HFN.GET_PK17, 'INVOKE'); };
    const getInpubPk = (idx, name) => { sb.pick('inpub'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };

    getIcPk(IC_OFF.ETA, 'eta1');
    sb.pick('eta1'); sb.op(1, 'eta2', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.pick('eta2'); sb.roll('eta1'); sb.op(2, 'eta3', FN.MULE_PK, 'INVOKE');
    sb.pick('eta2'); sb.op(1, 'eta4', 'DUP', FN.MULE_PK, 'INVOKE');

    getEqRow(rowAbs(98), 'selP98');
    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 16, 'cCl'); getBlobE3('oe', 19, 'cLm'); getIcPk(IC_OFF.LAMBDA_LU, 'lamLu');
    sb.op(4, ['t0', 't1', 't2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['lt0', 'lt1', 'lt2'], P3FN.E3_ADD, 'INVOKE');
    getIcPk(IC_OFF.KAPPA, 'kap'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    getBlobE3('deltaMeB', 0, 'hz'); getIcPk(IC_OFF.RHO_ZC, 'rhoZc');
    sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['zi0', 'zi1', 'zi2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP98'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 19, 'nLm');
    getInpubPk(4, 'sigCol'); sb.op(1, ['sc0', 'sc1', 'sc2'], FN.UNPK_SK, 'INVOKE');
    getBlobE3('deltaMeB', 0, 'hz'); sb.roll('eta2');
    sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['wi0', 'wi1', 'wi2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP98'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 22, 'n22'); sb.push('o0', 1); sb.push('o1', 0); sb.push('o2', 0);
    sb.roll('selP98'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    const pushEqTau = (perm, pairs) => {
      const selNm = `selE${perm}`;
      getEqRow(rowExit(perm), selNm);
      getBlobE3('oe', 64 + 22, 'nEqt');
      getBlobE3('oe', 22, 'cEqt');
      pairs.forEach(([omIdx, rIdx], k) => {
        getBlobE3('outMeB', omIdx, 'v'); getIcPk(IC_OFF.R_ZC + 24 * rIdx, 'rz');
        sb.op(4, ['f0', 'f1', 'f2'], P3FN.E3_EQ1, 'INVOKE');
        if (k === 0) sb.renameTop(3, ['p0', 'p1', 'p2']);
        else sb.op(6, ['p0', 'p1', 'p2'], AFN.E3_MUL, 'INVOKE');
      });
      sb.op(6, ['r0', 'r1', 'r2'], AFN.E3_MUL, 'INVOKE');
      sb.pick(selNm); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');
      return selNm;
    };
    const e98 = pushEqTau(98, [[3, 0], [6, 1]]);
    const e99 = pushEqTau(99, [[0, 2], [3, 3], [6, 4]]);
    const e100 = pushEqTau(100, [[0, 5], [3, 6], [6, 7]]);
    const e101 = pushEqTau(101, [[0, 8]]);
    sb.roll(e98); sb.roll(e99); sb.op(2, null, 'ADD');
    sb.roll(e100); sb.roll(e101); sb.op(3, 'selKeep99102', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    sumRows(P3_STATIC.keepColD, 'selKeepCol');
    sb.roll('selKeep99102'); sb.pick('selKeepCol'); sb.op(2, 'selKeepZcWh', HFN.ADD_PK, 'INVOKE');
    mergeDiffBatch('selKeepZcWh', 64 + 16, 'oe', 16, 6);

    // 9 ZC SC rounds — ZERO SUM_ROWS_D (accumulates sumSa, sumSbc directly in loop!) + 10-slot ring (c0 derived algebraically!)
    const zcTbl = Uint8Array.from(P3_STATIC.zcScPerms.flatMap((pa, rd) => [
      ...u16le(encRow(rowAbs(pa))), ...u16le(encRow(rowAbs(pa + 1))), ...u16le(encRow(rowAbs(pa + 2))), ...u16le(IC_OFF.R_ZC + 24 * rd - ZC_IC_BASE),
    ]));
    // 10 slots (30 items): slot 0 = r*sa (zw0..2), slots 1..9 = slots 2..10 (zw6..32)! Slot 1 (c0 = zw3..5) derived from sumSa - 2*zw0!
    const zcNames10 = [
      'zw0', 'zw1', 'zw2',
      ...Array.from({length: 27}, (_, k) => `zw${6 + k}`),
    ];
    sb.pick('icZc');
    const dZc = sb.depth('e4_0'); // items above e4_0 including icZc_copy
    for (const nm of zcNames10) sb.push(nm, 0);
    sb.push('sumSa', 0); sb.push('sumSbc', 0);
    sb.push('zcTbl', zcTbl);
    // Stack above e4_0: [..., icZc(33), ring30(32..3), sumSa(2), sumSbc(1), zcTbl(0)] (dZc + 33 items)
    sb.op(34, [...zcNames10, 'sumSa', 'sumSbc'],
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 8, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dZc + 33, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // sa
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dZc + 33, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // sb
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        dZc + 33, P3FN.EQ_ROW_D, 'INVOKE', 'TOALTSTACK', // sc
        B0, 'CAT', 'BIN2NUM',
        33, 'PICK', 'SWAP', HFN.GET_PK17, 'INVOKE', // r (icZc at 33!)
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [..., ring30(35..6), sumSa(5), sumSbc(4), r(3), sc(2), sb(1), sa(0)]
        // Accumulate sumSa += sa, sumSbc += sb + sc -> altstack during UPD_RING_N!
        'DUP', 6, 'ROLL', 'ADD', 'TOALTSTACK',               // alt:[sumSa'] | [sumSbc(4), r(3), sc(2), sb(1), sa(0)]
        'OVER', 3, 'PICK', 'ADD', 5, 'ROLL', 'ADD', 'TOALTSTACK', // alt:[sumSbc', sumSa'] | [ring30(33..4), r(3), sc(2), sb(1), sa(0)]
        3, 'PICK', 'DUP', FN.MULE_PK, 'INVOKE',              // r2: [..., r(4), sc(3), sb(2), sa(1), r2(0)]
        ...Array.from({length: 6}, (_, d) => [
          'DUP', 5 + d, 'PICK', HFN.SUB_PK, 'INVOKE', 'SWAP', 5 + d, 'PICK', FN.MULE_PK, 'INVOKE',
        ]).flat(),
        10, 'PICK', HFN.SUB_PK, 'INVOKE',                    // c8W: [..., r(10), sc(9), sb(8), sa(7), c2W(6)..c8W(0)]
        9, 'PICK', 'TOALTSTACK', 'DUP', 'TOALTSTACK',        // slot 10: [c8W, sc]
        8, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 9: [c8W, sb]
        7, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 8: [c7W, sb]
        6, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 7: [c6W, sb]
        5, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 6: [c5W, sb]
        4, 'PICK', 'TOALTSTACK', 'DUP', 'TOALTSTACK',        // slot 5: [c5W, sa]
        3, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 4: [c4W, sa]
        2, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 3: [c3W, sa]
        1, 'PICK', 'TOALTSTACK', 'TOALTSTACK',               // slot 2: [c2W, sa] -> stack: [r(3), sc(2), sb(1), sa(0)]
        'TOALTSTACK', '2DROP', 'FROMALTSTACK',               // [r(1), sa(0)] -> slot 0!
        30, P3FN.UPD_RING_N, 'INVOKE',
        ...Array(9).fill(['FROMALTSTACK', 'FROMALTSTACK', 30, P3FN.UPD_RING_N, 'INVOKE']).flat(),
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',              // [..., icZc(32), ring30(31..2), sumSa'(1), sumSbc'(0)]
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      ...Array(32).fill([FN.CANON17, 'INVOKE', 'TOALTSTACK']).flat(),
      'DROP', // drops icZc_copy
      ...Array(32).fill('FROMALTSTACK'),
    );
    // Derive selZcKeep = sumSa + sumSbc, selZcSbc = sumSbc, and c0 (zw3..5) = [sumSa, 0, 0] - 2*zw0..2!
    sb.pick('sumSa'); sb.pick('sumSbc'); sb.op(2, 'selZcKeep', HFN.ADD_PK, 'INVOKE');
    sb.roll('sumSbc'); sb.renameTop(1, ['selZcSbc']);
    sb.roll('sumSa'); sb.pick('zw0'); sb.op(2, 'zw3', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');
    sb.push(null, 0); sb.pick('zw1'); sb.op(2, 'zw4', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');
    sb.push(null, 0); sb.pick('zw2'); sb.op(2, 'zw5', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.SUB_PK, 'INVOKE');

    getBlobE3('oe', 64 + 16, 'nCl'); sb.pick('selZcKeep'); sb.op(4, ['z0', 'z1', 'z2'], P3FN.E3_SCALE_EF, 'INVOKE');
    getBlobE3('oe', 16, 'cCl'); sb.roll('selZcSbc'); sb.op(4, ['p0', 'p1', 'p2'], P3FN.E3_SCALE_EF, 'INVOKE');
    sb.op(6, ['z0', 'z1', 'z2'], P3FN.E3_SUB, 'INVOKE');
    const subZc = (slotIdx, emitX) => {
      sb.roll(`zw${3 * slotIdx}`); sb.roll(`zw${3 * slotIdx + 1}`); sb.roll(`zw${3 * slotIdx + 2}`);
      emitX();
      sb.op(6, ['p0', 'p1', 'p2'], AFN.E3_MUL, 'INVOKE');
      sb.roll('z0'); sb.roll('z1'); sb.roll('z2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
      sb.op(6, ['z0', 'z1', 'z2'], P3FN.E3_SUB, 'INVOKE');
    };
    subZc(0, () => getBlobE3('oe', 16, 'cCl'));
    subZc(1, () => getBlobE3('deltaMeB', 0, 'd0'));
    subZc(2, () => getBlobE3('deltaMeB', 3, 'd3'));
    subZc(3, () => getBlobE3('deltaMeB', 6, 'd6'));
    subZc(4, () => { sb.pick('deltaMeB'); sb.op(1, 'd9', 9 * 24, HFN.GET_PK17, 'INVOKE'); sb.pick('deltaMeB'); sb.op(1, 'd10', 10 * 24, HFN.GET_PK17, 'INVOKE'); sb.push('dz', 0); });
    subZc(5, () => { sb.push('dz0', 0); sb.push('dz1', 0); sb.pick('deltaMeB'); sb.op(1, 'dm0', 0, HFN.GET_PK17, 'INVOKE'); });
    subZc(6, () => getBlobE3('deltaMeB', 1, 'd1'));
    subZc(7, () => getBlobE3('deltaMeB', 4, 'd4'));
    subZc(8, () => getBlobE3('deltaMeB', 7, 'd7'));
    subZc(9, () => { sb.pick('deltaMeB'); sb.op(1, 'd10', 10 * 24, HFN.GET_PK17, 'INVOKE'); sb.push('dz1', 0); sb.push('dz2', 0); });
    subZc(10, () => { sb.push('dz0', 0); sb.pick('deltaMeB'); sb.op(1, 'dm0', 0, HFN.GET_PK17, 'INVOKE'); sb.pick('deltaMeB'); sb.op(1, 'dm1', 24, HFN.GET_PK17, 'INVOKE'); });
    pushE3('z0', 'z1', 'z2');

    sb.pick('selZcKeep'); sb.roll('selKeepCol'); sb.op(2, 'selKeepEqt', HFN.ADD_PK, 'INVOKE');
    mergeDiffBatch('selZcKeep', 64 + 19, 'oe', 19, 3);
    mergeDiffBatch('selKeepEqt', 64 + 22, 'oe', 22, 3);

    getEqRow(rowAbs(148), 'selP148');
    getBlobE3('oe', 16, 'cCl');
    getBlobE3('oe', 22, 'cEqt'); getInpubPk(0, 'airV'); sb.op(4, ['t0', 't1', 't2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    getIcPk(IC_OFF.KAPPA, 'kap'); getInpubPk(2, 'eqLu'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    getInpubPk(1, 'leafV'); sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(1, ['zc0', 'zc1', 'zc2'], FN.UNPK_SK, 'INVOKE');
    sb.op(6, ['e0', 'e1', 'e2'], P3FN.E3_ADD, 'INVOKE');
    getBlobE3('deltaMeB', 6, 'vgz'); getIcPk(IC_OFF.RHO_ZC, 'rhoZc'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['ex0', 'ex1', 'ex2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP148'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 16, 'nCl');
    getInpubPk(5, 'sigN'); sb.op(1, ['sn0', 'sn1', 'sn2'], FN.UNPK_SK, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'hl0', 9 * 24, HFN.GET_PK17, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'hl1', 10 * 24, HFN.GET_PK17, 'INVOKE');
    sb.push('hl2', 0);
    getIcPk(IC_OFF.RHO_SH, 'rhoSh'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['sh0', 'sh1', 'sh2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP148'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 19, 'nLm');
    getBlobE3('oe', 19, 'cLm');
    getBlobE3('deltaMeB', 6, 'vgz'); sb.roll('eta3'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['u0', 'u1', 'u2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'hl0', 9 * 24, HFN.GET_PK17, 'INVOKE');
    sb.pick('deltaMeB'); sb.op(1, 'hl1', 10 * 24, HFN.GET_PK17, 'INVOKE');
    sb.push('hl2', 0);
    sb.pick('eta4'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['wu0', 'wu1', 'wu2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('selP148'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getEqRow(rowAbs(149), 'selP149');
    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 16, 'cCl');
    sb.push('hh0', 0); sb.push('hh1', 0); sb.pick('deltaMeB'); sb.op(1, 'hh2', 0, HFN.GET_PK17, 'INVOKE');
    getIcPk(IC_OFF.RHO_SH, 'rhoSh'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP149'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 19, 'nLm');
    getBlobE3('oe', 19, 'cLm');
    sb.push('hh0', 0); sb.push('hh1', 0); sb.pick('deltaMeB'); sb.op(1, 'hh2', 0, HFN.GET_PK17, 'INVOKE');
    sb.roll('eta4'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('selP149'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_6, ...sb.ops);
  }

  // ========================================================================= Entry 124: P3_7 (21c: SH/WHIR)
  // Stack in: [oe(2304B), preEq37(888B), preOutMe(912B), ic(5069B), inpubP3bB(168B), a24] -> [p3_7_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'preOutMe', 'ic', 'inpub', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    sb.roll('preOutMe'); sb.op(1, ['deltaMeB', 'deltaCurB'], 384, 'SPLIT', 'NIP', 264, 'SPLIT');
    const WH_IC_BASE = IC_OFF.ALPHAS0;
    sb.roll('ic'); sb.op(1, 'icWh', WH_IC_BASE, 'SPLIT', 'NIP', IC_OFF.COL_EVAL - WH_IC_BASE, 'SPLIT', 'DROP');
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushE3, getBlobE3, sumRows, getEqRow, mergeDiffBatch} = mkEnvStk(sb);
    const getIcPk = (off, name) => { sb.pick('icWh'); sb.op(1, name, off - WH_IC_BASE, HFN.GET_PK17, 'INVOKE'); };
    const getInpubPk = (idx, name) => { sb.pick('inpub'); sb.op(1, name, idx * 24, HFN.GET_PK17, 'INVOKE'); };

    getIcPk(IC_OFF.ETA, 'eta1');
    sb.pick('eta1'); sb.op(1, 'eta2', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.roll('eta2'); sb.op(1, 'eta4', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.roll('eta4'); sb.pick('eta1'); sb.op(2, 'eta5', FN.MULE_PK, 'INVOKE');

    const deg2MeTbl = Uint8Array.from([
      ...Array.from({length: 9}, (_, rd) => [...u16le(encRow(rowAbs(150 + rd))), ...u16le(IC_OFF.R_SH + 24 * rd - WH_IC_BASE)]),
      ...Array.from({length: 4}, (_, s) => [...u16le(encRow(rowAbs(185 + s))), ...u16le(IC_OFF.ALPHAS_FIN + 24 * (1 + s) - WH_IC_BASE)]),
    ].flat());
    const deg2CurTbl = Uint8Array.from([
      ...Array.from({length: 6}, (_, s) => [...u16le(encRow(rowAbs(160 + s))), ...u16le(IC_OFF.ALPHAS0 + 24 * s - WH_IC_BASE)]),
      ...Array.from({length: 5}, (_, s) => [...u16le(encRow(rowAbs(170 + s))), ...u16le(IC_OFF.ALPHAS1 + 24 * s - WH_IC_BASE)]),
    ].flat());
    // DEG2_ACC expects eq37 directly below [icWh, tbl]! Roll live top vars onto altstack around DEG2_ACC!
    const evalDeg2Group = (tbl, dB, outPfx, extraLive = []) => {
      const live = ['deltaMeB', 'deltaCurB', 'icWh', 'a1', 'acc', 'eta1', 'eta5', ...extraLive];
      sb.pick('icWh'); sb.push(null, tbl);
      for (const nm of live) sb.roll(nm);
      sb.op(live.length, [], ...Array(live.length).fill('TOALTSTACK'));
      sb.op(2, ['sS', 'wr0', 'wr1', 'wr2', 'wc0', 'wc1', 'wc2', 'wq0', 'wq1', 'wq2'], P3FN.DEG2_ACC, 'INVOKE');
      sb.op(0, [...live], ...Array(live.length).fill('FROMALTSTACK'));
      getBlobE3('oe', 64 + 16, 'nCl'); sb.roll('sS'); sb.op(4, ['g0', 'g1', 'g2'], P3FN.E3_SCALE_EF, 'INVOKE');
      for (const [p, getX] of [['wr', () => getBlobE3('oe', 16, 'x')], ['wc', () => getBlobE3(dB, 0, 'x')], ['wq', () => getBlobE3(dB, 3, 'x')]]) {
        sb.roll(`${p}0`); sb.roll(`${p}1`); sb.roll(`${p}2`); getX();
        sb.op(6, ['p0', 'p1', 'p2'], AFN.E3_MUL, 'INVOKE');
        sb.roll('g0'); sb.roll('g1'); sb.roll('g2'); sb.roll('p0'); sb.roll('p1'); sb.roll('p2');
        sb.op(6, ['g0', 'g1', 'g2'], P3FN.E3_SUB, 'INVOKE');
      }
      sb.renameTop(3, [`${outPfx}0`, `${outPfx}1`, `${outPfx}2`]);
    };
    evalDeg2Group(deg2MeTbl, 'deltaMeB', 'dm');
    evalDeg2Group(deg2CurTbl, 'deltaCurB', 'dc', ['dm0', 'dm1', 'dm2']);
    sb.op(6, ['d2_0', 'd2_1', 'd2_2'], P3FN.E3_ADD, 'INVOKE');

    getEqRow(rowAbs(183), 's183'); getEqRow(rowAbs(184), 's184');
    getIcPk(IC_OFF.ALPHAS_FIN, 'af0');
    sb.pick('af0'); sb.op(1, 'c0W0', 'DUP', HFN.ADD_PK, 'INVOKE', HFN.ONE_M_PK, 'INVOKE');
    sb.pick('af0'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE'); sb.pick('af0'); sb.op(2, 'c2W0', HFN.SUB_PK, 'INVOKE');
    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 16, 'cCl'); sb.roll('af0'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    getBlobE3('deltaMeB', 8, 'd8'); sb.roll('c0W0'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['u0', 'u1', 'u2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('s183'); sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    sb.roll('d2_0'); sb.roll('d2_1'); sb.roll('d2_2'); sb.roll('t0'); sb.roll('t1'); sb.roll('t2');
    sb.op(6, ['d2_0', 'd2_1', 'd2_2'], P3FN.E3_ADD, 'INVOKE');
    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 16, 'cCl');
    getBlobE3('deltaMeB', 0, 'd0'); sb.roll('c2W0'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['u0', 'u1', 'u2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('s184'); sb.op(7, ['t0', 't1', 't2'], P3FN.E3_SUB_SC, 'INVOKE');
    sb.roll('d2_0'); sb.roll('d2_1'); sb.roll('d2_2'); sb.roll('t0'); sb.roll('t1'); sb.roll('t2');
    sb.op(6, ['d2_0', 'd2_1', 'd2_2'], P3FN.E3_ADD, 'INVOKE');
    pushE3('d2_0', 'd2_1', 'd2_2');

    sumRows(P3_STATIC.shAllD, 'selShAll');
    mergeDiffBatch('selShAll', 64 + 19, 'oe', 19, 3);

    getEqRow(rowAbs(159), 'selP159');
    getBlobE3('oe', 16, 'cCl');
    getBlobE3('deltaMeB', 0, 'ss'); getInpubPk(3, 'tSh'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    getBlobE3('deltaMeB', 3, 'vgs'); getIcPk(IC_OFF.RHO_SH, 'rhoSh'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['ex0', 'ex1', 'ex2'], P3FN.E3_ADD, 'INVOKE');
    sb.pick('selP159'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 19, 'cLm');
    getBlobE3('deltaMeB', 0, 'ss'); sb.roll('eta1'); sb.op(4, ['a0', 'a1', 'a2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['u0', 'u1', 'u2'], P3FN.E3_ADD, 'INVOKE');
    getBlobE3('deltaMeB', 3, 'vgs'); sb.roll('eta5'); sb.op(4, ['b0', 'b1', 'b2'], P3FN.E3_IN_MUL_PK, 'INVOKE');
    sb.op(6, ['wi0', 'wi1', 'wi2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('selP159'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    getEqRow(rowAbs(166), 'selP166');
    getBlobE3('oe', 64 + 16, 'nCl');
    getBlobE3('oe', 16, 'cCl');
    getIcPk(IC_OFF.GAMMA_0, 'g0'); getIcPk(IC_OFF.OOD_Y1, 'oy1'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    getIcPk(IC_OFF.SUM_S0, 'ss0'); sb.op(2, null, HFN.ADD_PK, 'INVOKE');
    sb.op(1, ['rc0', 'rc1', 'rc2'], FN.UNPK_SK, 'INVOKE');
    sb.op(6, ['r0', 'r1', 'r2'], P3FN.E3_ADD, 'INVOKE');
    sb.roll('selP166'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    sumRows(P3_STATIC.keepWhD, 'selKeepWh');
    mergeDiffBatch('selKeepWh', 64 + 16, 'oe', 16, 3);

    getEqRow(rowExit(188), 'selE188');
    getBlobE3('oe', 16, 'cCl');
    getInpubPk(6, 'wff'); sb.op(1, ['w0', 'w1', 'w2'], FN.UNPK_SK, 'INVOKE');
    sb.roll('selE188'); sb.op(7, ['c0', 'c1', 'c2'], P3FN.E3_SUB_SC, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_7, ...sb.ops);
  }

  // ========================================================================= Entry 125: P3_8 (33c: PoW/qIdx/Limbs)
  // Stack in: [oe(2304B), preEq37(888B), ic(5069B), a24] -> [p3_8_24B]
  {
    const sb = new StackBuilder(['oe', 'preEq37', 'ic', 'a24']);
    sb.roll('preEq37'); sb.op(1, EQ37_NAMES, P3FN.UNPK_EQ37, 'INVOKE');
    const WH_IC_BASE = IC_OFF.ALPHAS0;
    sb.pick('ic'); sb.op(1, 'icWh', WH_IC_BASE, 'SPLIT', 'NIP', IC_OFF.ALPHAS_FIN - WH_IC_BASE, 'SPLIT', 'DROP');
    sb.roll('ic'); sb.op(1, 'icQ', IC_OFF.Q0_IDX, 'SPLIT', 'NIP');
    sb.pick('oe'); sb.op(1, 'oe11', 11 * 24, 'SPLIT', 'DROP'); // 264B instead of 2304B!
    sb.roll('a24'); sb.op(1, 'a1', AFN.PK24_17, 'INVOKE');
    sb.push('acc', 0);
    const {pushC, pushE3, getOE, getBlobE3, sumRows, getEqRow} = mkEnvStk(sb);

    sumRows(P3_STATIC.powFold0D, 'sF0');
    sumRows(P3_STATIC.powFold1D, 'sF1');
    getEqRow(P3_STATIC.powQp0Row, 'sQ0');
    getEqRow(P3_STATIC.powQp1Row, 'sQ1');
    sumRows(P3_STATIC.qidxAllD, 'sQi');

    sb.pick('sF0'); sb.pick('sF1'); sb.pick('sQ0'); sb.pick('sQ1'); sb.pick('sQi');
    sb.op(5, 'selRcAll', 'ADD', 'ADD', 'ADD', 'ADD', FN.CANON17, 'INVOKE');

    sb.pick('sF0'); sb.op(1, null, innerCfg.foldPow[0], 'LSHIFTNUM');
    sb.pick('sF1'); sb.op(2, null, innerCfg.foldPow[1], 'LSHIFTNUM', 'ADD');
    sb.pick('sQ0'); sb.op(2, null, innerCfg.queryPow[0], 'LSHIFTNUM', 'ADD');
    sb.pick('sQ1'); sb.op(2, null, innerCfg.queryPow[1], 'LSHIFTNUM', 'ADD');
    sb.pick('sQi'); sb.op(2, 'pow2BitsW', 20, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');

    sb.pick('sF0'); sb.pick('sF1'); sb.op(2, 'alphaChkS', HFN.ADD_PK, 'INVOKE');
    const alphaTbl = Uint8Array.from([
      ...P3_STATIC.powFold0Rows.map((row, s) => [...u16le(encRow(row)), ...u16le(IC_OFF.ALPHAS0 + 24 * s - WH_IC_BASE)]),
      ...P3_STATIC.powFold1Rows.map((row, s) => [...u16le(encRow(row)), ...u16le(IC_OFF.ALPHAS1 + 24 * s - WH_IC_BASE)]),
    ].flat());
    sb.roll('icWh');
    const dAl = sb.depth('e4_0'); // includes icWh
    sb.push('av0', 0); sb.push('av1', 0); sb.push('av2', 0); sb.push('atbl', alphaTbl);
    // Stack above e4_0: [..., icWh(4), av0..2(3..1), atbl(0)] (dAl + 4 items)
    sb.op(5, ['av0', 'av1', 'av2'],
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 4, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', B0, 'CAT', 'BIN2NUM', 'SWAP', B0, 'CAT', 'BIN2NUM', // [..., icWh(5), av0..2(4..2), icOff(1), encRow(0)]
        dAl + 4, P3FN.EQ_ROW_D, 'INVOKE', // [..., icWh(5), av0..2(4..2), icOff(1), s(0)]
        'SWAP', 5, 'PICK', 'SWAP', 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
        3, 'ROLL',
        P3FN.E3_ADD_IN, 'INVOKE',
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK', FN.CANON17, 'INVOKE', 'TOALTSTACK',
      'DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    getBlobE3('oe', 1, 'c1'); sb.roll('alphaChkS'); sb.op(4, ['l0', 'l1', 'l2'], P3FN.E3_SCALE_EF, 'INVOKE');
    sb.roll('av0'); sb.roll('av1'); sb.roll('av2');
    sb.op(6, ['c0', 'c1', 'c2'], P3FN.E3_SUB, 'INVOKE'); pushE3('c0', 'c1', 'c2');

    const qSegTbl = Uint8Array.from([
      [30 * 256 + 188, 1, 10, 0],
      [30 * 256 + 203, 0, 11, 30],
      [30 * 256 + 219, 0, 2, 63],
      [31 * 256 + 117, 1, 10, IC_OFF.Q1_IDX - IC_OFF.Q0_IDX],
      [31 * 256 + 133, 0, 6, IC_OFF.Q1_IDX - IC_OFF.Q0_IDX + 30],
    ].flatMap(([r0, l0, cnt, off]) => [...u16le(encRow(r0)), l0, cnt, ...u16le(off)]));
    sb.pick('sF0'); sb.pick('sF1'); sb.pick('sQ0'); sb.pick('sQ1');
    sb.op(4, null, 'ADD', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    getOE(0); sb.op(2, 'targetW', FN.MULE_PK, 'INVOKE');
    sb.push('qidxW', 0);

    sb.roll('icQ'); sb.roll('oe11'); sb.roll('targetW'); sb.roll('qidxW');
    const dQs = sb.depth('e4_0'); // includes icQ, oe11, targetW, qidxW
    sb.push('qSeg', qSegTbl);
    // Inside inner loop: [..., icQ(7), oe11(6), targetW(5), qidxW(4), row(3), lane(2), cnt(1), icOff(0)] -> dQs + 4 items above e4_0!
    sb.op(5, ['targetW', 'qidxW'],
      'TOALTSTACK',
      'BEGIN',
        'FROMALTSTACK', 6, 'SPLIT', 'TOALTSTACK',
        2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        'SWAP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        'SWAP', 1, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM',
        'SWAP', B0, 'CAT', 'BIN2NUM',
        'BEGIN',
          3, 'PICK', dQs + 4, P3FN.EQ_ROW_D, 'INVOKE', // [..., icQ(8), oe11(7), targetW(6), qidxW(5), row(4), lane(3), cnt(2), icOff(1), s(0)]
          'DUP', 8, 'PICK', 5, 'PICK', 24, 'MUL', HFN.GET_PK17, 'INVOKE', HFN.MULE_RAW, 'INVOKE',
          7, 'ROLL', 'ADD', 'TOALTSTACK',
          7, 'PICK', 2, 'PICK', 'SPLIT', 'NIP', 3, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 'MUL',
          5, 'ROLL', 'ADD',
          'FROMALTSTACK', 'SWAP',
          5, 'ROLL', '1ADD', 5, 'ROLL', '1ADD', 5, 'ROLL', '1SUB', 5, 'ROLL', 3, 'ADD',
          'OVER', 'NOT',
        'UNTIL',
        '2DROP', '2DROP',
        // Canonicalize targetW after each segment (at most 11 MULE_RAW terms: 11*7*P^2 < 2^135 < 2^136 -> zero slot overflow!)
        'SWAP', FN.CANON17, 'INVOKE', 'SWAP',
        'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'FROMALTSTACK', 'DROP',
      FN.CANON17, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK',
      '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
    );

    // Helper polynomial: d*(d-1)*(d-2)*(d-3) = u*(u+2) where u = d*(d-3).
    // Since d is canonical (< P), d + (P - 3) has limb0 < 2*P (< 2^65) and limbs 1,2 < P,
    // so Kronecker slots in MULE_PK stay <= 18*P^2 < 2^133 << 2^136 (zero carry overflow!).
    // Similarly u canonical => u + 2 has limb0 <= P + 1 < 2^64. ZERO SUB_PK / CANON17 needed!
    const deg4RangeOps = [
      'DUP', P - 3n, 'ADD', FN.MULE_PK, 'INVOKE',
      'DUP', 2, 'ADD', FN.MULE_PK, 'INVOKE',
    ];

    sb.push('top32Val', 0);
    sb.pick('a1'); sb.push('bAcc', 0); sb.renameTop(2, ['ba', 'bAcc']);
    for (let k = 0; k < 16; k++) {
      getOE(32 + k, 'dk');
      sb.roll('top32Val'); sb.pick('dk');
      if (k > 0) sb.op(2, 'top32Val', 2 * k, 'LSHIFTNUM', 'ADD');
      else sb.op(2, 'top32Val', 'ADD');
      sb.roll('dk');
      sb.op(1, 'dRng', ...deg4RangeOps);
      sb.roll('ba'); sb.roll('bAcc'); sb.roll('dRng'); sb.op(3, ['ba', 'bAcc'], AFN.H_STEP, 'INVOKE');
    }
    sb.drop('ba');
    sb.roll('top32Val'); sb.op(1, 'top32Val', FN.CANON17, 'INVOKE');
    sb.pick('a1'); sb.op(1, 'aPow', 16, AFN.POW_PK, 'INVOKE');
    sb.roll('a1'); sb.roll('acc'); sb.pick('selRcAll'); sb.roll('bAcc'); sb.roll('aPow');
    sb.op(5, ['a1', 'acc'], AFN.MERGE_BATCH, 'INVOKE');

    const groups = [
      {nm: 'sF0', full2b: (32 - innerCfg.foldPow[0]) >> 1},
      {nm: 'sF1', full2b: (32 - innerCfg.foldPow[1]) >> 1},
      {nm: 'sQ0', full2b: (32 - innerCfg.queryPow[0]) >> 1},
      {nm: 'sQ1', full2b: (32 - innerCfg.queryPow[1]) >> 1},
      {nm: 'sQi', full2b: 6},
    ];
    const emitSumSel = (list) => {
      if (list.length === 0) { sb.push(null, 0); return; }
      if (list.length === 5) { sb.pick('selRcAll'); return; }
      sb.pick(list[0]);
      for (let i = 1; i < list.length; i++) { sb.pick(list[i]); sb.op(2, null, 'ADD'); }
      if (list.length > 1) sb.op(1, null, FN.CANON17, 'INVOKE');
    };

    sb.push('midVal', 0);
    for (let k = 0; k < 12; k++) {
      const m2b = groups.filter((g) => k < g.full2b).map((g) => g.nm);
      const m0 = groups.filter((g) => k >= g.full2b).map((g) => g.nm);
      getOE(48 + k, 'dk');
      sb.roll('midVal'); sb.pick('dk');
      if (k > 0) sb.op(2, 'midVal', 2 * k, 'LSHIFTNUM', 'ADD');
      else sb.op(2, 'midVal', 'ADD');
      if (m2b.length === 0) {
        sb.roll('dk'); emitSumSel(m0); sb.op(2, 'cm', FN.MULE_PK, 'INVOKE'); pushC('cm');
      } else if (m0.length === 0) {
        sb.roll('dk');
        sb.op(1, null, ...deg4RangeOps);
        emitSumSel(m2b); sb.op(2, 'cm', FN.MULE_PK, 'INVOKE'); pushC('cm');
      } else {
        sb.pick('dk');
        sb.op(1, null, ...deg4RangeOps);
        emitSumSel(m2b); sb.op(2, 't2', HFN.MULE_RAW, 'INVOKE');
        sb.roll('dk'); emitSumSel(m0); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
        sb.roll('t2'); sb.op(2, 'cm', 'ADD', FN.CANON17, 'INVOKE'); pushC('cm');
      }
    }
    sb.roll('midVal'); sb.op(1, 'midVal', FN.CANON17, 'INVOKE');

    sb.roll('pow2BitsW'); sb.roll('midVal'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.roll('qidxW'); sb.op(2, 'loPartW', 'ADD', FN.CANON17, 'INVOKE');
    sb.roll('targetW');
    sb.roll('selRcAll'); sb.pick('top32Val'); sb.op(1, null, 32, 'LSHIFTNUM', FN.CANON17, 'INVOKE');
    sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    sb.pick('loPartW'); sb.op(2, 'cRec', HFN.SUB_PK, 'INVOKE'); pushC('cRec');
    sb.push(null, 0xffffffffn); sb.roll('top32Val'); sb.op(2, null, HFN.SUB_PK, 'INVOKE');
    getOE(60); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(1, null, HFN.ONE_M_PK, 'INVOKE');
    sb.roll('loPartW'); sb.op(2, 'cGrd', FN.MULE_PK, 'INVOKE'); pushC('cGrd');

    sb.roll('acc'); sb.op(1, [], HFN.PK17_TO_24, 'INVOKE', 'TOALTSTACK');
    sb.ops.push(...dropN(sb.frame.length), 'FROMALTSTACK');
    def(entryP3_8, ...sb.ops);
  }

  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([
    ...rangeIds(0, 97), ...rangeIds(-79, -2), 126, 127,
    ...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS,
    ...Object.values(P3FN), ...reservedIds,
    entryP3_5, entryP3_6, entryP3_7, entryP3_8,
    122, 123, 124, 125,
  ]);
  const frozenOrigIds = new Set(Object.values(P3FN));
  return compactProgram(raw, {pinnedIds, frozenOrigIds, maxOutlines: 120, minSave: 2, skipLoops: true}).bytecode;
}
