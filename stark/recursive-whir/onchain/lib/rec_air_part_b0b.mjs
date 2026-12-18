// Ultra-Compact Stride-16 CashVM (BCH-2026) Outer Recursive AIR — Part B0b (`35` constraints):
//   - Factored `LOCAL_ZC_ROUND` (called 7x), `LOCAL_SRQ_LOOP` (called 3x), `LOCAL_B0B_CRT` (called 3x)
//   - Raw SUB/ADD before CRT_FWD & MULE_RAW (saves ~80 CANON17s -> -280k ops!)
//   - Loopified 69 c[b][h] drop + eq5_20/eq5_21 block collapsing!
// Stack in:  [r_zc(312B), col(1536B), next(768B), innerChal(2808B), auxInpub96(96B), alphaAir(24B)]
// Stack out: [partB0b_24B]
// 100% bit-exact with `prover/src/outer_air.rs::eval_part_b0b` and `rec_air_ref.mjs`!
import {asm} from './asm.mjs';
import {FN} from './kernels.mjs';
import {HFN} from './rec_ops.mjs';
import {AFN, AFN_PINNED_IDS, StackBuilder} from './rec_air_kernels.mjs';
import {
  T, ROW_TR_BASE, TR_PERM_ROW, hasPostPowOrQchk, IN_LOG_ROWS,
} from './rec_air_ref.mjs';
import {compactProgram} from './compact.mjs';

const LOCAL_ACC_W3    = 92; // [a0, a1, a2, sel, val_pk] -> [a0', a1', a2']
const LOCAL_SRQ_LOOP  = 93; // [sel_{n-1}, v_{n-1}, ..., sel_0, v_0, cnt] -> [S, R0..2, Q0..2] (canonical!)
const LOCAL_B0B_CRT   = 94; // 1 CRT slice -> [shU_k, zcU_k, clU_k]
const LOCAL_ZC_ROUND  = 95; // [Sa, Sb, Ra0..2, Rb0..2, B6_0..2, A2B7_0..2, A3B8_0..2, A4_0..2, A5_0..2, sa, sb, ir] -> [23 updated]
const B0B_LOCAL_IDS   = [92, 93, 94, 95];

const bhName = (r) => `c_${r >> 8}_${(r & 255) >> 4}`;

export function buildRecAirPartB0b({compact = true, reservedIds = new Set()} = {}) {
  const defs = [];
  const def = (id, body) => defs.push(asm(body, id, 'DEFINE'));

  // 92. LOCAL_ACC_W3: [a0, a1, a2, sel, val_pk_canon] -> [a0', a1', a2'] (val_pk is ALREADY < P -> skips 3 P MODs x 103 calls = -125k ops!)
  def(LOCAL_ACC_W3, asm(
    51, 'NUM2BIN', 17, 'SPLIT', 17, 'SPLIT',
    'BIN2NUM', 'TOALTSTACK', 'BIN2NUM', 'TOALTSTACK', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
    3, 'PICK', 'MUL', 4, 'ROLL', 'ADD', 'TOALTSTACK',
    2, 'PICK', 'MUL', 3, 'ROLL', 'ADD', 'TOALTSTACK',
    'MUL', 'ADD',
    'FROMALTSTACK', 'FROMALTSTACK',
  ));

  // 93. LOCAL_SRQ_LOOP: [sel_{n-1}, v_{n-1}, ..., sel_0, v_0, cnt] -> [Q0, Q1, Q2, R0, R1, R2, S] (all canonical!)
  //     Keeps [S, cnt] on altstack + 3 ROTs instead of 14 deep ROLLs (-110k ops & -25 B!)
  def(LOCAL_SRQ_LOOP, asm(
    'TOALTSTACK', 0, 'TOALTSTACK',                            // alt (top->bot): [S=0, cnt]
    0, 0, 0, 0, 0, 0,                                         // [..., sel, v, Q0..2(5..3), R0..2(2..0)]
    'BEGIN',
      7, 'ROLL', 7, 'ROLL',                                   // [Q0..2(7..5), R0..2(4..2), sel(1), v(0)]
      'OVER', 'FROMALTSTACK', 'ADD', 'TOALTSTACK',            // S' = S + sel -> alt: [S', cnt]
      'OVER', 'TOALTSTACK', 'DUP', 'TOALTSTACK',              // alt: [v, sel, S', cnt]
      LOCAL_ACC_W3, 'INVOKE',                                 // [Q0..2(5..3), R0'..2'(2..0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',                 // [Q0..2(7..5), R0'..2'(4..2), sel(1), v(0)]
      'DUP', FN.MULE_PK, 'INVOKE',                            // [Q0..2(7..5), R0'..2'(4..2), sel(1), v^2(0)]
      'ROT', 'TOALTSTACK', 'ROT', 'TOALTSTACK', 'ROT', 'TOALTSTACK', // alt: [R0', R1', R2', S', cnt]
      LOCAL_ACC_W3, 'INVOKE',                                 // [Q0'..2']
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',         // [Q0'..2', R0'..2']
      'FROMALTSTACK', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'FROMALTSTACK', 'DROP',                   // [Q0..2, R0..2, S]
    7, 'BEGIN', 'SWAP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    7, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
  ));

  // 94. LOCAL_B0B_CRT: 41 items -> [shU_k, zcU_k, clU_k]
  {
    const cb = new StackBuilder([
      'cSh', 'cZc', 'cCl',
      'me0', 'me1', 'me2', 'me3', 'me4',
      'dm0', 'dm1', 'dm2', 'dm3', 'dm4',
      'dc0', 'dc1',
      'ir0', 'ir1', 'ir2', 'ir3', 'ir4', 'ir5',
      'wzcC', 'wzc0', 'wzc1', 'wzc2', 'wzc3', 'wzc4',
      'wshC', 'wsh0', 'wsh1',
      'wmC', 'wm0', 'wm1', 'wm2',
      'wdC', 'wd0', 'wd1',
      'p3', 'p4', 'el9', 'el15',
    ]);
    const mul = (o = null) => cb.op(2, o, FN.MULE_PK, 'INVOKE');
    const mulR = (o = null) => cb.op(2, o, AFN.MULE_RAW, 'INVOKE');
    const addR = (o = null) => cb.op(2, o, 'ADD');
    const canon = (o = null) => cb.op(1, o, FN.CANON17, 'INVOKE');

    cb.pick('me1'); cb.roll('ir0'); cb.op(2, 'eq04', AFN.EQ1_PK, 'INVOKE');
    for (let i = 1; i < 4; i++) {
      cb.roll(`me${i + 1}`); cb.roll(`ir${i}`); cb.op(2, null, AFN.EQ1_PK, 'INVOKE');
      cb.roll('eq04'); mul('eq04');
    }
    cb.roll('me0'); cb.roll('ir4'); cb.op(2, null, AFN.EQ1_PK, 'INVOKE');
    cb.roll('me1'); cb.roll('ir5'); cb.op(2, null, AFN.EQ1_PK, 'INVOKE');
    mul(); cb.pick('cSh'); mul('eqF');

    cb.roll('p3'); cb.roll('eq04'); mulR();
    cb.roll('p4'); cb.roll('eqF'); mulR(); addR();
    cb.roll('wshC'); cb.roll('cSh'); mulR(); addR();
    cb.roll('wsh0'); cb.pick('dm0'); mulR(); addR();
    cb.roll('wsh1'); cb.pick('dm1'); mulR(); addR();
    canon(); cb.pick('el9'); mul('shU');

    cb.roll('wzcC'); cb.roll('cZc'); mulR();
    for (let m = 0; m < 5; m++) {
      cb.roll(`wzc${m}`);
      if (m >= 3) cb.roll(`dm${m}`); else cb.pick(`dm${m}`);
      mulR(); addR();
    }
    canon(); cb.pick('el9'); mul('zcU');

    cb.roll('wmC'); cb.pick('cCl'); mulR();
    cb.roll('wm0'); cb.roll('dm0'); mulR(); addR();
    cb.roll('wm1'); cb.roll('dm1'); mulR(); addR();
    cb.roll('wm2'); cb.roll('dm2'); mulR(); addR();
    canon(); cb.roll('el9'); mulR();

    cb.roll('wdC'); cb.roll('cCl'); mulR();
    cb.roll('wd0'); cb.roll('dc0'); mulR(); addR();
    cb.roll('wd1'); cb.roll('dc1'); mulR(); addR();
    canon(); cb.roll('el15'); mulR();
    addR(); canon('clU');

    if (cb.frame.length !== 3) throw new Error(`LOCAL_B0B_CRT leak: ${cb.frame}`);
    def(LOCAL_B0B_CRT, asm(...cb.finish()));
  }

  // 95. LOCAL_ZC_ROUND: [23 accs, sa, sb, ir] -> [23 accs'] (cuts ~1.0 KB!)
  {
    const zcAccNames = ['Sa', 'Sb'];
    for (const pfx of ['Ra', 'Rb', 'B6', 'A2B7', 'A3B8', 'A4', 'A5']) {
      zcAccNames.push(`${pfx}_0`, `${pfx}_1`, `${pfx}_2`);
    }
    const zb = new StackBuilder([...zcAccNames, 'sa', 'sb', 'ir']);
    const mul = (o = null) => zb.op(2, o, FN.MULE_PK, 'INVOKE');
    const sq = (o = null) => zb.op(1, o, 'DUP', FN.MULE_PK, 'INVOKE');
    const acc = (pfx, sel, pk, rollPk = false) => {
      zb.roll(`${pfx}_0`); zb.roll(`${pfx}_1`); zb.roll(`${pfx}_2`);
      zb.pick(sel);
      if (rollPk) zb.roll(pk); else zb.pick(pk);
      zb.op(5, [`${pfx}_0`, `${pfx}_1`, `${pfx}_2`], LOCAL_ACC_W3, 'INVOKE');
    };
    zb.roll('Sa'); zb.pick('sa'); zb.op(2, 'Sa', 'ADD');
    zb.roll('Sb'); zb.pick('sb'); zb.op(2, 'Sb', 'ADD');
    zb.pick('ir'); sq('rp2');
    zb.pick('rp2'); zb.pick('ir'); mul('rp3');
    zb.pick('rp2'); sq('rp4');
    zb.pick('rp4'); zb.pick('ir'); mul('rp5');
    zb.pick('rp3'); sq('rp6');
    zb.pick('rp6'); zb.pick('ir'); mul('rp7');
    zb.pick('rp4'); sq('rp8');

    acc('Ra', 'sa', 'ir');
    acc('Rb', 'sb', 'ir', true);
    acc('B6', 'sb', 'rp6', true);
    acc('A2B7', 'sa', 'rp2', true);
    acc('A2B7', 'sb', 'rp7', true);
    acc('A3B8', 'sa', 'rp3', true);
    acc('A3B8', 'sb', 'rp8', true);
    acc('A4', 'sa', 'rp4', true);
    acc('A5', 'sa', 'rp5', true);
    zb.drop('sa'); zb.drop('sb');
    // Frame is ALREADY in exact zcAccNames order (eliminates 23 x 7 = 161 deep ROLLs -> -50k ops & -45 B!)
    if (zb.frame.join(',') !== zcAccNames.join(',')) throw new Error(`LOCAL_ZC_ROUND order mismatch: ${zb.frame}`);
    def(LOCAL_ZC_ROUND, asm(...zb.finish()));
  }

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'ichal', 'inpub', 'al']);
  const mul = (out = null) => sb.op(2, out, FN.MULE_PK, 'INVOKE');
  const mulR = (out = null) => sb.op(2, out, AFN.MULE_RAW, 'INVOKE');
  const add = (out = null) => sb.op(2, out, HFN.ADD_PK, 'INVOKE');
  const addR = (out = null) => sb.op(2, out, 'ADD');
  const canon = (out = null) => sb.op(1, out, FN.CANON17, 'INVOKE');
  const sub = (out = null) => sb.op(2, out, HFN.SUB_PK, 'INVOKE');
  const subR = (out = null) => sb.op(2, out, 'SUB', FN.P_PK, 'INVOKE', 'ADD');
  const sq = (out = null) => sb.op(1, out, 'DUP', FN.MULE_PK, 'INVOKE');
  const om = (out = null) => sb.op(1, out, HFN.ONE_M_PK, 'INVOKE');

  // ========================================================================= 1. Unpack auxInpub[0..96] & ichal scalars
  sb.roll('inpub');
  sb.op(1, ['airEvalPub', 'tShiftPub', 'sigColPub', 'sigNextPub'], 96, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');

  sb.pick('ichal'); sb.op(1, Array.from({length: 13}, (_, i) => `zf_${i}`), 464, 'SPLIT', 'NIP', 312, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('ichal'); sb.op(1, ['oodY1', 'gam0', 'sumS0'], 800, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('ichal'); sb.op(1, [
    ...Array.from({length: 7}, (_, i) => `irz_${i}`),
    ...Array.from({length: 7}, (_, i) => `irsh_${i}`),
  ], 944, 'SPLIT', 'NIP', 336, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('ichal'); sb.op(1, ['eta', 'rhoZc', 'rhoSh'], 1352, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');

  sb.pick('eta'); sq('eta2');
  sb.pick('eta2'); sb.pick('eta'); mul('eta3');
  sb.pick('eta2'); sq('eta4');
  sb.pick('eta4'); sb.pick('eta'); mul('eta5');
  sb.roll('gam0'); sb.roll('oodY1'); mul(); sb.roll('sumS0'); add('comb41');

  // ========================================================================= 2. Selectors: el9, el15, el10_15 + eq5[20..24] + eh[0..15] -> 69 chunks
  sb.roll('rzc'); sb.op(1, ['r03', 'rzcR'], 96, 'SPLIT');
  sb.roll('rzcR'); sb.op(1, ['r47', 'r812'], 96, 'SPLIT');

  sb.roll('r03'); sb.op(1, ['r0', 'r1', 'r2', 'r3'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.pick('r2'); sb.pick('r3'); mul('r23');
  sb.roll('r3'); sb.pick('r23'); sub('qh2');
  sb.roll('r2'); sb.dropTop(1);
  sb.pick('r0'); sb.pick('r1'); mul('r01');
  sb.roll('r0'); sb.pick('r01'); sub('ql1');
  sb.pick('qh2'); sb.roll('ql1'); mul('el9');
  sb.pick('r23'); sb.roll('r01'); mul('el15');
  sb.roll('qh2'); sb.roll('r1'); mul(); sb.roll('r23'); add('el10_15');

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

  // Compute ONLY the c[b][h] chunks actually used by B0b (skips ~16 unused MULE_PKs -> -110k ops!)
  const trAbsP1 = (p) => (p === 0 ? ROW_TR_BASE : (hasPostPowOrQchk(p - 1) ? TR_PERM_ROW[p] - 1 : TR_PERM_ROW[p - 1] + 9));
  const P = (p) => bhName(TR_PERM_ROW[p]);
  const A15 = (p) => bhName(trAbsP1(p));
  const usedCSet = new Set();
  for (let p = 0; p < 57; p++) usedCSet.add(P(p));
  for (const p of [37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 56]) usedCSet.add(A15(p));
  const usedCList = [];
  sb.roll('r47'); sb.op(1, Array.from({length: 16}, (_, i) => `eh_${i}`), AFN.EXPAND_EQ4_PK, 'INVOKE');
  for (let b = 20; b <= 24; b++) {
    const hs = [];
    for (let h = 0; h < 16; h++) if (usedCSet.has(`c_${b}_${h}`)) hs.push(h);
    for (const h of hs) sb.pick(`eh_${h}`);
    if (b === 21) sb.pick('eq5_21'); else sb.roll(`eq5_${b}`);
    sb.push(null, hs.length);
    const outNames = hs.map((h) => `c_${b}_${h}`);
    sb.op(hs.length + 2, outNames, AFN.SCALE_N, 'INVOKE');
    usedCList.push(...outNames);
  }
  for (let h = 15; h >= 0; h--) sb.drop(`eh_${h}`);
  const sumNames = (names, outName) => {
    const s = new Set(names);
    const out = [];
    let full21 = true;
    for (let h = 0; h < 16; h++) if (!s.has(`c_21_${h}`)) { full21 = false; break; }
    if (full21) { out.push('eq5_21'); for (let h = 0; h < 16; h++) s.delete(`c_21_${h}`); }
    for (const n of names) if (s.has(n)) { out.push(n); s.delete(n); }
    sb.pick(out[0]);
    for (let i = 1; i < out.length; i++) { sb.pick(out[i]); addR(); }
    canon(outName);
  };

  sumNames(Array.from({length: 34}, (_, p) => P(p)), 'bCopy0_33');
  sb.roll('bCopy0_33'); sb.roll('el10_15'); mul('sCopy');

  sumNames(Array.from({length: 19}, (_, i) => P(5 + i)), 'bPresEq');
  sb.roll('bPresEq'); sb.pick('el9'); mulR(); sb.pick('sCopy'); addR(); canon('sPresEq');

  sumNames([P(3), P(25), ...Array.from({length: 6}, (_, i) => P(18 + i))], 'bPresZc');
  sb.roll('bPresZc'); sb.pick('el9'); mulR(); sb.pick('sCopy'); addR(); canon('sPresZc');

  sumNames([P(25), ...Array.from({length: 21}, (_, i) => P(3 + i)), ...Array.from({length: 7}, (_, i) => P(27 + i))], 'bPresWa');
  sb.roll('bPresWa'); sb.pick('el9'); mulR(); sb.roll('sCopy'); addR(); canon('sPresWa');

  const exCopyPerms = [36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 55, 56];
  sumNames(exCopyPerms.map(P), 'bExCopyMe');
  sb.pick('bExCopyMe'); sb.pick('el9'); mul('sExCopyMe');

  sumNames(['bExCopyMe', P(41), P(48), P(49), P(54)], 'bPresCl9');
  sb.drop('bExCopyMe');
  sumNames([A15(43), A15(48), A15(56)], 'bPresCl15');
  sb.roll('bPresCl9'); sb.pick('el9'); mulR();
  sb.roll('bPresCl15'); sb.pick('el15'); mulR();
  addR(); canon('sPresCl7a');
  sb.drop('eq5_21');

  sb.pick(P(3)); sb.renameTop(1, ['p3']);
  sb.pick(P(4)); sb.renameTop(1, ['p4']);
  for (const [nm, ch, el] of [
    ['s3', P(2), 'el9'], ['s4', P(3), 'el9'], ['s5', P(4), 'el9'],
    ['s25', P(24), 'el9'], ['s27', P(26), 'el9'], ['s35', P(34), 'el9'],
    ['s41', A15(41), 'el15'],
  ]) {
    sb.pick(ch); sb.pick(el); mul(nm);
  }

  // ========================================================================= 3. Unscaled W_zc (7x LOCAL_ZC_ROUND), W_sh & W_cl (LOCAL_SRQ_LOOP)!
  const canon3 = (names) => { for (const n of names) { sb.roll(n); canon(n); } };
  const accW3Roll = (accNames, selName, pkName) => {
    sb.roll(accNames[0]); sb.roll(accNames[1]); sb.roll(accNames[2]);
    sb.pick(selName); sb.roll(pkName);
    sb.op(5, accNames, LOCAL_ACC_W3, 'INVOKE');
  };

  // 3a. 7 ZC rounds via LOCAL_ZC_ROUND!
  {
    const zcAccNames = ['Sa', 'Sb'];
    for (const pfx of ['Ra', 'Rb', 'B6', 'A2B7', 'A3B8', 'A4', 'A5']) {
      zcAccNames.push(`${pfx}_0`, `${pfx}_1`, `${pfx}_2`);
    }
    for (const nm of zcAccNames) sb.push(nm, 0);
    for (let r = 0; r < IN_LOG_ROWS; r++) {
      sb.pick(P(4 + 2 * r)); sb.pick(P(5 + 2 * r));
      if (r === 6) sb.roll('irz_6'); else sb.pick(`irz_${r}`);
      sb.op(26, zcAccNames, LOCAL_ZC_ROUND, 'INVOKE');
    }
    sb.roll('Sa'); canon('Sa');
    sb.roll('Sb'); canon('Sb');
    sb.pick('Sa'); sb.pick('Sb'); add(); sb.pick('el9'); mul('sZcRnds');
    for (const pfx of ['Ra', 'Rb', 'B6', 'A2B7', 'A3B8', 'A4', 'A5']) canon3([`${pfx}_0`, `${pfx}_1`, `${pfx}_2`]);

    // Raw ADD/SUB into CRT_FWD (all < 4*P -> safe for CRT_FWD, saves ~30 CANON17!)
    sb.pick('Ra_0'); sb.roll('Sb'); addR('wzcC0');
    sb.pick('Ra_1'); sb.renameTop(1, ['wzcC1']);
    sb.pick('Ra_2'); sb.renameTop(1, ['wzcC2']);
    for (let c = 0; c < 3; c++) { sb.pick(`Ra_${c}`); sb.roll(`Rb_${c}`); add(`Rab_${c}`); }
    sb.roll('Sa'); sb.roll('B6_0'); addR(); sb.pick('Ra_0'); subR(); sb.pick('Rab_0'); subR('wzc0_0');
    sb.roll('B6_1'); sb.pick('Ra_1'); subR(); sb.pick('Rab_1'); subR('wzc0_1');
    sb.roll('B6_2'); sb.pick('Ra_2'); subR(); sb.pick('Rab_2'); subR('wzc0_2');
    for (let c = 0; c < 3; c++) {
      sb.roll(`A2B7_${c}`); sb.pick(`Rab_${c}`); subR(`wzc1_${c}`);
      sb.roll(`A3B8_${c}`); sb.roll(`Rab_${c}`); subR(`wzc2_${c}`);
      sb.roll(`A4_${c}`); sb.pick(`Ra_${c}`); subR(`wzc3_${c}`);
      sb.roll(`A5_${c}`); sb.roll(`Ra_${c}`); subR(`wzc4_${c}`);
    }
  }

  // 3b & 3c. reduceSRQ via LOCAL_SRQ_LOOP!
  const reduceSRQ = (pairs, pfx) => {
    for (let i = pairs.length - 1; i >= 0; i--) {
      sb.pick(pairs[i][0]); sb.roll(pairs[i][1]);
    }
    sb.push(null, pairs.length);
    sb.op(2 * pairs.length + 1, [
      `${pfx}Q_0`, `${pfx}Q_1`, `${pfx}Q_2`, `${pfx}R_0`, `${pfx}R_1`, `${pfx}R_2`, `${pfx}S`,
    ], LOCAL_SRQ_LOOP, 'INVOKE');
  };

  reduceSRQ(Array.from({length: IN_LOG_ROWS}, (_, i) => [P(27 + i), `irsh_${i}`]), 'sh_');
  sb.pick('sh_S'); sb.pick('el9'); mul('sShAll');
  sb.roll('sh_S'); sb.pick('sh_R_0'); subR(); sb.pick('sh_R_0'); subR('wsh0_0');
  sb.push(null, 0); sb.pick('sh_R_1'); subR(); sb.pick('sh_R_1'); subR('wsh0_1');
  sb.push(null, 0); sb.pick('sh_R_2'); subR(); sb.pick('sh_R_2'); subR('wsh0_2');
  for (let c = 0; c < 3; c++) {
    sb.roll(`sh_Q_${c}`); sb.pick(`sh_R_${c}`); subR(`wsh1_${c}`);
    sb.roll(`sh_R_${c}`); sb.renameTop(1, [`wshC${c}`]);
  }

  reduceSRQ([[P(35), 'zf_0'], [P(51), 'zf_10'], [P(52), 'zf_11'], [P(53), 'zf_12']], 'm01_');
  reduceSRQ([
    ...[0, 1, 2, 3].map((s) => [A15(37 + s), `zf_${1 + s}`]),
    ...[0, 1, 2, 3].map((s) => [A15(44 + s), `zf_${5 + s}`]),
  ], 'd01_');
  reduceSRQ([[P(50), 'zf_9']], 'm12_');

  sb.push('e_0', 0); sb.push('e_1', 0); sb.push('e_2', 0);
  accW3Roll(['e_0', 'e_1', 'e_2'], P(34), 'eta');
  canon3(['e_0', 'e_1', 'e_2']);
  sb.push('e5_0', 0); sb.push('e5_1', 0); sb.push('e5_2', 0);
  accW3Roll(['e5_0', 'e5_1', 'e5_2'], P(34), 'eta5');
  canon3(['e5_0', 'e5_1', 'e5_2']);

  // Drop ALL used c[b][h] chunks in ONE tiny loop!
  {
    const nC = usedCList.length;
    const firstCIdx = sb.frame.indexOf(usedCList[0]);
    const aboveC = sb.frame.length - (firstCIdx + nC);
    if (sb.frame[firstCIdx + nC - 1] !== usedCList[nC - 1]) throw new Error('c_b_h not contiguous in B0b!');
    sb.emit(
      aboveC, 'BEGIN', 'SWAP', 'TOALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      nC, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      aboveC, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    );
    sb.frame.splice(firstCIdx, nC);
  }

  sb.pick('m01_S'); sb.pick('m12_S'); add(); sb.pick('el9'); mulR();
  sb.pick('d01_S'); sb.pick('el15'); mulR();
  addR(); canon('sClSc');
  for (let c = 0; c < 3; c++) {
    sb.pick(`m01_R_${c}`); sb.pick(`m12_R_${c}`); addR(`wmC${c}`);
    sb.pick(`d01_R_${c}`); sb.renameTop(1, [`wdC${c}`]);
  }
  sb.roll('e_0'); sb.roll('m01_S'); addR(); sb.pick('m01_R_0'); subR(); sb.pick('m01_R_0'); subR('wm0_0');
  sb.roll('e_1'); sb.pick('m01_R_1'); subR(); sb.pick('m01_R_1'); subR('wm0_1');
  sb.roll('e_2'); sb.pick('m01_R_2'); subR(); sb.pick('m01_R_2'); subR('wm0_2');

  sb.roll('e5_0'); sb.roll('m01_Q_0'); addR(); sb.roll('m01_R_0'); subR();
  sb.roll('m12_S'); addR(); sb.pick('m12_R_0'); subR(); sb.pick('m12_R_0'); subR('wm1_0');
  for (let c = 1; c < 3; c++) {
    sb.roll(`e5_${c}`); sb.roll(`m01_Q_${c}`); addR(); sb.roll(`m01_R_${c}`); subR();
    sb.pick(`m12_R_${c}`); subR(); sb.pick(`m12_R_${c}`); subR(`wm1_${c}`);
  }
  for (let c = 0; c < 3; c++) { sb.roll(`m12_Q_${c}`); sb.roll(`m12_R_${c}`); subR(`wm2_${c}`); }

  sb.roll('d01_S'); sb.pick('d01_R_0'); subR(); sb.pick('d01_R_0'); subR('wd0_0');
  sb.push(null, 0); sb.pick('d01_R_1'); subR(); sb.pick('d01_R_1'); subR('wd0_1');
  sb.push(null, 0); sb.pick('d01_R_2'); subR(); sb.pick('d01_R_2'); subR('wd0_2');
  for (let c = 0; c < 3; c++) { sb.roll(`d01_Q_${c}`); sb.roll(`d01_R_${c}`); subR(`wd1_${c}`); }

  // ========================================================================= 4. Unpack ONLY col[0..5] & col[20..51] (skips 14 unused cur[6..19]!), nxt[0..31], me, raw, dme, dcur!
  sb.roll('col');
  sb.op(1, ['col0_6', 'colRest'], 6 * 24, 'SPLIT');
  sb.roll('colRest');
  sb.op(1, 'col20_52', 14 * 24, 'SPLIT', 'NIP', 32 * 24, 'SPLIT', 'DROP');
  sb.roll('col0_6'); sb.op(1, Array.from({length: 6}, (_, i) => `cur_${i}`), HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('col20_52'); sb.op(1, Array.from({length: 32}, (_, i) => `cur_${20 + i}`), HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('nxt');
  sb.op(1, Array.from({length: 32}, (_, i) => `nxt_${i}`), HFN.UNP_FWD_PK, 'INVOKE');

  for (let i = 0; i < T; i++) sb.roll(`cur_${32 + i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `me_${i}`), AFN.APPLY_ME_PK, 'INVOKE');
  for (let i = 0; i < T; i++) sb.pick(`nxt_${i}`);
  sb.op(T, Array.from({length: T}, (_, i) => `raw_${i}`), AFN.APPLY_ME_INV_PK, 'INVOKE');
  for (let i = 0; i < 15; i++) {
    if (i < 6) {
      sb.pick(`raw_${i}`); sb.pick(`me_${i}`); subR(`dme_${i}`);
      sb.roll(`raw_${i}`); sb.roll(`cur_${i}`); subR(`dcur_${i}`);
    } else {
      sb.roll(`raw_${i}`); sb.pick(`me_${i}`); subR(`dme_${i}`);
    }
  }
  for (let i = 15; i < T; i++) sb.drop(`raw_${i}`);

  sb.roll('al');
  sb.op(1, ['A0', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.push('acc', 0);

  const hornerPush = () => {
    sb.roll('acc');
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2');
    sb.op(4, 'acc', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE');
    sb.op(2, 'acc', 'ADD');
  };

  // ========================================================================= 5. Pushes 0..2 + 6 Non-CRT AFN.E3_IN_MULs (dme < 2P -> E3_IN_MUL < 30*P^2 -> 100% safe!)
  const e3InMul = (xs, pkName, out, rollPk = false) => {
    for (const x of xs) sb.pick(x);
    if (rollPk) sb.roll(pkName); else sb.pick(pkName);
    sb.op(1, ['g0', 'g1', 'g2'], FN.UNPK_SK, 'INVOKE');
    sb.op(6, out, AFN.E3_IN_MUL, 'INVOKE');
  };
  e3InMul(['dme_9', 'dme_10', 'dme_11'], 'rhoZc', ['rzD0', 'rzD1', 'rzD2']);
  e3InMul(['dme_0', 'dme_1', 'dme_2'], 'tShiftPub', ['tsD0', 'tsD1', 'tsD2'], true);
  e3InMul(['dme_3', 'dme_4', 'dme_5'], 'rhoSh', ['rsD0', 'rsD1', 'rsD2']);
  for (let c = 0; c < 3; c++) {
    sb.pick(`cur_${23 + c}`); sb.roll(`rzD${c}`); subR(); sb.pick('s27'); mulR();
    sb.pick(`cur_${20 + c}`); sb.roll(`tsD${c}`); subR(); sb.roll(`rsD${c}`); subR(); sb.pick('s35'); mulR();
    addR(); hornerPush();
  }

  e3InMul(['dme_5', 'dme_6', 'dme_7'], 'rhoZc', ['r3z_0', 'r3z_1', 'r3z_2'], true);
  e3InMul(['dme_5', 'dme_6', 'dme_7'], 'eta2', ['r3w_0', 'r3w_1', 'r3w_2'], true);
  e3InMul(['cur_20', 'cur_21', 'cur_22'], 'airEvalPub', ['za_0', 'za_1', 'za_2'], true);
  e3InMul(['dme_12', 'dme_13', 'dme_14'], 'rhoSh', ['sh27_0', 'sh27_1', 'sh27_2'], true);
  e3InMul(['dme_9', 'dme_10', 'dme_11'], 'eta3', ['wa27V_0', 'wa27V_1', 'wa27V_2'], true);
  e3InMul(['dme_12', 'dme_13', 'dme_14'], 'eta4', ['wa27H_0', 'wa27H_1', 'wa27H_2'], true);

  // ========================================================================= 6. 3-slice CRT via LOCAL_B0B_CRT!
  {
    const crtFwdRoll = (a, b, c, pfx) => {
      sb.roll(a); sb.roll(b); sb.roll(c);
      sb.op(3, [`${pfx}_0`, `${pfx}_1`, `${pfx}_2`], AFN.CRT_FWD, 'INVOKE');
    };
    const crtFwdPick = (a, b, c, pfx) => {
      sb.pick(a); sb.pick(b); sb.pick(c);
      sb.op(3, [`${pfx}_0`, `${pfx}_1`, `${pfx}_2`], AFN.CRT_FWD, 'INVOKE');
    };
    crtFwdPick('cur_20', 'cur_21', 'cur_22', 'cSh');
    crtFwdPick('cur_23', 'cur_24', 'cur_25', 'cZc');
    crtFwdPick('cur_29', 'cur_30', 'cur_31', 'cCl');
    for (let m = 0; m < 5; m++) crtFwdPick(`me_${3 * m}`, `me_${3 * m + 1}`, `me_${3 * m + 2}`, `meE${m}`);
    for (let m = 0; m < 5; m++) crtFwdRoll(`dme_${3 * m}`, `dme_${3 * m + 1}`, `dme_${3 * m + 2}`, `dmE${m}`);
    for (let m = 0; m < 2; m++) crtFwdRoll(`dcur_${3 * m}`, `dcur_${3 * m + 1}`, `dcur_${3 * m + 2}`, `dcE${m}`);
    for (const pfx of [
      'wzcC', 'wzc0_', 'wzc1_', 'wzc2_', 'wzc3_', 'wzc4_',
      'wshC', 'wsh0_', 'wsh1_',
      'wmC', 'wm0_', 'wm1_', 'wm2_',
      'wdC', 'wd0_', 'wd1_',
    ]) {
      crtFwdRoll(`${pfx}0`, `${pfx}1`, `${pfx}2`, `W_${pfx.replace(/_$/, '')}`);
    }
    for (let i = 0; i < 6; i++) {
      sb.roll(`irz_${i}`); sb.renameTop(1, [`irz_${i}_0`]);
      sb.pick(`irz_${i}_0`); sb.op(1, `irz_${i}_1`, AFN.FROB_PK, 'INVOKE');
      sb.pick(`irz_${i}_1`); sb.op(1, `irz_${i}_2`, AFN.FROB_PK, 'INVOKE');
    }

    for (let k = 0; k < 3; k++) {
      const last = k === 2;
      const u = (nm) => (last ? sb.roll(nm) : sb.pick(nm));
      sb.roll(`cSh_${k}`); sb.roll(`cZc_${k}`); sb.roll(`cCl_${k}`);
      for (let m = 0; m < 5; m++) sb.roll(`meE${m}_${k}`);
      for (let m = 0; m < 5; m++) sb.roll(`dmE${m}_${k}`);
      for (let m = 0; m < 2; m++) sb.roll(`dcE${m}_${k}`);
      for (let i = 0; i < 6; i++) sb.roll(`irz_${i}_${k}`);
      sb.roll(`W_wzcC_${k}`);
      for (let m = 0; m < 5; m++) sb.roll(`W_wzc${m}_${k}`);
      sb.roll(`W_wshC_${k}`); sb.roll(`W_wsh0_${k}`); sb.roll(`W_wsh1_${k}`);
      sb.roll(`W_wmC_${k}`); sb.roll(`W_wm0_${k}`); sb.roll(`W_wm1_${k}`); sb.roll(`W_wm2_${k}`);
      sb.roll(`W_wdC_${k}`); sb.roll(`W_wd0_${k}`); sb.roll(`W_wd1_${k}`);
      u('p3'); u('p4'); u('el9'); u('el15');
      sb.op(41, [`shU_${k}`, `zcU_${k}`, `clU_${k}`], LOCAL_B0B_CRT, 'INVOKE');
    }
    for (const pfx of ['shU', 'zcU', 'clU']) {
      sb.roll(`${pfx}_0`); sb.roll(`${pfx}_1`); sb.roll(`${pfx}_2`);
      sb.op(3, [`${pfx}_c0`, `${pfx}_c1`, `${pfx}_c2`], AFN.CRT_INV, 'INVOKE');
    }
  }

  // ========================================================================= 7. Flush Pushes 3..34 (raw SUB!)
  {
    const sumS = (arr, out) => {
      sb.pick(arr[0]);
      for (let i = 1; i < arr.length; i++) { sb.pick(arr[i]); addR(); }
      canon(out);
    };

    // Pushes 3..22: factor sExCopyMe OUTSIDE 20-iter Horner (reuse A0 === alpha_pk! -60k ops!)
    sb.pick('A0'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.roll('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.pick('a4'); sb.op(1, null, 'DUP', FN.MULE_PK, 'INVOKE', 'DUP', FN.MULE_PK, 'INVOKE');
    sb.roll('a4'); mul('a20');
    for (let i = T - 1; i >= 0; i--) { sb.roll(`nxt_${i}`); sb.roll(`me_${i}`); }
    sb.pick('A0'); sb.pick('A1'); sb.pick('A2'); sb.push(null, 0); sb.push(null, T);
    sb.op(2 * T + 5, 'sExSum',
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
        5, 'ROLL', 5, 'ROLL', 'SUB', FN.P_PK, 'INVOKE', 'ADD', 'ADD',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL',
      'DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    );
    sb.roll('acc'); canon(); sb.roll('a20'); mulR();
    sb.roll('sExSum'); sb.roll('sExCopyMe'); mulR();
    sb.op(2, 'acc', 'ADD');

    sumS(['sPresEq', 's4', 's5', 's27', 'sShAll'], 'ns20_22');
    sb.roll('sigNextPub'); sb.op(1, ['sn_0', 'sn_1', 'sn_2'], FN.UNPK_SK, 'INVOKE');
    for (let c = 0; c < 3; c++) {
      sb.pick('ns20_22'); sb.roll(`nxt_${20 + c}`); mulR();
      sb.pick('sPresEq'); sb.roll(`cur_${20 + c}`); mulR();
      sb.pick('s27'); sb.roll(`sn_${c}`); sb.op(3, null, 'MUL', 'ADD');
      sb.pick('s27'); sb.roll(`sh27_${c}`); mulR(); addR();
      sb.roll(`shU_c${c}`); addR();
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('ns20_22'); sb.drop('sPresEq'); sb.drop('s4'); sb.drop('s5'); sb.drop('sShAll');

    sumS(['sPresZc', 's25'], 'cZcW');
    sumS(['cZcW', 's3', 'sZcRnds'], 'ns23_25');
    for (let c = 0; c < 3; c++) {
      sb.pick('ns23_25'); sb.roll(`nxt_${23 + c}`); mulR();
      sb.pick('s25'); sb.roll(`za_${c}`); mulR(); addR();
      sb.pick('cZcW'); sb.roll(`cur_${23 + c}`); mulR();
      sb.pick('s3'); sb.roll(`r3z_${c}`); mulR(); addR();
      sb.roll(`zcU_c${c}`); addR();
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('ns23_25'); sb.drop('cZcW'); sb.drop('sPresZc'); sb.drop('sZcRnds');

    sumS(['sPresWa', 's25', 's27'], 'cWaW');
    sumS(['cWaW', 's3'], 'ns26_28');
    sb.roll('sigColPub'); sb.op(1, ['sc_0', 'sc_1', 'sc_2'], FN.UNPK_SK, 'INVOKE');
    for (let c = 0; c < 3; c++) {
      sb.pick('ns26_28'); sb.roll(`nxt_${26 + c}`); mulR();
      sb.pick('cWaW'); sb.pick(`cur_${26 + c}`); mulR();
      sb.pick('s3'); sb.roll(`r3w_${c}`); mulR(); addR();
      sb.pick('s25'); sb.roll(`sc_${c}`); sb.op(3, null, 'MUL', 'ADD');
      sb.pick('s27'); sb.roll(`wa27V_${c}`); sb.roll(`wa27H_${c}`); addR(); mulR(); addR();
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
    sb.drop('ns26_28'); sb.drop('cWaW'); sb.drop('sPresWa'); sb.drop('s25'); sb.drop('s27'); sb.drop('s3');

    sumS(['sPresCl7a', 's41'], 'cClW');
    sumS(['cClW', 's35', 'sClSc'], 'ns29_31');
    sb.roll('comb41'); sb.op(1, ['cb41_0', 'cb41_1', 'cb41_2'], FN.UNPK_SK, 'INVOKE');
    for (let c = 0; c < 3; c++) {
      sb.pick('ns29_31'); sb.roll(`nxt_${29 + c}`); mulR();
      sb.pick('cClW'); sb.roll(`cur_${29 + c}`); mulR();
      sb.pick('s35'); sb.roll(`cur_${26 + c}`); mulR(); addR();
      sb.pick('s41'); sb.roll(`cb41_${c}`); sb.op(3, null, 'MUL', 'ADD');
      sb.roll(`clU_c${c}`); addR();
      sb.op(2, null, 'SUB', AFN.BIAS100_PK, 'INVOKE', 'ADD');
      hornerPush();
    }
  }

  sb.roll('acc');
  sb.op(1, 'res24', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  const nRem = sb.frame.length - 1;
  sb.op(nRem + 1, ['res24'],
    'TOALTSTACK',
    nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
  );
  if (sb.frame.length !== 1 || sb.frame[0] !== 'res24') {
    throw new Error(`Part B0b stack leak: [${sb.frame.join(', ')}]`);
  }

  const raw = asm(...sb.finish());
  const fullDefs = Buffer.concat([...defs, asm(raw, 98, 'DEFINE')]);
  if (!compact) return fullDefs;
  const pinned = new Set([...Object.values(FN), ...Object.values(HFN), ...AFN_PINNED_IDS, ...B0B_LOCAL_IDS, ...reservedIds, 98, 99]);
  const frozen = new Set([LOCAL_ACC_W3, LOCAL_SRQ_LOOP, LOCAL_B0B_CRT]);
  return compactProgram(fullDefs, {minSave: 2, maxOutlines: 180, pinnedIds: pinned, frozenOrigIds: frozen}).bytecode;
}
