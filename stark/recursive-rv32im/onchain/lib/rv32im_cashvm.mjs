// Direct CashVM (BCH-2026) Evaluators for Stage 3 (`REC3-RV32IM-v1`):
//   1. `buildRv32AirBlob()`  : Exact 146-constraint RV32IM AIR evaluator (100% bit-exact with `rv32im_air.rs::eval_rv32im_air`)
//                              Target: <= 3,900 B compacted, <= 3.8M ops on bchStdPatched
//   2. `buildRv32LeafBlob()` : Exact 16-group (64-fraction) GKR-LogUp leaf evaluator (`rv32im_air.rs::eval_rv32im_leaf_combined`)
//                              Target: <= 2,100 B compacted, <= 2.0M ops on bchStdPatched
//
// Key Optimizations:
//   - Altstack-resident `[acc, A0, A1, A2]` + 2-byte `H_PUSH` in `blob_rv32Air` (saves ~1,600 B!)
//   - `OM_R` / `NEG_R`: zero-CANON17 unreduced `1 - x + P_PK` and `P_PK - x` (< 2*P, 100% safe for MULE_PK/MULE_RAW)
//   - Exact reverse-order class-flag factoring in `blob_rv32Air` + loopified 37 `bool_chk`s + shared SH/SB `STORE4_LOOP`
//   - 11-MULE_PK `EXPAND_EQ4`, 4x-unrolled `pack1` `UNP_CHUNK96`, loopified `GRP_U8_4` (G6, G8..G11, G14) & `XOR4_LOOP` (G12, G13)
//   - 2-MULE_PK `COMB4_GEN` (`d23*(p01 + lam*d01) + d01*p23` — deletes `Q = d01*d23`!), 3-MULE_PK `COMB4_SAME_SQ` with factored `n` & `lam`
//   - Shared denominator prefixes in G0..G3, pre-scaled `ng_16` for G13, specialized 3-frac G15!
import {asm} from './asm.mjs';
import {INV_2} from './js_ref.mjs';
import {FN, SL} from './kernels.mjs';
import {HFN, StackBuilder} from './rec_ops.mjs';
import {compactProgram} from './compact.mjs';
import {
  INV_4, INV_16, POW2_32, POW2_31,
  TAG_ROM, TAG_REG, TAG_RAM, TAG_PUB_IN, TAG_PUB_OUT, TAG_U8, TAG_XOR4, TAG_SHAMT, TAG_BLIND,
} from './rv32im_ref.mjs';

const B0 = Uint8Array.of(0);
const Z9 = new Uint8Array(9);

// 13-instruction fast 24B -> pk17 unpack
const pack1 = [
  8, 'SPLIT', 8, 'SPLIT',
  B0, 'CAT', Z9, 'SWAP', 'CAT', 'CAT',
  Z9, 'SWAP', 'CAT', 'CAT', 'BIN2NUM',
];

// Minimal-push encoder for any non-negative scriptnum on stack (len <= 75 B; 100% MINIMALDATA-compliant!):
const encMinPush = [
  'SIZE', 'NOT', 'IF',
    'DROP', Uint8Array.of(0),
  'ELSE',
    'SIZE', 1, 'NUMEQUAL', 'OVER', 16, 'LESSTHANOREQUAL', 'BOOLAND', 'IF',
      0x50, 'ADD', 1, 'NUM2BIN',
    'ELSE',
      'SIZE', 1, 'NUM2BIN', 'SWAP', 'CAT',
    'ENDIF',
  'ENDIF',
];

// Local helper IDs inside buildRv32AirBlob / buildRv32LeafBlob (disjoint from FN/HFN 0..57!)
const LFN = {
  RECON4: 90,
  BOOL_LOOP: 91,
  M_BLK: 92,
  STORE4_LOOP: 93,
  OM_R: 94,
  COMB4_GEN: 95,
  COMB4_SAME_SQ: 96,
  EXPAND_EQ4: 97,
  D_U8: 100,
  D_FP3: 101,
  D_FP4: 102,
  XOR4_LOOP: 103,
  UNP_CHUNK96: 104,
  GRP_U8_4: 105,
  DT_LO: 106,
  SH32: 107,
  NEG_R: 108,
  H_PUSH: 109,
  SUB_R: 110,
};

// ========================================================================= 1. buildRv32AirBlob()
// Contract:
//   Stack in:  [r_zc(216B), col(1536B), next(96B), pub_row(264B), pc_init(num), exit_code(num), alpha_air(24B)]
//   Stack out: [air_v(24B)]
export function buildRv32AirBlob({compact = true, reservedIds = new Set(), entryId = 98} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  // 90. RECON4: [b0, b1, b2, b3] -> [canon(b0 + 256*b1 + 65536*b2 + 16777216*b3)]
  def(LFN.RECON4,
    24, 'LSHIFTNUM',
    'SWAP', 16, 'LSHIFTNUM', 'ADD',
    'SWAP', 8, 'LSHIFTNUM', 'ADD',
    'ADD', FN.CANON17, 'INVOKE',
  );

  // 94. OM_R: [a] -> [P_PK + 1 - a] (< 2*P, ZERO CANON17!)
  def(LFN.OM_R, FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB');

  // 110. SUB_R: [a, b] -> [a - b + P_PK] (< 2*P, ZERO CANON17!)
  def(LFN.SUB_R, 'SUB', FN.P_PK, 'INVOKE', 'ADD');

  // 107. SH32: [a] -> [canon(a * 2^32)]
  def(LFN.SH32, 32, 'LSHIFTNUM', FN.CANON17, 'INVOKE');

  // Dynamic runtime closure ID for H_PUSH (1-byte OP_0 when free -> saves 102 B & 178k ops!)
  const hPushId = !reservedIds.has(0) ? 0 : 124;

  // 91. BOOL_LOOP: [v_{n-1}, ..., v_0, n] | alt: [curAcc] -> [] | alt: [curAcc']
  def(LFN.BOOL_LOOP,
    'BEGIN',
      '1SUB', 'SWAP',
      'DUP', 'DUP', 'MUL', 5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT', 'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
      'SWAP', 'SUB', FN.P_PK, 'INVOKE', 'ADD',
      hPushId, 'INVOKE',
      'DUP', 'NOT',
    'UNTIL', 'DROP',
  );

  // 92. M_BLK: [acc, aPow, flag, sub_raw] -> [canon(acc * aPow + flag * canon(sub_raw))]
  def(LFN.M_BLK,
    FN.CANON17, 'INVOKE', HFN.MULE_RAW, 'INVOKE', 'TOALTSTACK',
    HFN.MULE_RAW, 'INVOKE',
    'FROMALTSTACK', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 93. STORE4_LOOP (shared by SH & SB!): [(rk, mk, sbk, sel) x 4] | alt: [sub] -> [] | alt: [sub']
  def(LFN.STORE4_LOOP,
    4,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      'SWAP', 2, 'PICK', LFN.SUB_R, 'INVOKE',
      FN.MULE_PK, 'INVOKE', 'ADD',
      'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD',
      'FROMALTSTACK', 'SWAP', hPushId, 'INVOKE',
      'DUP', 'NOT',
    'UNTIL', 'DROP',
  );

  // 104. UNP_CHUNK96 (4x unrolled pack1 -> cuts 50k ops!): [blob_96kB] -> [v0..v_{4k-1}]
  def(LFN.UNP_CHUNK96,
    'BEGIN',
      96, 'SPLIT', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
      24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
      24, 'SPLIT', 'SWAP', ...pack1, 'SWAP',
      ...pack1,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 109. ENC_MIN_PUSH helper (shared 3x to build runtime H_PUSH closure!)
  def(LFN.H_PUSH, ...encMinPush);

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'pr', 'pcInit', 'exitCode', 'al']);

  const mul = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, FN.MULE_PK, 'INVOKE'); };
  const mulR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.MULE_RAW, 'INVOKE'); };
  const sub = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, HFN.SUB_PK, 'INVOKE'); };
  const subR = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, LFN.SUB_R, 'INVOKE'); };
  const om = (a, out = null) => { sb.pick(a); sb.op(1, out, LFN.OM_R, 'INVOKE'); };

  // Runtime-closure Horner push (2 B when hPushId=0, saves 178k ops!)
  const pushH = () => { sb.op(1, [], hPushId, 'INVOKE'); };
  // Start a new sub-accumulator on altstack (saves outer curAcc on main stack as `saveName`!)
  const beginSub = (saveName = 'accSaved') => {
    sb.push(saveName, 'FROMALTSTACK');
    sb.emit(0, 'TOALTSTACK');
  };
  // End sub-accumulator on altstack (returns `sub_raw` on main stack, restores `saveName` -> altstack? No, caller merges!)
  const popCurAcc = (name = 'sub') => { sb.push(name, 'FROMALTSTACK'); };
  const pushCurAcc = (name) => { sb.roll(name); sb.op(1, [], 'TOALTSTACK'); };

  const emitBoolLoop = (vars) => {
    for (let i = 0; i < vars.length; i++) sb.pick(vars[i]);
    sb.push(null, vars.length);
    sb.op(vars.length + 1, [], LFN.BOOL_LOOP, 'INVOKE');
  };

  const computeAPow = (m) => {
    const bits = [];
    if (m & 16) bits.push('a16');
    if (m & 8) bits.push('a8');
    if (m & 4) bits.push('a4');
    if (m & 2) bits.push('a2');
    if (m & 1) bits.push('a1');
    sb.pick(bits[0]);
    for (let i = 1; i < bits.length; i++) {
      sb.pick(bits[i]);
      sb.op(2, null, FN.MULE_PK, 'INVOKE');
    }
  };

  // Merge active altstack `sub` (len m, factor `flagExpr`) into `saveName` on main stack, and put merged `acc` back onto altstack!
  const endSubMerge = (m, flagExpr, saveName = 'accSaved') => {
    sb.roll(saveName);
    sb.op(1, null, FN.CANON17, 'INVOKE');
    computeAPow(m);
    if (typeof flagExpr === 'string') sb.pick(flagExpr);
    else flagExpr();
    sb.push(null, 'FROMALTSTACK'); // sub_raw
    sb.op(4, [], LFN.M_BLK, 'INVOKE', 'TOALTSTACK');
  };

  // 1. COLSK(alpha) -> keep a1=A0, a2, a4, a8, a16 on stack, hoist [acc=0, A0, A1, A2] onto ALTSTACK!
  sb.roll('al'); sb.op(1, ['a1', 'A1', 'A2'], HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE');
  sb.pick('a1'); sb.op(1, 'a2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a2'); sb.op(1, 'a4', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a4'); sb.op(1, 'a8', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('a8'); sb.op(1, 'a16', 'DUP', FN.MULE_PK, 'INVOKE');

  // 2. RowCoords for AIR -> [eqZ, ie, eqLE, iet] (BEFORE loading altstack so loop can use altstack!)
  sb.roll('rzc');
  sb.op(1, ['eqZ', 'ie', 'eqLE'],
    144, 'SPLIT',
    'SWAP', 1, 1, 'ROT',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pack1,
      'DUP', LFN.OM_R, 'INVOKE', 3, 'ROLL', FN.MULE_PK, 'INVOKE',
      'ROT', 'ROT', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
    'ROT', HFN.UNP_FWD_PK, 'INVOKE',
    '2DUP', FN.MULE_PK, 'INVOKE',
    'DUP', 4, 'PICK', FN.MULE_PK, 'INVOKE', HFN.ONE_M_PK, 'INVOKE', 'TOALTSTACK',
    3, 'PICK', LFN.OM_R, 'INVOKE', FN.MULE_PK, 'INVOKE',
    4, 'ROLL', FN.MULE_PK, 'INVOKE', 'TOALTSTACK',
    LFN.OM_R, 'INVOKE', 'SWAP', LFN.OM_R, 'INVOKE', FN.MULE_PK, 'INVOKE',
    'SWAP', LFN.OM_R, 'INVOKE', FN.MULE_PK, 'INVOKE', FN.MULE_PK, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'SWAP',
  );
  sub('ie', 'eqLE', 'iet');

  // 3. Unpack pub_row (4 EFs), next (3 EFs), col (48 EFs) BEFORE loading altstack!
  sb.roll('pr');
  sb.op(1, ['prElf', 'prAddr', 'prExtra', 'prStep'],
    48, 'SPLIT', 'NIP', 48, 'SPLIT', 'SWAP', HFN.UNP_FWD_PK, 'INVOKE',
    'ROT', 24, 'SPLIT', 'NIP', 48, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE',
  );
  sb.roll('nxt');
  sb.op(1, ['nPc', 'nHalt', 'nRamA'], 72, 'SPLIT', 'DROP', HFN.UNP_FWD_PK, 'INVOKE');

  sb.roll('col');
  sb.op(1, ['colA', 'colB', 'colC', 'colD'],
    312, 'SPLIT', 72, 'SPLIT', 'NIP', 120, 'SPLIT', 144, 'SPLIT', 'NIP', 672, 'SPLIT', 120, 'SPLIT', 'NIP', 48, 'SPLIT', 'DROP',
  );
  sb.roll('colA');
  sb.op(1, ['pc', 'halt', 'fAr', 'fCt', 'fBi', 'fSh', 'fMu', 'fDi', 'fMe', 's0', 's1', 's2', 'uImm'],
    288, 'SPLIT', 'TOALTSTACK', LFN.UNP_CHUNK96, 'INVOKE', 'FROMALTSTACK', ...pack1,
  );
  sb.roll('colB');
  sb.op(1, ['imm', 'rs1V', 'rdNz', 'oldRd', 'newRd'], HFN.UNP_FWD_PK, 'INVOKE');
  sb.roll('colC');
  sb.op(1, [
    'a0', 'a1_', 'a2_', 'a3', 'b0', 'b1', 'b2', 'b3',
    'rr0', 'rr1', 'rr2', 'rr3', 'x0', 'x1', 'x2', 'x3',
    'u0', 'u1', 'u2', 'u3', 'v0', 'v1', 'v2', 'v3', 'w0', 'w1', 'w2', 'w3',
  ], LFN.UNP_CHUNK96, 'INVOKE');
  sb.roll('colD');
  sb.op(1, ['ramA', 'ramAd'], HFN.UNP_FWD_PK, 'INVOKE');

  const doRecon = (b0, b1, b2, b3, outName) => {
    for (const nm of [b0, b1, b2, b3]) sb.pick(nm);
    sb.op(4, outName, LFN.RECON4, 'INVOKE');
  };
  doRecon('a0', 'a1_', 'a2_', 'a3', 'aW');
  doRecon('b0', 'b1', 'b2', 'b3', 'bW');
  sb.drop('b2'); sb.drop('b3');
  doRecon('rr0', 'rr1', 'rr2', 'rr3', 'rW');
  doRecon('x0', 'x1', 'x2', 'x3', 'xW');
  sb.drop('x1'); sb.drop('x2');
  doRecon('u0', 'u1', 'u2', 'u3', 'uW');

  sb.pick('fAr'); sb.pick('fCt'); sb.pick('fBi'); sb.pick('fSh'); sb.pick('fMu'); sb.pick('fDi'); sb.pick('fMe');
  sb.op(7, 'sumF7', 'ADD', 'ADD', 'ADD', 'ADD', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('halt'); sb.pick('sumF7');
  sb.op(2, 'fSys', 'ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE');

  om('s0', 'ns0'); om('s1', 'ns1'); om('s2', 'ns2');
  mul('ns0', 'ns1', 'sub00');
  mul('s0', 'ns1', 'sub01');
  mul('ns0', 's1', 'sub10');
  mul('s0', 's1', 'sub11');
  sb.pick('halt'); sb.op(1, 'nHalt0', HFN.ONE_M_PK, 'INVOKE');
  mul('ie', 'nHalt0', 'act');

  sb.pick('pc'); sb.op(1, 'pc4', 4, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('v0'); sb.op(1, 'v0_32', LFN.SH32, 'INVOKE');
  sb.pick('aW'); sb.pick('w0');
  sb.op(2, 'aSS', LFN.SH32, 'INVOKE', LFN.SUB_R, 'INVOKE', POW2_31, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('bW'); sb.pick('w1');
  sb.op(2, 'bSS', LFN.SH32, 'INVOKE', LFN.SUB_R, 'INVOKE', POW2_31, 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('rW'); sb.pick('bW'); sb.op(2, null, 'ADD');
  sb.pick('aW'); sb.op(2, null, 'SUB');
  sb.pick('v0_32'); sb.op(2, 'uCmp', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
  sb.pick('rW'); sb.roll('bSS'); sb.op(2, null, 'ADD');
  sb.roll('aSS'); sb.op(2, null, 'SUB');
  sb.pick('v0_32'); sb.op(2, 'sCmp', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');

  // Define runtime H_PUSH closure `<A0> <A1> <A2> FROMALTSTACK <inline MUL_COL17_PK> ADD TOALTSTACK` (saves 178k ops!)
  // and push ONLY `curAcc = 0` onto ALTSTACK!
  {
    const hPushTail = asm(
      'FROMALTSTACK',
      3 * SL, 'NUM2BIN', SL, 'SPLIT', SL, 'SPLIT',
      'BIN2NUM', 0xFFFF_FFFF_0000_0001n, 'MOD', 3, 'ROLL', 'MUL',
      'SWAP', 'BIN2NUM', 0xFFFF_FFFF_0000_0001n, 'MOD', 3, 'ROLL', 'MUL', 'ADD',
      'SWAP', 'BIN2NUM', 0xFFFF_FFFF_0000_0001n, 'MOD', 'ROT', 'MUL', 'ADD',
      'ADD', 'TOALTSTACK',
    );
    sb.pick('a1'); sb.roll('A1'); sb.roll('A2');
    sb.op(3, [],
      LFN.H_PUSH, 'INVOKE', 'TOALTSTACK',
      LFN.H_PUSH, 'INVOKE', 'TOALTSTACK',
      LFN.H_PUSH, 'INVOKE',
      'FROMALTSTACK', 'CAT', 'FROMALTSTACK', 'CAT',
      hPushTail, 'CAT', hPushId, 'DEFINE',
      0, 'TOALTSTACK',
    );
  }

  // ==================== Section 10: RAM Init/Final Slots (145 down to 142) ====================
  sb.roll('prStep'); sb.roll('nRamA'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  om('ramA'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.roll('prExtra');
  sb.pick('ramA'); sb.op(1, null, 'DUP', HFN.MULE_RAW, 'INVOKE'); sb.pick('ramA'); sb.op(2, null, LFN.SUB_R, 'INVOKE', FN.CANON17, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.pick('prElf'); sb.roll('ramAd'); sb.roll('prAddr'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.roll('prElf'); sb.roll('ramA'); sb.op(1, null, LFN.OM_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();

  // ==================== Section 9: f_sys (141 down to 130, len 12, factor ie*fSys) ====================
  {
    om('u0', 'nu0'); om('u1', 'nu1');
    mul('nu0', 'nu1', 'u00');
    beginSub('accSaved');
    mul('nu0', 'u1'); subR('newRd', 'rW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('u3'); subR('newRd', 'oldRd'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('u00'); subR('newRd', 'oldRd'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('u00'); sb.pick('oldRd'); sb.roll('exitCode'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('rs1V'); sb.pick('u0'); sb.pick('u1'); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 3, 'MUL', 'ADD'); pushH();
    // Scale sub by ns0!
    popCurAcc('sub'); sb.roll('sub'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('ns0'); sb.op(2, 'sub', FN.MULE_PK, 'INVOKE'); pushCurAcc('sub');

    mulR('s0', 'newRd'); pushH();
    mulR('s0', 'u1'); pushH();
    mulR('s0', 'u0'); pushH();
    mul('ns0', 'u0', 'ns0u0');
    sb.pick('u3'); sb.pick('ns0u0'); sb.pick('u1'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); pushH();
    sb.pick('u2'); sb.roll('ns0u0'); sb.roll('nu1'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); pushH();
    emitBoolLoop(['u0', 'u1']);
    sb.drop('nu0');
    endSubMerge(12, () => { mul('ie', 'fSys'); });
  }

  // ==================== Section 8: f_mem (129 down to 100, len 30, factor ie*fMem) ====================
  {
    om('uImm', 'isSt');
    om('w0', 'nw0'); om('w1', 'nw1');
    mul('nw0', 'nw1', 'sb00');
    mul('w0', 'nw1', 'sb01');
    mul('nw0', 'w1', 'sb10');
    mul('w0', 'w1', 'sb11');
    mul('isSt', 'ns0', 'stSh');
    mul('isSt', 'ns1', 'stSb');
    mul('isSt', 'sub11', 'stSw');
    mul('ns2', 'sub00', 'ldLb');
    mul('ns2', 'sub01', 'ldLh');
    mul('ns2', 'sub10', 'ldLw');
    mul('ns2', 'sub11', 'ldLbu');
    mul('uImm', 's2', 'ldLhu');

    beginSub('accSaved');
    // 126..129 (4 SH terms, factor stSh)
    for (const [rk, mk, sbk, sel] of [
      ['rr0', 'a0', 'b0', 'nw1'], ['rr1', 'a1_', 'b1', 'nw1'], ['rr2', 'a2_', 'b0', 'w1'], ['rr3', 'a3', 'b1', 'w1'],
    ]) { sb.pick(rk); sb.pick(mk); sb.pick(sbk); sb.pick(sel); }
    sb.op(16, [], LFN.STORE4_LOOP, 'INVOKE');
    popCurAcc('subSh'); sb.roll('subSh'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('stSh'); sb.op(2, 'subSh', FN.MULE_PK, 'INVOKE');
    // 122..125 (4 SB terms, factor stSb)
    sb.emit(0, 'TOALTSTACK');
    for (const [rk, mk, sel] of [
      ['rr0', 'a0', 'sb00'], ['rr1', 'a1_', 'sb01'], ['rr2', 'a2_', 'sb10'], ['rr3', 'a3', 'sb11'],
    ]) { sb.roll(rk); sb.pick(mk); sb.pick('b0'); sb.pick(sel); }
    sb.op(16, [], LFN.STORE4_LOOP, 'INVOKE');
    endSubMerge(4, () => { sb.roll('stSb'); }, 'subSh');
    sb.drop('b0'); sb.drop('b1'); sb.drop('isSt');

    // 121..114
    sb.pick('stSw'); subR('rW', 'bW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ldLw', 'rdNz'); subR('newRd', 'aW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('a0'); sb.pick('a1_'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('nw1'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.pick('a2_'); sb.pick('a3'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('w1'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.op(2, 'halfSel', 'ADD', FN.CANON17, 'INVOKE');
    mul('ldLhu', 'rdNz'); sb.pick('newRd'); sb.roll('halfSel'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ldLh', 'rdNz'); sb.pick('newRd');
    sb.pick('w3'); sb.pick('u3'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD');
    sb.pick('w2'); sb.op(2, null, 0xFFFF_0000n, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('ldLh'); sb.pick('u3');
    mulR('nw1', 'a1_'); mulR('w1', 'a3'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('ldLbu'); sb.pick('rdNz'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    subR('newRd', 'w3'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ldLb', 'rdNz'); sb.pick('newRd');
    sb.pick('w3'); sb.pick('w2'); sb.op(2, null, 0xFFFF_FF00n, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('ldLb'); subR('u3', 'w3'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    // 113..104
    sb.pick('w3');
    sb.roll('sb00'); sb.roll('a0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.roll('sb01'); sb.roll('a1_'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
    sb.roll('sb10'); sb.roll('a2_'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD');
    sb.roll('sb11'); sb.roll('a3'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); pushH();
    sb.drop('nw0'); sb.drop('nw1');
    sb.pick('uImm'); subR('rW', 'aW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('ldLh'); sb.roll('ldLhu'); sb.roll('stSh'); sb.op(3, null, 'ADD', 'ADD');
    sb.pick('w0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('ldLw'); sb.roll('stSw'); sb.op(2, 'lwSw', 'ADD');
    mulR('lwSw', 'w1'); pushH();
    sb.roll('lwSw'); sb.pick('w0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('u2'); sb.pick('w2'); sb.op(2, null, 8, 'LSHIFTNUM', 'ADD');
    sb.pick('u3'); sb.op(2, null, 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); pushH();
    sb.pick('w0'); sb.pick('w1'); sb.op(2, 'bOff', 'DUP', 'ADD', 'ADD');
    sb.pick('v0'); sb.pick('bOff'); sb.op(2, null, 'ADD');
    sb.pick('xW'); sb.op(2, null, LFN.SUB_R, 'INVOKE'); pushH();
    sb.roll('x0'); sb.roll('bOff'); sb.pick('u1'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 4, 'MUL', 'ADD'); pushH();
    sb.pick('u1'); sb.pick('u0'); sb.op(2, null, 2, 'LSHIFTNUM', 'SUB', FN.P_PK, 'INVOKE', 4, 'MUL', 'ADD'); pushH();
    sb.pick('xW'); sb.pick('v3'); sb.op(2, null, LFN.SH32, 'INVOKE', 'ADD');
    sb.pick('rs1V'); sb.pick('imm'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); pushH();
    emitBoolLoop(['v3', 'w0', 'w1', 'w2']);
    endSubMerge(30, () => { mul('ie', 'fMe'); });
  }

  // ==================== Section 7: f_div (99 down to 78, len 22, factor ie*fDiv) ====================
  {
    om('v0', 'nv0'); sb.pick('w2'); sb.op(1, 'nw2', HFN.ONE_M_PK, 'INVOKE');
    beginSub('accSaved');
    sb.pick('rdNz'); subR('newRd', 'v2'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('s1', 'v0'); subR('v2', 'aW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('s1', 'nv0', 's1nv0'); mul('ns1', 'nv0', 'ns1nv0');
    sb.pick('nw2'); sb.op(1, 'nw2_32', LFN.SH32, 'INVOKE');
    sb.pick('s1nv0'); subR('v2', 'xW');
    sb.pick('w0'); sb.pick('xW'); sb.op(1, null, 'DUP', 'ADD'); sb.pick('nw2_32'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(2, null, 'ADD'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ns1', 'v0'); sb.pick('v2'); sb.op(1, null, 0xFFFF_FFFFn, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('ns1nv0'); subR('v2', 'rW');
    sb.pick('v3'); sb.pick('rW'); sb.op(1, null, 'DUP', 'ADD'); sb.roll('nw2_32'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(2, null, 'ADD'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('s1nv0'); mul('xW', 'w3'); sb.pick('nw2'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('s1nv0'); sb.pick('w2'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('xW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('ns1nv0'); mul('rW', 'w3'); sb.roll('nw2'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('ns1nv0'); sb.pick('w2'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('rW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.drop('w3');
    sb.pick('aW'); sb.pick('w0');
    sb.pick('aW'); sb.op(1, null, 'DUP', 'ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'SWAP', 'SUB', POW2_32, 'ADD');
    sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(2, 'absA', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('bW'); sb.pick('w1');
    sb.pick('bW'); sb.op(1, null, 'DUP', 'ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'SWAP', 'SUB', POW2_32, 'ADD');
    sb.op(2, null, FN.MULE_PK, 'INVOKE'); sb.op(2, 'absB', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('nv0'); sb.pick('xW'); sb.pick('uW'); sb.op(2, null, 'ADD', '1ADD'); sb.pick('absB');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('nv0'); sb.pick('rW'); sb.roll('absB'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('xW'); sb.op(2, null, 'ADD'); sb.roll('absA'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('v3'); mulR('w0', 'w1'); sb.op(2, null, 'DUP', 'ADD', 'ADD');
    sb.pick('w0'); sb.pick('w1'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); pushH();
    popCurAcc('subS'); sb.roll('subS'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('ns0'); sb.op(2, 'subS', FN.MULE_PK, 'INVOKE');

    // Sub-block 84..87 (len 4, factor s0)
    sb.emit(0, 'TOALTSTACK');
    mul('s1', 'rdNz'); sb.pick('newRd');
    mulR('v0', 'aW'); mulR('nv0', 'xW'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ns1', 'rdNz'); sb.pick('newRd');
    sb.pick('v0'); sb.op(1, null, 0xFFFF_FFFFn, 'MUL'); mulR('nv0', 'rW'); sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('nv0'); sb.pick('xW'); sb.pick('uW'); sb.op(2, null, 'ADD', '1ADD'); sb.pick('bW');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('nv0'); mul('rW', 'bW'); sb.pick('xW'); sb.op(2, null, 'ADD'); sb.pick('aW');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    endSubMerge(4, 's0', 'subS');

    mulR('bW', 'v1'); sb.roll('nv0'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); pushH();
    mulR('v0', 'bW'); pushH();
    emitBoolLoop(['v0', 'w0', 'w1', 'w2']);
    endSubMerge(22, () => { mul('ie', 'fDi'); });
  }

  // ==================== Section 6: f_mul (77 down to 69, len 9, factor ie*fMul) ====================
  {
    beginSub('accSaved');
    sb.pick('rdNz'); sb.pick('newRd');
    mulR('sub00', 'rW'); om('sub00'); sb.pick('uW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub11'); subR('uW', 'xW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('uW'); mulR('w0', 'bW'); sb.op(2, null, 'ADD');
    sb.pick('xW'); sb.op(2, null, 'SUB');
    sb.pick('v1'); sb.op(1, null, LFN.SH32, 'INVOKE');
    sb.op(2, 'msu', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD', FN.CANON17, 'INVOKE');
    mulR('sub10', 'msu'); pushH();
    sb.pick('sub01'); sb.roll('msu'); mul('w1', 'aW'); sb.op(2, null, 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('xW'); sb.op(1, null, 0xFFFF_FFFFn, LFN.SUB_R, 'INVOKE');
    sb.pick('v0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE', '1SUB', FN.P_PK, 'INVOKE', 'ADD'); pushH();
    sb.pick('rW'); sb.pick('xW'); sb.op(2, null, LFN.SH32, 'INVOKE', 'ADD');
    mul('aW', 'bW'); sb.op(2, null, LFN.SUB_R, 'INVOKE'); pushH();
    sb.pick('v1'); sb.pick('v1'); sb.op(1, null, 1, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.pick('v1'); sb.op(1, null, 2, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    emitBoolLoop(['w0', 'w1']);
    endSubMerge(9, () => { mul('ie', 'fMu'); });
  }

  // ==================== Section 5: f_shift (68 down to 61, len 8, factor ie*fShift) ====================
  {
    beginSub('accSaved');
    sb.pick('xW'); sb.roll('uW'); sb.op(2, null, 'ADD', '1ADD');
    sb.pick('v0'); sb.op(2, 'shRem', LFN.SUB_R, 'INVOKE', FN.CANON17, 'INVOKE');
    mulR('rW', 'v0'); sb.pick('xW'); sb.op(2, 'rV0x', 'ADD', FN.CANON17, 'INVOKE');
    sb.pick('rdNz'); subR('newRd', 'rW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mulR('sub10', 'shRem'); pushH();
    sb.pick('sub10'); sb.pick('rV0x'); sb.pick('aW'); sb.op(2, null, 'SUB');
    sb.pick('w0'); sb.op(1, null, LFN.SH32, 'INVOKE');
    sb.pick('v0'); sb.op(1, null, 1, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub01'); sb.roll('shRem'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub01'); sb.roll('rV0x'); sb.pick('aW'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub00'); sb.roll('u3'); sb.roll('x3'); sb.op(2, null, 'DUP', 'ADD', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub00'); mul('aW', 'v0'); sb.pick('rW'); sb.op(2, null, 'SUB');
    sb.pick('xW'); sb.op(1, null, LFN.SH32, 'INVOKE');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    emitBoolLoop(['w0']);
    endSubMerge(8, () => { mul('ie', 'fSh'); });
  }

  // ==================== Section 4: f_bit (60 down to 57, len 4, factor ie*fBit) ====================
  {
    beginSub('accSaved');
    sb.pick('rdNz'); subR('newRd', 'rW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('aW'); sb.pick('bW'); sb.op(2, 'abSum', 'ADD');
    sb.pick('sub10'); sb.pick('rW');
    sb.pick('abSum'); sb.pick('xW'); sb.op(2, null, 'ADD', INV_2, 'MUL', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub01'); sb.pick('rW');
    sb.roll('abSum'); sb.pick('xW'); sb.op(2, null, LFN.SUB_R, 'INVOKE', INV_2, 'MUL', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub00'); subR('rW', 'xW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    endSubMerge(4, () => { mul('ie', 'fBi'); });
  }

  // ==================== Single Constraint 56 ====================
  mul('iet', 'fCt'); sb.pick('nPc');
  mulR('v2', 'xW'); om('v2'); sb.pick('pc4'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
  sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
  sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();

  // ==================== Section 3: f_ctrl (55 down to 36, len 20, factor ie*fCtrl) ====================
  {
    subR('v2', 'v0', 'v2mv0');
    sb.pick('v2'); sb.pick('v0'); sb.op(2, 'v2pv0m1', 'ADD', 1, LFN.SUB_R, 'INVOKE');
    beginSub('accSaved');
    mulR('sub11', 'v2pv0m1'); pushH();
    mulR('sub10', 'v2mv0'); pushH();
    mulR('s1', 'uCmp'); pushH();
    mulR('sub01', 'v2pv0m1'); pushH();
    mulR('sub00', 'v2mv0'); pushH();
    mulR('ns1', 'sCmp'); pushH();
    popCurAcc('subS2'); sb.roll('subS2'); sb.op(1, null, FN.CANON17, 'INVOKE'); sb.pick('s2'); sb.op(2, 'subS2', FN.MULE_PK, 'INVOKE');

    sb.emit(0, 'TOALTSTACK');
    sb.pick('sub11'); sb.roll('v2pv0m1'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('sub10'); sb.roll('v2mv0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    subR('aW', 'bW', 'abDiff');
    sb.pick('s1'); sb.pick('abDiff'); sb.roll('v1'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    om('v0'); sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('s1', 'v0'); sb.roll('abDiff'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('ns1', 'rdNz'); subR('newRd', 'pc4'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.pick('ns1'); om('v2'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    endSubMerge(6, 'ns2', 'subS2');

    mul('ns2', 'sub01', 'isJalr');
    sb.pick('v3'); sb.op(1, 'v3_32', LFN.SH32, 'INVOKE');
    om('isJalr');
    sb.pick('xW'); sb.pick('v3_32'); sb.op(2, null, 'ADD');
    sb.pick('pc'); sb.pick('imm'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('isJalr');
    sb.roll('xW'); sb.pick('w2'); sb.op(2, null, 'ADD'); sb.roll('v3_32'); sb.op(2, null, 'ADD');
    sb.pick('rs1V'); sb.pick('imm'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    emitBoolLoop(['v0', 'v2', 'v3', 'w0', 'w1', 'w2']);
    sb.drop('v2'); sb.drop('v3'); sb.drop('w2');
    endSubMerge(20, () => { mul('ie', 'fCt'); });
  }

  // ==================== Section 2: f_arith (35 down to 26, len 10, factor ie*fArith) ====================
  {
    beginSub('accSaved');
    mul('ns2', 's1', 'faCmp');
    sb.pick('rdNz'); sb.pick('newRd');
    om('faCmp'); sb.pick('rW'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.roll('faCmp'); sb.pick('v0'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE');
    sb.op(2, null, 'ADD', FN.CANON17, 'INVOKE');
    sb.op(2, null, LFN.SUB_R, 'INVOKE'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('s2', 'sub01');
    sb.pick('rW'); sb.pick('v0_32'); sb.op(2, null, 'ADD');
    sb.pick('pc'); sb.pick('imm'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    mul('s2', 'sub00'); subR('rW', 'imm'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    beginSub('subA1');
    mulR('sub11', 'uCmp'); pushH();
    sb.roll('sub10'); sb.roll('sCmp'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('sub01'); sb.roll('uCmp'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    sb.roll('sub00'); sb.roll('rW'); sb.roll('v0_32'); sb.op(2, null, 'ADD');
    sb.pick('aW'); sb.pick('bW'); sb.op(2, null, 'ADD');
    sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
    sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
    endSubMerge(4, () => { sb.roll('ns2'); }, 'subA1');
    sb.drop('sub11'); sb.drop('ns1');
    emitBoolLoop(['v0', 'w0', 'w1']);
    sb.drop('v0'); sb.drop('w0'); sb.drop('w1');
    endSubMerge(10, () => { mul('ie', 'fAr'); });
  }

  // ==================== Section 1: Boundaries, Booleanity, HALT Freeze (25 down to 0) ====================
  mul('fSys', 'ns0'); sb.roll('u00'); sb.op(2, 'isHE', FN.MULE_PK, 'INVOKE');
  sb.drop('ns0');
  subR('nPc', 'pc', 'npcMpc');
  mul('iet', 'isHE'); sb.pick('npcMpc'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.pick('iet');
  sb.pick('nHalt0'); sb.pick('fCt'); sb.op(2, null, 'SUB'); sb.pick('isHE');
  sb.op(2, null, 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD');
  sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('nPc'); sb.roll('pc4'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.pick('iet'); sb.roll('nHalt0'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('nHalt'); sb.roll('isHE'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.pick('act'); om('fSys'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  om('rdNz'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('newRd'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  mul('act', 'uImm'); sb.roll('bW'); sb.roll('imm'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.roll('act'); om('fMe'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.roll('aW'); sb.roll('rs1V'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.roll('iet'); sb.pick('halt'); sb.op(2, 'ietH', FN.MULE_PK, 'INVOKE');
  sb.pick('ietH'); sb.roll('npcMpc'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  sb.roll('ietH'); sb.roll('nHalt'); sb.op(1, null, LFN.OM_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  mul('ie', 'halt'); sb.roll('sumF7'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  beginSub('accSaved');
  emitBoolLoop(['halt', 'fAr', 'fCt', 'fBi', 'fSh', 'fMu', 'fDi', 'fMe', 'fSys', 's0', 's1', 's2', 'uImm', 'rdNz']);
  endSubMerge(14, 'ie');
  sb.roll('eqLE'); om('halt'); sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();
  mulR('eqZ', 'halt'); pushH();
  sb.roll('eqZ'); sb.roll('pc'); sb.roll('pcInit'); sb.op(2, null, LFN.SUB_R, 'INVOKE');
  sb.op(2, null, HFN.MULE_RAW, 'INVOKE'); pushH();

  // Pop [acc] from altstack, convert acc -> 24B, clean frame!
  sb.push('res24', 'FROMALTSTACK', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');
  const nRem = sb.frame.length - 1;
  sb.op(nRem + 1, ['res24'],
    'TOALTSTACK',
    nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK',
  );

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([...Object.values(FN), ...Object.values(HFN), ...reservedIds, entryId, hPushId, 98, 99]);
  const frozenOrigIds = new Set([LFN.RECON4, LFN.BOOL_LOOP, LFN.M_BLK, LFN.STORE4_LOOP, LFN.OM_R, LFN.SUB_R, LFN.SH32, LFN.H_PUSH, LFN.UNP_CHUNK96]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, minSave: 10, maxOutlines: 180, skipLoops: true}).bytecode;
}

// ========================================================================= 2. buildRv32LeafBlob()
// Contract:
//   Stack in:  [r_zc(216B), col(1536B), next(96B), pub_row(264B), gamma(24B), beta(24B), r_group(96B), lambda(24B)]
//   Stack out: [leaf_v(24B)]
export function buildRv32LeafBlob({compact = true, reservedIds = new Set(), entryId = 99} = {}) {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  const RECON4_L = 111, OM_R_L = 112, UNP24_L = 113, SUB_R_L = 114;
  const FOLD5_C = 115, COMB4_ACC = 120, EQ_DBL = 122, HORN2 = 123, BIN4 = 124;
  // Runtime closure IDs (disjoint from FN/HFN 0..57, blobAir's 0, and IN 2 loader's 125..127!)
  const D_U8_DYN = 117, D_FP4_DYN = 118;

  // 111. RECON4_L: [b0, b1, b2, b3] -> [canon(b0 + 256*b1 + 65536*b2 + 16777216*b3)]
  def(RECON4_L,
    24, 'LSHIFTNUM',
    'SWAP', 16, 'LSHIFTNUM', 'ADD',
    'SWAP', 8, 'LSHIFTNUM', 'ADD',
    'ADD', FN.CANON17, 'INVOKE',
  );

  // 124. BIN4: [b0, b1, b2, b3] -> [canon(b0 + 2*b1 + 4*b2 + 8*b3)]
  def(BIN4,
    3, 'LSHIFTNUM',
    'SWAP', 2, 'LSHIFTNUM', 'ADD',
    'SWAP', 1, 'LSHIFTNUM', 'ADD',
    'ADD', FN.CANON17, 'INVOKE',
  );

  // 123. HORN2: [acc, d, n] -> [acc'] (base-2 Horner over n contiguous stack items starting at depth d)
  def(HORN2,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      'SWAP', 'DUP', 'ADD', 'OVER', 'PICK', 'ADD', 'SWAP', '1ADD',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL', '2DROP',
  );

  // 112. OM_R_L: [a] -> [P_PK + 1 - a] (< 2*P, ZERO CANON17!)
  def(OM_R_L, FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB');

  // 114. SUB_R_L: [a, b] -> [a - b + P_PK] (< 2*P, ZERO CANON17!)
  def(SUB_R_L, 'SUB', FN.P_PK, 'INVOKE', 'ADD');

  // 108. NEG_R: [a] -> [P_PK - a] (<= P_PK, ZERO CANON17!)
  def(LFN.NEG_R, FN.P_PK, 'INVOKE', 'SWAP', 'SUB');

  // 115. FOLD5_C: [x_5lane] -> [canon(fold5(x_5lane))] (deferred w^3=7 fold + CANON17!)
  def(FOLD5_C,
    5 * SL, 'NUM2BIN', 3 * SL, 'SPLIT',
    'BIN2NUM', 7, 'MUL', 'SWAP', 'BIN2NUM', 'ADD',
    FN.CANON17, 'INVOKE',
  );

  // 113. UNP24_L: [blob_24kB] -> [v0..v_{k-1}] (44 B compact 1-copy pack1 loop!)
  def(UNP24_L,
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      ...pack1,
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // 122. EQ_DBL: [v_0..v_{n-1}, r, n] -> [lo_0..lo_{n-1}, hi_{n-1}..hi_0]
  def(EQ_DBL,
    'DUP', 'BEGIN',
      '1SUB', 'TOALTSTACK',
      'DUP', '1ADD', 'ROLL',
      2, 'PICK', 'OVER', FN.MULE_PK, 'INVOKE',
      'SWAP', 'OVER', SUB_R_L, 'INVOKE',
      2, 'PICK', 4, 'NUMEQUAL', 'IF', FN.CANON17, 'INVOKE', 'ENDIF',
      3, 'ROLL', 3, 'ROLL',
      3, 'ROLL', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
      'DUP', 'NOT',
    'UNTIL', 'DROP', 'SWAP', 'DROP',
    'BEGIN', '1SUB', 'FROMALTSTACK', 'SWAP', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );

  // 97. EXPAND_EQ4: [r03_96B] -> [e3, e2, e1, e0, e4, e5, e6, e7, e15, e14, e13, e12, e8, e9, e10, e11]
  def(LFN.EXPAND_EQ4,
    UNP24_L, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK',
    '2DUP', FN.MULE_PK, 'INVOKE',
    2, 'PICK', 'OVER', SUB_R_L, 'INVOKE',
    'ROT', 2, 'PICK', SUB_R_L, 'INVOKE',
    'SWAP',
    3, 'ROLL', OM_R_L, 'INVOKE', 2, 'PICK', 'SUB', FN.P_PK, 'INVOKE', 'DUP', 'ADD', 'ADD',
    'FROMALTSTACK', 4, EQ_DBL, 'INVOKE',
    'FROMALTSTACK', 8, EQ_DBL, 'INVOKE',
  );

  // 106. DT_LO: [ts, prev, hi] -> [canon(ts - prev - 1 - 256*hi + 260*P_PK)]
  def(LFN.DT_LO,
    8, 'LSHIFTNUM', 'ROT', 'ROT', 'SUB', '1SUB', 'SWAP', 'SUB',
    FN.P_PK, 'INVOKE', 260, 'MUL', 'ADD', FN.CANON17, 'INVOKE',
  );

  // 120. COMB4_ACC (deferred FOLD5!): [lam, tot5, n0..n3, d0..d3, eq] -> [lam, tot5 + eq*COMB4_GEN(n, d, lam)]
  //      Keeps `lam` persistent right below `tot5` -> eliminates 8x `pick('lam')` (-24 B)!
  {
    const sb = new StackBuilder(['lam', 'tot5', 'n0', 'n1', 'n2', 'n3', 'd0', 'd1', 'd2', 'd3', 'eq']);
    sb.pick('d0'); sb.pick('d1'); sb.op(2, 'd01', FN.MULE_PK, 'INVOKE');
    sb.pick('d2'); sb.pick('d3'); sb.op(2, 'd23', FN.MULE_PK, 'INVOKE');
    sb.roll('n0'); sb.roll('d1'); sb.op(2, null, 'MUL');
    sb.roll('n1'); sb.roll('d0'); sb.op(3, null, 'MUL', 'ADD');
    sb.pick('lam'); sb.pick('d01'); sb.op(3, 'p01L', 'MUL', 'ADD', FOLD5_C, 'INVOKE');
    sb.roll('n2'); sb.roll('d3'); sb.op(2, null, 'MUL');
    sb.roll('n3'); sb.roll('d2'); sb.op(3, 'p23', 'MUL', 'ADD', FOLD5_C, 'INVOKE');
    sb.roll('d23'); sb.roll('p01L'); sb.op(2, null, 'MUL');
    sb.roll('d01'); sb.roll('p23'); sb.op(3, null, 'MUL', 'ADD', FOLD5_C, 'INVOKE');
    sb.roll('eq'); sb.op(2, null, 'MUL');
    sb.roll('tot5'); sb.op(2, 'out', 'ADD');
    def(COMB4_ACC, ...sb.finish());
  }

  // 96. COMB4_SAME_SQ (deferred FOLD5!): [d0, d1, d2, d3, eq] -> [eq*S (5-lane), (eq*d01)*d23 (5-lane)]
  {
    const sb = new StackBuilder(['d0', 'd1', 'd2', 'd3', 'eq']);
    sb.pick('d0'); sb.pick('d1'); sb.op(2, 'd01', FN.MULE_PK, 'INVOKE');
    sb.pick('d2'); sb.pick('d3'); sb.op(2, 'd23', FN.MULE_PK, 'INVOKE');
    sb.roll('d0'); sb.roll('d1'); sb.op(2, null, 'ADD'); sb.pick('d23'); sb.op(2, null, 'MUL');
    sb.roll('d2'); sb.roll('d3'); sb.op(2, null, 'ADD'); sb.pick('d01'); sb.op(3, null, 'MUL', 'ADD', FOLD5_C, 'INVOKE');
    sb.pick('eq'); sb.op(2, 'eS', 'MUL');
    sb.roll('eq'); sb.roll('d01'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
    sb.roll('d23'); sb.op(2, 'eQ', 'MUL');
    def(LFN.COMB4_SAME_SQ, ...sb.finish());
  }

  // 105. GRP_U8_4 (uses runtime closure D_U8_DYN! No ng1/bU8 args needed -> saves 30 B + 25k ops!):
  //      [v0, v1, v2, v3, eq] -> [eS_5lane, eQ_5lane]
  def(LFN.GRP_U8_4,
    'TOALTSTACK',
    4,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      D_U8_DYN, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK',
    LFN.COMB4_SAME_SQ, 'INVOKE',
  );

  // 103. XOR4_LOOP (inlined D_FP4! saves 8 B + 2.4k ops): [(a,b,c)x4, ng1, ng2, ng3, bXor, eq] -> [eS_5lane, eQ_5lane]
  def(LFN.XOR4_LOOP,
    'TOALTSTACK',
    4,
    'BEGIN',
      '1SUB', 'TOALTSTACK',
      3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'PICK',
      10, 'ROLL', 10, 'ROLL', 10, 'ROLL',
      4, 'ROLL', 'MUL',
      'SWAP', 4, 'ROLL', 'MUL', 'ADD',
      'SWAP', 3, 'ROLL', 'MUL', 'ADD', 'ADD', FOLD5_C, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK',
    LFN.COMB4_SAME_SQ, 'INVOKE',
  );

  const sb = new StackBuilder(['rzc', 'col', 'nxt', 'pr', 'gam', 'bet', 'rg', 'lam']);

  const mul = (a, b, out = null) => { sb.pick(a); sb.pick(b); sb.op(2, out, FN.MULE_PK, 'INVOKE'); };
  const om = (a, out = null) => { sb.pick(a); sb.op(1, out, OM_R_L, 'INVOKE'); };
  const neg = (a, out = null) => { sb.pick(a); sb.op(1, out, LFN.NEG_R, 'INVOKE'); };

  // 1. Unpack col(64 EFs) via 4x384B pre-split + 4-iter UNP24_L loop!
  sb.roll('col');
  sb.op(1, Array.from({length: 64}, (_, i) => `c${i}`),
    768, 'SPLIT', 384, 'SPLIT', 'TOALTSTACK', 'TOALTSTACK',
    384, 'SPLIT', 'TOALTSTACK', 'TOALTSTACK',
    4, 'BEGIN', '1SUB', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', UNP24_L, 'INVOKE', 'FROMALTSTACK', 'DUP', 'NOT', 'UNTIL', 'DROP',
  );
  sb.roll('nxt'); sb.op(1, ['nRamA', 'nRamAd'], 48, 'SPLIT', 'NIP', UNP24_L, 'INVOKE');
  // Unpack ALL 11 EFs of pr in ONE 3-byte call to UNP24_L (saves 52 B!)
  sb.roll('pr');
  sb.op(1, ['pRomA', 'pRomFp', '_p2', '_p3', 'pRamI', '_p5', 'pRamS', 'pInA', 'pInFp', 'pOutA', 'pOutFp'], UNP24_L, 'INVOKE');

  // 2. RowCoords for Leaf
  sb.roll('rzc'); sb.op(1, ['rx0', 'rx1', 'rx2', 'rx3', 'rx4', 'rx5', 'rx6', 'rx7', 'rx8'], UNP24_L, 'INVOKE');
  sb.pick('rx0'); sb.pick('rx1'); sb.pick('rx2'); sb.pick('rx3'); sb.op(4, 'b4V', BIN4, 'INVOKE');
  sb.pick('rx4'); sb.pick('rx5'); sb.pick('rx6'); sb.pick('rx7'); sb.op(4, 'a4V', BIN4, 'INVOKE');
  sb.pick('b4V'); sb.pick('a4V'); sb.op(2, null, 4, 'LSHIFTNUM', 'ADD');
  sb.pick('rx8'); sb.op(2, 'rowV', 8, 'LSHIFTNUM', 'ADD', FN.CANON17, 'INVOKE');
  // 2-iter loop for x01, x23 (saves 12 B!)
  sb.pick('rx4'); sb.pick('rx0'); sb.pick('rx5'); sb.pick('rx1');
  sb.pick('rx6'); sb.pick('rx2'); sb.pick('rx7'); sb.pick('rx3');
  sb.op(8, ['x01', 'x23'],
    2, 'BEGIN', '1SUB', 'TOALTSTACK',
      'MUL', 'DUP', 'ADD', 'ROT', 'ROT', 'MUL', 'ADD', FOLD5_C, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.pick('a4V'); sb.pick('b4V'); sb.op(2, null, 'ADD', FN.P_PK, 'INVOKE', 10, 'MUL', 'ADD');
  sb.roll('x01'); sb.op(2, null, 'DUP', 'ADD', 'SUB');
  sb.roll('x23'); sb.op(2, 'xor4V', 3, 'LSHIFTNUM', 'SUB', FN.CANON17, 'INVOKE');

  // Loopified p2sh = (1+rx0) * (1+3*rx1) * (1+15*rx2) * (1+255*rx3) * (1+65535*rx4) (saves 30 B!)
  sb.pick('rx4'); sb.push(null, 65535n);
  sb.pick('rx3'); sb.push(null, 255n);
  sb.pick('rx2'); sb.push(null, 15n);
  sb.pick('rx1'); sb.push(null, 3n);
  sb.pick('rx0'); sb.op(9, 'p2sh',
    '1ADD', 4,
    'BEGIN',
      '1SUB', 'TOALTSTACK',                                   // [..., rx, mult, acc]
      'TOALTSTACK', 'MUL', '1ADD', FN.CANON17, 'INVOKE',
      'FROMALTSTACK', FN.MULE_PK, 'INVOKE',
      'FROMALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP',
  );
  sb.pick('rx8'); sb.pick('rx7'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('rx6'); sb.op(2, 'isBl', FN.MULE_PK, 'INVOKE');
  sb.pick('isBl'); sb.op(1, 'ie', OM_R_L, 'INVOKE', FN.CANON17, 'INVOKE');
  sb.roll('isBl'); om('rx5'); sb.op(2, 'isBlG', FN.MULE_PK, 'INVOKE');
  sb.pick('rx8'); sb.op(1, 'isL256', OM_R_L, 'INVOKE');
  sb.pick('rx5'); sb.pick('rx6'); sb.pick('rx7'); sb.pick('isL256');
  sb.op(4, 'isL32', 3, 'BEGIN', '1SUB', 'TOALTSTACK', 'SWAP', OM_R_L, 'INVOKE', FN.MULE_PK, 'INVOKE', 'FROMALTSTACK', 'DUP', 'NOT', 'UNTIL', 'DROP');
  sb.pick('ie'); sb.pick('isL32'); sb.op(2, 'isG32', SUB_R_L, 'INVOKE', FN.CANON17, 'INVOKE');

  // 3. Loopified RECON4 for aW (c27..30), bW (c31..34), rW (c35..38)
  {
    const dC27 = sb.depth('c27');
    sb.pushMany(['aW', 'bW', 'rW'],
      dC27 + 1, 3,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'DUP', 'PICK', 'OVER', 'PICK', 2, 'PICK', 'PICK', 3, 'PICK', 'PICK',
        RECON4_L, 'INVOKE', 'SWAP', 3, 'SUB',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
  }

  // Loopified fSys = 1 - (c1 + c2 + ... + c8)
  {
    const dC1 = sb.depth('c1');
    sb.push('fSys',
      0, dC1 + 2, 8,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'DUP', 'PICK', 'ROT', 'ADD', 'SWAP', '1SUB',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', '2DROP',
      FN.P_PK, 'INVOKE', 8, 'MUL', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE',
    );
  }

  sb.pick('ie'); sb.op(1, 'nie', LFN.NEG_R, 'INVOKE');
  om('c1'); sb.pick('ie'); sb.op(2, 'act', FN.MULE_PK, 'INVOKE');
  neg('act', 'nAct');
  mul('ie', 'c8', 'actMem'); neg('actMem', 'nActMem');
  mul('nie', 'c4', 'nb');
  mul('nie', 'c5', 'nActSh');
  // Share c6+c7 between actU and actBM (saves 6 B!)
  sb.pick('c6'); sb.pick('c7'); sb.op(2, 'c67', 'ADD');
  sb.pick('c5'); sb.pick('c8'); sb.pick('c67'); sb.op(3, null, 'ADD', 'ADD');
  sb.pick('nie'); sb.op(2, 'actU', FN.MULE_PK, 'INVOKE');
  sb.pick('c2'); sb.pick('c3'); sb.roll('c67'); sb.op(3, null, 'ADD', 'ADD');
  sb.roll('nie'); sb.op(2, 'actBM', FN.MULE_PK, 'INVOKE');
  sb.pick('actBM'); sb.pick('nActSh'); sb.op(2, 'actAM', 'ADD');

  // Loopified ctl via HORN2 (saves 18 B!)
  {
    sb.pick('c18');
    sb.op(1, null, sb.depth('c12') + 1, 4, HORN2, 'INVOKE');
    sb.pick('fSys'); sb.op(2, null, 'SWAP', 'DUP', 'ADD', 'ADD');
    sb.op(1, 'ctl', sb.depth('c8') + 1, 7, HORN2, 'INVOKE', FN.CANON17, 'INVOKE');
  }
  om('c12'); sb.pick('bW'); sb.op(2, 'rs2E', FN.MULE_PK, 'INVOKE');

  sb.pick('rowV'); sb.op(1, ['ts0', 'ts1', 'ts2', 'ts3'], '1ADD', 2, 'LSHIFTNUM', FN.CANON17, 'INVOKE', 'DUP', '1ADD', 'OVER', 2, 'ADD', 2, 'PICK', 3, 'ADD');
  // Loopified dt1L, dt2L, dtdL
  {
    const dTs0 = sb.depth('ts0');
    const dC21 = sb.depth('c21');
    sb.pushMany(['dt1L', 'dt2L', 'dtdL'],
      dTs0 + 2, dC21 + 2, 3,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'OVER', 'PICK',
        'OVER', '1ADD', 'PICK',
        2, 'PICK', '1SUB', 'PICK',
        LFN.DT_LO, 'INVOKE',
        'ROT', 'ROT',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', 'DROP', '2DROP',
    );
  }
  sb.pick('ts3'); sb.pick('c48'); sb.pick('c49'); sb.op(3, 'dtmL', LFN.DT_LO, 'INVOKE');

  sb.roll('nRamAd'); sb.pick('c61'); sb.op(2, null, SUB_R_L, 'INVOKE', INV_4, 'MUL', FN.CANON17, 'INVOKE');
  sb.op(1, null, '1SUB');
  sb.pick('c55'); sb.op(2, 'rStL', 8, 'LSHIFTNUM', 'SUB', FN.P_PK, 'INVOKE', 260, 'MUL', 'ADD', FN.CANON17, 'INVOKE');
  sb.roll('pRamS'); sb.roll('nRamA'); sb.op(2, 'rStN', FN.MULE_PK, 'INVOKE', LFN.NEG_R, 'INVOKE');

  // 4. Expand eq_g[0..15] & unpack gam, bet, lam RIGHT AT TOP OF STACK!
  sb.roll('rg');
  sb.op(1, [
    'eq3', 'eq2', 'eq1', 'eq0', 'eq4', 'eq5', 'eq6', 'eq7',
    'eq15', 'eq14', 'eq13', 'eq12', 'eq8', 'eq9', 'eq10', 'eq11',
  ], LFN.EXPAND_EQ4, 'INVOKE');
  sb.roll('gam'); sb.op(1, 'g1', UNP24_L, 'INVOKE');
  sb.roll('bet'); sb.op(1, 'bet', UNP24_L, 'INVOKE');
  sb.roll('lam'); sb.op(1, 'lam', UNP24_L, 'INVOKE');
  sb.pick('g1'); sb.op(1, 'g2', 'DUP', FN.MULE_PK, 'INVOKE');
  sb.pick('g2'); sb.pick('g1'); sb.op(2, 'g3', FN.MULE_PK, 'INVOKE');
  sb.roll('g1'); sb.op(1, 'ng1', LFN.NEG_R, 'INVOKE');
  sb.roll('g2'); sb.op(1, 'ng2', LFN.NEG_R, 'INVOKE');
  sb.pick('g3'); sb.op(1, 'ng3', LFN.NEG_R, 'INVOKE');

  // Chain bReg (bet-2), bRam (bet-3), bU8 (bet-6), bXor (bet-7) in 9 B instead of 28 B (-19 B)!
  sb.pick('bet');
  sb.op(1, ['bReg', 'bRam', 'bU8', 'bXor'],
    2, SUB_R_L, 'INVOKE',
    'DUP', '1SUB',
    'DUP', 3, 'SUB',
    'DUP', '1SUB',
  );

  // Precompute ieSy before tot5 so [lam, tot5] sit right at the bottom of EVERY COMB4_ACC call!
  mul('ie', 'fSys', 'ieSy');

  // Build runtime closures D_U8_DYN (117) and D_FP4_DYN (118) using branchless 52B push+BIN2NUM + pinned FOLD5_C (saves 55 B)!
  {
    const foldTail = asm('ADD', FOLD5_C, 'INVOKE');
    const opMul = asm('MUL');
    const opMulSwap = asm('MUL', 'SWAP');
    const opMulAddSwap = asm('MUL', 'ADD', 'SWAP');
    const opMulAdd = asm('MUL', 'ADD');
    // 4-iter branchless push52 encoder for [ng1, ng2, ng3, bU8]:
    sb.pick('ng1'); sb.pick('ng2'); sb.pick('ng3'); sb.roll('bU8');
    sb.op(4, ['eNg1', 'eNg2', 'eNg3', 'eBU8'],
      4, 'BEGIN', '1SUB', 'TOALTSTACK',
        52, 'NUM2BIN', Uint8Array.of(52), 'SWAP', 'CAT', Uint8Array.of(0x81), 'CAT',
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT',
      'UNTIL', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    );
    // D_U8_DYN: <ng1> MUL <bU8> ADD FOLD5_C INVOKE
    sb.pick('eNg1'); sb.roll('eBU8');
    sb.op(2, [], opMul, 'SWAP', 'CAT', 'CAT', foldTail, 'CAT', D_U8_DYN, 'DEFINE');
    // D_FP4_DYN: <ng3> MUL SWAP <ng2> MUL ADD SWAP <ng1> MUL ADD ADD FOLD5_C INVOKE
    sb.roll('eNg3'); sb.roll('eNg2'); sb.roll('eNg1');
    sb.op(3, [],
      'TOALTSTACK', 'TOALTSTACK',
      opMulSwap, 'CAT',
      'FROMALTSTACK', 'CAT', opMulAddSwap, 'CAT',
      'FROMALTSTACK', 'CAT', opMulAdd, 'CAT',
      foldTail, 'CAT', D_FP4_DYN, 'DEFINE',
    );
  }

  const dU8 = (v, out = null) => { sb.pick(v); sb.op(1, out, D_U8_DYN, 'INVOKE'); };
  const dFp4 = (bTag, a, b, c) => {
    sb.pick(bTag); sb.pick(a); sb.pick(b); sb.pick(c); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  };
  const dFp3From = (baseVar, deltaOps, a, b) => {
    sb.pick(baseVar); sb.op(1, null, ...deltaOps);
    sb.pick(a); sb.pick(b); sb.push(null, 0); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  };

  // Place [lam, tot5] at top of stack so COMB4_ACC reads `lam` persistently without 8x `pick('lam')` (-24 B!)
  sb.roll('lam');
  sb.push('tot5', 0);
  const accGen = (g, foldTot = false) => {
    sb.roll(`eq${g}`);
    sb.op(11, ['lam', 'tot5'], COMB4_ACC, 'INVOKE', ...(foldTot ? [FOLD5_C, 'INVOKE'] : []));
  };

  // ---- G0 ----
  sb.pick('nAct'); mul('pRomA', 'c59'); sb.pick('nAct'); sb.pick('act');
  sb.pick('bReg'); sb.op(1, null, '1ADD'); // bet - TAG_ROM(1) = bReg + 1!
  sb.pick('c0'); sb.pick('ctl'); sb.pick('c13'); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  sb.push(null, 0); sb.pick('c14'); sb.pick('c15'); sb.pick('c16'); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  sb.pick('g3'); sb.op(3, null, 'MUL', 'ADD', FOLD5_C, 'INVOKE');
  sb.pick('bet'); sb.pick('pRomFp'); sb.op(2, null, SUB_R_L, 'INVOKE');
  dFp4('bReg', 'c14', 'c17', 'c21');
  dFp4('bReg', 'c14', 'c17', 'ts0');
  accGen(0);

  // ---- G1 ----
  sb.pick('nAct'); sb.pick('nAct'); sb.pick('act'); sb.pick('nActMem');
  dFp4('bReg', 'c15', 'rs2E', 'c22');
  dFp4('bReg', 'c13', 'c19', 'c23');
  dFp4('bReg', 'c13', 'c20', 'ts2');
  dFp4('bRam', 'c47', 'aW', 'c48');
  accGen(1);

  // ---- G2 ----
  sb.pick('act'); sb.pick('actMem'); sb.pick('isL32'); neg('isL32');
  dFp4('bReg', 'c15', 'rs2E', 'ts1');
  dFp4('bRam', 'c47', 'rW', 'ts3');
  sb.pick('bReg'); sb.pick('rowV'); sb.push(null, 0); sb.push(null, 0); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  dFp4('bReg', 'rowV', 'c62', 'c63');
  accGen(2);

  // ---- G3 ----
  mul('isG32', 'c60'); sb.op(1, [null, null], 'DUP', LFN.NEG_R, 'INVOKE');
  sb.pick('rx0'); sb.op(1, null, 'DUP', 'ADD', FN.P_PK, 'INVOKE', 'DUP', 'ADD', '1ADD', 'SWAP', 'SUB');
  sb.pick('isBlG'); sb.op(2, null, FN.MULE_PK, 'INVOKE');
  sb.pick('nActSh');
  sb.pick('bRam'); sb.pick('c61'); sb.pick('pRamI'); sb.push(null, 0); sb.op(4, null, D_FP4_DYN, 'INVOKE');
  dFp4('bRam', 'c61', 'c62', 'c63');
  dFp3From('bXor', [2, 'SUB'], 'c27', 'c28'); // TAG_BLIND(9) = bXor - 2!
  dFp3From('bXor', ['1SUB'], 'c31', 'c47');   // TAG_SHAMT(8) = bXor - 1!
  accGen(3, true);

  // ---- G4 ----
  mul('ieSy', 'c45'); sb.op(1, null, LFN.NEG_R, 'INVOKE');
  mul('pInA', 'c60');
  mul('ieSy', 'c46');
  neg('pOutA');
  dFp3From('bRam', ['1SUB'], 'c19', 'c20');   // TAG_PUB_IN(4) = bRam - 1!
  sb.pick('bet'); sb.pick('pInFp'); sb.op(2, null, SUB_R_L, 'INVOKE');
  dFp3From('bRam', [2, 'SUB'], 'c19', 'bW');  // TAG_PUB_OUT(5) = bRam - 2!
  sb.pick('bet'); sb.pick('pOutFp'); sb.op(2, null, SUB_R_L, 'INVOKE');
  accGen(4);

  // ---- G5 ----
  mul('isL256', 'c56'); mul('isL256', 'c57'); mul('isL256', 'c58'); sb.pick('nAct');
  dU8('rowV');
  dFp4('bXor', 'a4V', 'b4V', 'xor4V');
  dFp3From('bXor', ['1SUB'], 'rowV', 'p2sh'); // TAG_SHAMT(8) = bXor - 1!
  dU8('dt1L');
  accGen(5);

  // ---- G7 ----
  sb.pick('nAct'); sb.pick('nActMem'); sb.pick('nActMem'); sb.pick('rStN');
  dU8('c26'); dU8('dtmL'); dU8('c49'); dU8('rStL');
  accGen(7);

  // ---- G15 (uses COMB4_ACC + D_U8_DYN directly inside 2-iter loop!) ----
  sb.pick('rStN'); sb.pick('actAM'); sb.pick('actBM'); sb.push(null, 0);
  dU8('c55');
  sb.pick('c30'); sb.pick('c51'); sb.pick('c34'); sb.pick('c52');
  sb.op(4, [null, null],
    2, 'BEGIN', '1SUB', 'TOALTSTACK',
      7, 'LSHIFTNUM', 'SUB', FN.P_PK, 'INVOKE', 129, 'MUL', 'ADD', 'DUP', 'ADD', FN.CANON17, 'INVOKE',
      D_U8_DYN, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT',
    'UNTIL', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.push(null, 1);
  accGen(15, true);

  // ---- G6, G8, G9, G10, G11: G6 + 4-iter contiguous loop calling GRP_U8_4 (no ng1/bU8 args!) ----
  sb.pick('c24'); sb.pick('dt2L'); sb.pick('c25'); sb.pick('dtdL'); sb.pick('eq6');
  sb.op(5, ['sAct', 'totQ'], LFN.GRP_U8_4, 'INVOKE');
  {
    const dC27 = sb.depth('c27');
    const dEq8 = sb.depth('eq8');
    sb.op(2, ['sAct', 'totQ'],
      dC27 + 2, dEq8 + 2, 4,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'OVER', 'PICK', 2, 'PICK', 'PICK', 3, 'PICK', 'PICK', 4, 'PICK', 'PICK',
        4, 'PICK', 4, 'ADD', 'PICK',
        LFN.GRP_U8_4, 'INVOKE',
        5, 'ROLL', 'ROT', 'ADD',
        4, 'ROLL', 'ROT', 'ADD',
        '2SWAP', 'SWAP', 4, 'SUB', 'SWAP', '1SUB',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', 'DROP', '2DROP',
    );
  }
  sb.pick('nAct'); sb.roll('sAct'); sb.op(2, null, FOLD5_C, 'INVOKE', 'MUL');
  sb.roll('tot5'); sb.op(2, 'tot5', 'ADD');

  // ---- G14: [c43, c44, c45, c46], num actU ----
  sb.pick('c43'); sb.pick('c44'); sb.pick('c45'); sb.pick('c46'); sb.pick('eq14');
  sb.op(5, ['eS14', 'eQ14'], LFN.GRP_U8_4, 'INVOKE');
  sb.pick('actU'); sb.roll('eS14'); sb.op(2, null, FOLD5_C, 'INVOKE', 'MUL');
  sb.roll('tot5'); sb.op(2, 'tot5', 'ADD');
  sb.roll('totQ'); sb.roll('eQ14'); sb.op(2, 'totQ', 'ADD', FOLD5_C, 'INVOKE');

  // ---- G12: T_XOR4 low nibbles (4-iter contiguous loop!) ----
  {
    const dC43 = sb.depth('c43');
    sb.pushMany(Array.from({length: 12}, () => null),
      dC43 + 1, 4,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'DUP', 'PICK', 'OVER', 3, 'SUB', 'PICK', 2, 'PICK', 6, 'SUB', 'PICK',
        3, 'ROLL', 2, 'ADD',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
  }
  sb.pick('ng1'); sb.pick('ng2'); sb.pick('ng3'); sb.pick('bXor'); sb.pick('eq12');
  sb.op(17, ['eS12', 'eQ12'], LFN.XOR4_LOOP, 'INVOKE');

  // ---- G13: T_XOR4 high nibbles (4-iter contiguous loop + 3-iter INV_16 loop!) ----
  {
    const dC27 = sb.depth('c27');
    sb.pushMany(Array.from({length: 12}, () => null),
      dC27 + 1, 4,
      'BEGIN',
        '1SUB', 'TOALTSTACK',
        'DUP', 'PICK', 'OVER', 15, 'SUB', 'PICK', SUB_R_L, 'INVOKE',
        'OVER', 3, 'SUB', 'PICK', 2, 'PICK', 18, 'SUB', 'PICK', SUB_R_L, 'INVOKE',
        2, 'PICK', 10, 'SUB', 'PICK', 3, 'PICK', 21, 'SUB', 'PICK', SUB_R_L, 'INVOKE',
        3, 'ROLL', 2, 'ADD',
        'FROMALTSTACK', 'DUP', 'NOT',
      'UNTIL', '2DROP',
    );
  }
  sb.roll('ng1'); sb.roll('ng2'); sb.roll('ng3');
  sb.op(3, [null, null, null],
    3, 'BEGIN', '1SUB', 'TOALTSTACK', INV_16, 'MUL', FN.CANON17, 'INVOKE', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', 'DUP', 'NOT', 'UNTIL', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  sb.pick('bXor'); sb.pick('eq13');
  sb.op(17, ['eS13', 'eQ13'], LFN.XOR4_LOOP, 'INVOKE');

  // Final accumulation: tot5 += nb*FOLD5_C(eS12 + eS13) + lam*FOLD5_C(totQ + eQ12 + eQ13)
  sb.pick('nb'); sb.roll('eS12'); sb.roll('eS13'); sb.op(3, null, 'ADD', FOLD5_C, 'INVOKE', 'MUL');
  sb.roll('tot5'); sb.op(2, 'tot5', 'ADD');
  sb.pick('lam'); sb.roll('totQ'); sb.roll('eQ12'); sb.roll('eQ13'); sb.op(4, null, 'ADD', 'ADD', FOLD5_C, 'INVOKE', 'MUL');
  sb.roll('tot5'); sb.op(2, 'res24', 'ADD', FOLD5_C, 'INVOKE', HFN.PK17_TO_24, 'INVOKE');

  const nRem = sb.frame.length - 1;
  if (nRem > 0) {
    sb.op(nRem + 1, ['res24'],
      'TOALTSTACK',
      nRem, 'BEGIN', 'SWAP', 'DROP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK',
    );
  }

  defs.push(asm(asm(...sb.finish()), entryId, 'DEFINE'));
  const raw = Uint8Array.from(defs.flatMap((d) => [...d]));
  if (!compact) return raw;
  const pinnedIds = new Set([...Object.values(FN), ...Object.values(HFN), ...reservedIds, entryId, 0, 98, 99, FOLD5_C, 124, D_U8_DYN, D_FP4_DYN, 125, 126, 127]);
  const frozenOrigIds = new Set([
    RECON4_L, OM_R_L, SUB_R_L, UNP24_L, FOLD5_C, EQ_DBL, HORN2, BIN4,
    COMB4_ACC, LFN.NEG_R, LFN.EXPAND_EQ4, LFN.DT_LO,
    LFN.COMB4_SAME_SQ, LFN.GRP_U8_4, LFN.XOR4_LOOP,
  ]);
  return compactProgram(raw, {pinnedIds, frozenOrigIds, minSave: 4, maxOutlines: 180, skipLoops: true}).bytecode;
}
