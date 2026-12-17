import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV, ROTS} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, u64le, u32le, encodeEF, fPow, sha256, evalW0CompactJS, TREE0_H} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const B0 = Uint8Array.of(0);
const baseDefs = Uint8Array.from([...buildCoreDefs(), ...buildHeadM1(T0_ROOT)]);
const baseOp = evaluate(VM, Uint8Array.from([...baseDefs, 0x51]), new Uint8Array(0)).opCost;

const rngEF = (s) => [
  (BigInt(s) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(s + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(s + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];
const getEF = (d, i) => [d, 'PICK', 24 * i, HFN_M1.GET_EF, 'INVOKE'];
const oneM = [HFN_M1.ONE_M, 'INVOKE'];
const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

// ============================================================================
// 1. VERIFIED EVAL_W0_Prod3 (fixed depths!)
// ============================================================================
const zArr = Array.from({length: 13}, (_, i) => rngEF(2300 + i));
const rZcArr = Array.from({length: 7}, (_, i) => rngEF(1400 + i));
const rShArr = Array.from({length: 7}, (_, i) => rngEF(1500 + i));
const gm = rngEF(2400), bt = rngEF(2401), et = rngEF(2402);
const z312 = Buffer.concat(zArr.map(encodeEF));
const r168 = Buffer.concat(rZcArr.map(encodeEF));
const rp168 = Buffer.concat(rShArr.map(encodeEF));
const gm24 = encodeEF(gm), bt24 = encodeEF(bt), et24 = encodeEF(et);
const expectedW0 = evalW0CompactJS(zArr, rZcArr, rShArr, gm, bt, et);

function buildEvalW0_Prod3_Clean() {
  const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
  const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
  const body = [];

  // 1. witPart (identical to original)
  body.push(1, 0, 0, ...getEF(dep('gm', 3), 0));
  for (let b = 0; b < 5; b++) {
    body.push(...getEF(dep('z', 6), 8 + b), HFN_M1.COLW_STEP, 'INVOKE', ...(b < 4 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']));
  }
  body.push(dep('r', 3), 'PICK', dep('z', 4), 'PICK', 24, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP', FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE');
  body.push(
    1, 0, 0, ...getEF(dep('bt', 6), 0),
    ...getEF(dep('z', 9), 8), HFN_M1.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
    ...getEF(dep('z', 9), 9), HFN_M1.COLW_STEP, 'INVOKE', FN.SQE, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE',
    ...getEF(dep('z', 12), 10), ...oneM, FN.MULE, 'INVOKE',
    ...getEF(dep('z', 12), 11), FN.MULE, 'INVOKE',
    ...getEF(dep('z', 12), 12), FN.MULE, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    1, 0, 0, 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
    ...getEF(dep('z', 12), 10), HFN_M1.COLW_STEP, 'INVOKE', '2DROP', 'DROP',
    ...getEF(dep('z', 9), 11), ...oneM, FN.MULE, 'INVOKE',
    ...getEF(dep('z', 9), 12), ...oneM, FN.MULE, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
    FN.MULE, 'INVOKE',
    dep('rp', 6), 'PICK', dep('z', 7), 'PICK', 24, 'SPLIT', 'NIP', 168, 'SPLIT', 'DROP',
    FN.EVAL_EQ, 'INVOKE', FN.MULE, 'INVOKE',
    ...getEF(dep('et', 6), 0), FN.MULE, 'INVOKE',
    FN.ADDE, 'INVOKE',
    ...getEF(dep('z', 3), 0), ...oneM, FN.MULE, 'INVOKE',
    FN.PK_EF, 'INVOKE',
  );
  frame.push('wit');

  // 2. eqLo = EXPAND_EQ(z[6..9]) -> [L0(7)..L7(0)]; eqHi = EXPAND_EQ(z[9..12]) -> [H0(7)..H7(0)]
  body.push(
    dep('z', 0), 'PICK', 144, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE',
    dep('z', 8), 'PICK', 216, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE',
  );
  // Stack above frame: [L0(15)..L7(8), H0(7)..H7(0)]
  // Compute eq0, sum_zc, sum_sh -> altstack (bot->top): [eq0, sum_zc, sum_sh]
  body.push(
    7, 'PICK', 16, 'PICK', FN.MULE_PK, 'INVOKE',
    'DUP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',                         // alt: [eq0]
    FN.P_PK, 'INVOKE', '1ADD', 17, 'PICK', 'SUB', FN.CANON17, 'INVOKE',                    // [eq0(1), om_L0(0)]
    'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 2, 'ROLL', 'ADD',
    FN.UNPK_SK, 'INVOKE', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK',                       // alt: [eq0, sum_zc]
    8, 'PICK', FN.MULE_PK, 'INVOKE',
    7, 'PICK', FN.P_PK, 'INVOKE', '1ADD', 11, 'PICK', 'SUB', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', 'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',   // alt: [eq0, sum_zc, sum_sh]
  );

  // 3. dot_sh (same verified 2-half formula)
  const pairHorner3 = [
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK',
      HFN_M1.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', 7, 'ROLL', FN.MUL_COL17_PK, 'INVOKE',
      4, 'ROLL', 'ADD',
      FN.MUL_COL17_PK, 'INVOKE',
      'FROMALTSTACK', 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  ];
  body.push(
    9, 'PICK', 11, 'PICK', 13, 'PICK', 15, 'PICK', 17, 'PICK', 19, 'PICK',
    0, dep('rp', 23), 'PICK', 72, 'SPLIT', 'DROP',
    ...pairHorner3,
    dep('rp', 17), 'PICK', 72, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    HFN_M1.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', 15, 'PICK', FN.MUL_COL17_PK, 'INVOKE',
    4, 'ROLL', 'ADD', 'TOALTSTACK',
    2, 'PICK', 2, 'PICK', 2, 'PICK', 21, 'PICK', FN.MUL_COL17_PK, 'INVOKE',
    FN.MUL_COL17_PK, 'INVOKE',
    10, 'PICK', 12, 'PICK', 14, 'PICK', 16, 'PICK', 18, 'PICK', 20, 'PICK',
    6, 'ROLL',
    dep('rp', 23), 'PICK', 96, 'SPLIT', 'NIP',
    ...pairHorner3,
    FN.CANON17, 'INVOKE', 7, 'PICK', FN.MULE_PK, 'INVOKE',
    'FROMALTSTACK', FN.CANON17, 'INVOKE', 9, 'PICK', FN.MULE_PK, 'INVOKE',
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [eq0, sum_zc, sum_sh, dot_sh]
  );

  // 4. dot_zc via 3-factor product!
  //    Stash H0..H7 on altstack -> alt top->bot: [H0, H1, ..., H7, dot_sh, sum_sh, sum_zc, eq0]
  //    Drop L1..L7, keep L0!
  body.push(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', 'DROP', // stack: [frame..., L0(0)]
    // Precompute z6, om6, z7, om7, z8, om8 (6 items)
    ...([6, 7, 8].flatMap((zi, idx) => [
      ...getEF(dep('z', 1 + 2 * idx), zi),
      ...pk17, 'DUP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE',
    ])),
    // Stack above frame: [L0(6), z6(5), om6(4), z7(3), om7(2), z8(1), om8(0)]
    0, 0, 'FROMALTSTACK', dep('r', 10), 'PICK',
    // Loop invariant at BEGIN (11 items above frame):
    //   [L0(10), z6(9), om6(8), z7(7), om7(6), z8(5), om8(4), accMain(3), accR8(2), H_cur(1), r_rem(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                            // alt top: [r_rem', H_{i+1}, ...]
      // Stack: [L0(10), z6(9), om6(8), z7(7), om7(6), z8(5), om8(4), accMain(3), accR8(2), H_cur(1), r24(0)]
      HFN_M1.UNPF_FAST, 'INVOKE', ...pk17,                  // [... accMain(3), accR8(2), H_cur(1), r1(0)]
      // f0 = CANON17(om6 + MULE_PK(z6, r1))  (z6@9, after DUP z6@10, after MULE_PK om6@8 -> +1 = 9!)
      'DUP', 10, 'PICK', FN.MULE_PK, 'INVOKE', 9, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      // Stack: [L0(11), z6(10), om6(9), z7(8), om7(7), z8(6), om8(5), accMain(4), accR8(3), H_cur(2), r1(1), f0(0)]
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',                  // [..., H_cur(2), f0(1), r2(0)]
      // f1 = CANON17(om7 + MULE_PK(z7, r2))  (z7@8 -> after DUP z7@9; after MULE_PK om7@7 -> +1 = 8!)
      'DUP', 9, 'PICK', FN.MULE_PK, 'INVOKE', 8, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      // Stack: [..., H_cur(3), f0(2), r2(1), f1(0)]
      'ROT', FN.MULE_PK, 'INVOKE',                          // [..., H_cur(2), r2(1), prod01(0)]
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',                  // [..., H_cur(2), prod01(1), r4(0)]
      // f2 = CANON17(om8 + MULE_PK(z8, r4))  (z8@6 -> after DUP z8@7; after MULE_PK om8@5 -> +1 = 6!)
      'DUP', 7, 'PICK', FN.MULE_PK, 'INVOKE', 6, 'PICK', 'ADD', FN.CANON17, 'INVOKE',
      // Stack: [..., H_cur(3), prod01(2), r4(1), f2(0)]
      'ROT', FN.MULE_PK, 'INVOKE',                          // [L0(11), ..., accMain(4), accR8(3), H_cur(2), r4(1), prod012(0)]
      // s = CANON17(prod012 + P_PK - L0)  (L0@11 -> after P_PK, L0@12 -> after ADD, L0@11!)
      FN.P_PK, 'INVOKE', 'ADD', 11, 'PICK', 'SUB', FN.CANON17, 'INVOKE', // [..., accMain(4), accR8(3), H_cur(2), r4(1), s(0)]
      // accMain += MULE_PK(H_cur, s)
      2, 'ROLL', FN.MULE_PK, 'INVOKE',                      // [..., accMain(3), accR8(2), r4(1), H_cur*s(0)]
      3, 'ROLL', 'ADD', 'TOALTSTACK',                       // alt top: [accMain', r_rem', H_{i+1}] | stack: [..., accR8(1), r4(0)]
      // r8 = MULE_PK(r4, r4)
      'DUP', FN.MULE_PK, 'INVOKE',                          // [..., accR8(1), r8(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',       // [..., accR8(4), r8(3), accMain'(2), r_rem'(1), H_next(0)]
      'DUP', 4, 'ROLL', FN.MULE_PK, 'INVOKE',               // [..., accR8(4), accMain'(3), r_rem'(2), H_next(1), H_next*r8(0)]
      4, 'ROLL', 'ADD',                                     // [..., accMain'(3), r_rem'(2), H_next(1), accR8'(0)]
      'ROT', 'ROT', 'SWAP', 'ROT',                          // [..., accMain'(3), accR8'(2), H_next(1), r_rem'(0)] -> wait trace ROT ROT SWAP ROT!
      // Trace [accMain'(3), r_rem'(2), H_next(1), accR8'(0)]:
      //   ROT -> [accMain', H_next, accR8', r_rem']
      //   WAIT: just 1 ROT? Let's trace!
      //   Before: (a=accMain', b=r_rem', c=H_next, d=accR8')
      //   Target: (a=accMain', d=accR8', c=H_next, b=r_rem')
      //   ROT on (b, c, d) -> (c, d, b) = (H_next, accR8', r_rem') -> SWAP -> (H_next, r_rem', accR8') -> no!
      //   We want (d, c, b)! That's: SWAP -> (b, d, c); ROT -> (d, c, b)! Wait: SWAP on (c,d) gives (b, d, c); ROT on (b, d, c) gives (d, c, b)! YES!! Just `SWAP, ROT`!!
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
    FN.CANON17, 'INVOKE', 8, 'PICK', FN.MULE_PK, 'INVOKE',
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', 'DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  // Patch the ROT ROT SWAP ROT above cleanly:
  const idxPatch = body.lastIndexOf('ROT') - 3;
  body.splice(idxPatch, 4, 'SWAP', 'ROT');

  frame.push('dot_zc', 'dot_sh', 'sum_sh', 'sum_zc', 'eq0');
  // 5. Combine (identical to original)
  body.push(
    ...getEF(dep('et', 0), 0), FN.SQE, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
    2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    ...getEF(dep('et', 3), 0), FN.MULE, 'INVOKE',
    FN.PK_EF, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT',
  );
  frame.push('etas');
  body.push(
    ...getEF(dep('eq0', 0), 0), 128, FN.MULF, 'INVOKE',
    ...getEF(dep('sum_zc', 3), 0), 64, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...getEF(dep('etas', 3), 0), FN.MULE, 'INVOKE',
    ...getEF(dep('eq0', 3), 0), ...getEF(dep('dot_zc', 6), 0), FN.ADDE, 'INVOKE',
    ...getEF(dep('etas', 6), 1), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...getEF(dep('z', 3), 12), ...oneM, FN.MULE, 'INVOKE',
  );
  body.push(
    ...getEF(dep('eq0', 3), 0), 128, FN.MULF, 'INVOKE',
    ...getEF(dep('sum_sh', 6), 0), 64, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
    ...getEF(dep('etas', 6), 2), FN.MULE, 'INVOKE',
    ...getEF(dep('eq0', 6), 0), ...getEF(dep('dot_sh', 9), 0), FN.ADDE, 'INVOKE',
    ...getEF(dep('etas', 9), 3), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    ...getEF(dep('z', 6), 12), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
  );
  for (const zi of [3, 4, 5]) body.push(...getEF(dep('z', 3), zi), ...oneM, FN.MULE, 'INVOKE');
  body.push(...getEF(dep('z', 3), 0), FN.MULE, 'INVOKE');
  body.push(
    ...getEF(dep('z', 3), 1), ...oneM, ...getEF(dep('z', 6), 2), ...oneM,
    5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
    5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
    7, 'MUL', P, 'MOD', 'ROT', 'ROT',
    8, 'ROLL', 8, 'ROLL', 8, 'ROLL', 8, 'PICK', 8, 'PICK', 8, 'PICK', FN.SUBE, 'INVOKE',
    7, 'MUL', P, 'MOD', 'SWAP', 7, 'MUL', P, 'MOD', 'SWAP', 'ROT',
    FN.ADDE, 'INVOKE', FN.ADDE, 'INVOKE', FN.MULE, 'INVOKE',
    ...getEF(dep('wit', 3), 0), FN.ADDE, 'INVOKE',
  );
  body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
  for (let i = 0; i < frame.length; i++) body.push('DROP');
  body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
  return asm(...body);
}

const origW0 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(expectedW0), 'EQUAL')]), asm(z312, r168, rp168, gm24, bt24, et24));
const p3Bytes = buildEvalW0_Prod3_Clean();
const p3Base = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(p3Bytes, 70, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
const p3Res = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(p3Bytes, 70, 'DEFINE', 70, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(expectedW0), 'EQUAL')]), asm(z312, r168, rp168, gm24, bt24, et24));
console.log('=== 1. VERIFIED EVAL_W0_Prod3 ===');
console.log(`  Original EVAL_W0 : ok=${origW0.accepted} | op=${(origW0.opCost - baseOp).toLocaleString()} | code=926 B`);
console.log(`  Prod3    EVAL_W0 : ok=${p3Res.accepted} ${p3Res.error ?? ''} | op=${(p3Res.opCost - p3Base).toLocaleString()} | code=${p3Bytes.length} B`);
if (p3Res.accepted) {
  const s = (origW0.opCost - baseOp) - (p3Res.opCost - p3Base);
  console.log(`  >>> VERIFIED SAVING: ${s.toLocaleString()} op-cost (${(s/800).toFixed(0)} B op-floor!), code delta=${p3Bytes.length - 926} B <<<`);
}

// ============================================================================
// 2. FIXED 3-bit POW + 4-bit-trimmed (4x16 + 1x8) POW!
// ============================================================================
console.log('\n=== 2. POW(19-bit) Exact Radix Comparison (9 queries on IN 2) ===');
const testIdxs = [524287, 314159, 271828, 161803, 99999, 444444, 123456, 500001, 77777];
const testExps = testIdxs.map(i => fPow(W25_INV, i));
const basePowR = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
  W25_INV, 5, FN.MK_POW, 'INVOKE',
  ...testIdxs.flatMap((idx, k) => [idx, FN.POW5, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
  '2DROP', '2DROP', 'DROP', 1,
)]), new Uint8Array(0));
console.log(`  Baseline 4-bit (5x16)     : ok=${basePowR.accepted} | op=${(basePowR.opCost - baseOp).toLocaleString()} | code=267 B`);

// 2A. 3-bit (6x8 tables + bit 18) — fixed stack depth!
//     Stack at POW3 entry: [T0(6), T1(5), T2(4), T3(3), T4(2), T5(1), idx(0)]
{
  const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
  const mkPow3 = asm(
    'TOALTSTACK',
    'BEGIN',
      1, 9, 'NUM2BIN', 'OVER',
      ...entry, ...entry, ...entry, ...entry, ...entry, ...entry, ...entry,
      'ROT', 'DROP',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
  );
  // Stack entering pow3: [T0(6), T1(5), T2(4), T3(3), T4(2), T5(1), idx(0)]
  // After bit 18: [T0(7)..T5(2), acc(1), idx(0)]
  // lut9(d): takes nib(0) on top of [..., acc(1), idx(0), nib(0)] -> wait: after DUP 15 RSHIFTNUM 8 MOD, stack is [T0(8)..T5(3), acc(2), idx(1), nib(0)] -> T5 is at depth 3!
  // Let's trace:
  //   nib -> DUP 3 LSHIFTNUM ADD -> 9*nib(0) | T5@3! -> 3 PICK -> T5(0), 9*nib(1) -> SWAP SPLIT NIP 9 SPLIT DROP BIN2NUM -> val(0)!
  //   Then: [..., acc(2), idx(1), val(0)] -> ROT MUL P MOD -> [..., idx(1), acc'(0)] -> SWAP -> [..., acc'(1), idx(0)]!
  const lut9 = (d) => ['DUP', 3, 'LSHIFTNUM', 'ADD', d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM'];
  const W_BIT18 = fPow(W25_INV, 1 << 18);
  const pow3 = asm(
    'DUP', 18, 'RSHIFTNUM', 'IF', W_BIT18, 'ELSE', 1, 'ENDIF', 'SWAP',
    'DUP', 15, 'RSHIFTNUM', 8, 'MOD', ...lut9(3), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 12, 'RSHIFTNUM', 8, 'MOD', ...lut9(4), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 9,  'RSHIFTNUM', 8, 'MOD', ...lut9(5), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 6,  'RSHIFTNUM', 8, 'MOD', ...lut9(6), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 3,  'RSHIFTNUM', 8, 'MOD', ...lut9(7), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    8, 'MOD', ...lut9(7), 'MUL', P, 'MOD', // last step: idx consumed! [T0(7)..T5(2), acc(1), nib(0)] -> T0 is at depth 7!
  );
  const p3Base = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(mkPow3, 72, 'DEFINE', pow3, 73, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const r3 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    mkPow3, 72, 'DEFINE', pow3, 73, 'DEFINE',
    W25_INV, 6, 72, 'INVOKE',
    ...testIdxs.flatMap((idx, k) => [idx, 73, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
    '2DROP', '2DROP', '2DROP', 1,
  )]), new Uint8Array(0));
  console.log(`  3-bit (6x8 + bit18)       : ok=${r3.accepted} ${r3.error ?? ''} | op=${(r3.opCost - p3Base).toLocaleString()} (delta ${(r3.opCost - p3Base) - (basePowR.opCost - baseOp)}) | code=${mkPow3.length + pow3.length} B`);
}

// 2B. 4-bit trimmed: 4x16 tables + 3-bit top table (8 entries -> saves 8 muls!)
{
  // Even better: 4 tables of 16 entries (bits 0..15) + 3-bit top (bits 16..18 = 8 entries, 7 muls!)
  const entry = ['DUP', 9, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', 2, 'PICK', 'MUL', P, 'MOD'];
  const mkPow4Trim = asm(
    4, 'TOALTSTACK',
    'BEGIN',
      1, 9, 'NUM2BIN', 'OVER', 3, 'TOALTSTACK',
      'BEGIN', ...entry, ...entry, ...entry, ...entry, ...entry, 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL',
      'FROMALTSTACK', 'DROP', 'ROT', 'DROP',
      'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT',
    'UNTIL',
    'FROMALTSTACK', 'DROP',
    // 5th table: ONLY 7 entries (0..7)!!
    1, 9, 'NUM2BIN', 'OVER', ...entry, ...entry, ...entry, ...entry, ...entry, ...entry, ...entry, '2DROP',
  );
  const tBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(mkPow4Trim, 74, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const rt = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    mkPow4Trim, 74, 'DEFINE',
    W25_INV, 74, 'INVOKE',
    ...testIdxs.flatMap((idx, k) => [idx, FN.POW5, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
    '2DROP', '2DROP', 'DROP', 1,
  )]), new Uint8Array(0));
  console.log(`  4-bit trimmed (4x16 + 1x8): ok=${rt.accepted} ${rt.error ?? ''} | op=${(rt.opCost - tBase).toLocaleString()} (delta ${(rt.opCost - tBase) - (basePowR.opCost - baseOp)}) | code=${mkPow4Trim.length + 134} B`);
}

// ============================================================================
// 3. Single-Push SIBS_PADDED (4544 B / 4096 B) inside MERKLE_PRUNED (-518 B!)
// ============================================================================
console.log('\n=== 3. Single-Push SIBS_PADDED (4544 B) Zero-Check Overhead ===');
// Suppose 9q uses 125 real sibs (4000 B) + 544 B trailing zeros inside ONE 4544 B push.
// Check op-cost of checking remaining trailing chunks on altstack are all zero vs separate PAD push!
const zeroChk = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
  -1, 'TOALTSTACK',
  Buffer.alloc(384), 'TOALTSTACK',
  Buffer.alloc(160),
  // Drain remaining bytes & chunks and verify all zero:
  'BEGIN',
    'SIZE', 'IF', 0, 'OVER', 'SIZE', 'NIP', 'NUM2BIN', 'EQUALVERIFY', 'ELSE', 'DROP', 'ENDIF',
    'FROMALTSTACK', 'DUP', 0, 'LESSTHAN',
  'UNTIL', 'DROP', 1,
)]), new Uint8Array(0));
console.log(`  Zero-check 544 B trailing PAD in SIBS_PADDED: ok=${zeroChk.accepted} | op=${(zeroChk.opCost - baseOp).toLocaleString()} (tiny!)`);
