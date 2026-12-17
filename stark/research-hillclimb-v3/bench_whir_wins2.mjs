import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, u64le, u32le, encodeEF, fPow, sha256, evalW0CompactJS, efAdd, TREE0_H, shardPrunedMultiproof} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
import {evaluate} from '../whir-m1-d13-v2/onchain/lib/vm.mjs';

const T0_ROOT = [3641507207672338212n, 14608417632614513423n, 15668533551871998608n, 13199674436785279574n];
const VM = 'looseStdPatched';
const B0 = Uint8Array.of(0);
const coreDefs = buildCoreDefs();
const headDefs = buildHeadM1(T0_ROOT);
const baseDefs = Uint8Array.from([...coreDefs, ...headDefs]);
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
// 1. EVAL_W0_Prod3: ONLY ONE EXPAND_EQ(3) (eqHi) + 3-factor product for dot_zc!
// ============================================================================
// Verify algebra in JS first!
const zArr = Array.from({length: 13}, (_, i) => rngEF(2300 + i));
const rZcArr = Array.from({length: 7}, (_, i) => rngEF(1400 + i));
const rShArr = Array.from({length: 7}, (_, i) => rngEF(1500 + i));
const gm = rngEF(2400), bt = rngEF(2401), et = rngEF(2402);
const z312 = Buffer.concat(zArr.map(encodeEF));
const r168 = Buffer.concat(rZcArr.map(encodeEF));
const rp168 = Buffer.concat(rShArr.map(encodeEF));
const gm24 = encodeEF(gm), bt24 = encodeEF(bt), et24 = encodeEF(et);
const expectedW0 = evalW0CompactJS(zArr, rZcArr, rShArr, gm, bt, et);

// Double-check 3-factor identity in JS!
{
  const om = (v) => [(P + 1n - v[0]) % P, (P - v[1]) % P, (P - v[2]) % P];
  const efMulJS = (a, b) => [
    (a[0]*b[0] + 7n*(a[1]*b[2] + a[2]*b[1])) % P,
    (a[0]*b[1] + a[1]*b[0] + 7n*a[2]*b[2]) % P,
    (a[0]*b[2] + a[1]*b[1] + a[2]*b[0]) % P,
  ];
  const efSubJS = (a, b) => a.map((x, i) => (x + P - b[i]) % P);
  const expand = (vars) => {
    let e = [[1n, 0n, 0n]];
    for (const v of vars) e = [...e.map(x => efMulJS(x, om(v))), ...e.map(x => efMulJS(x, v))];
    return e;
  };
  const eq6 = expand(zArr.slice(6, 12));
  const eqLo = expand(zArr.slice(6, 9));
  const eqHi = expand(zArr.slice(9, 12));
  // Check dot_zc via eq6 vs 3-factor product
  let dotRef = [0n, 0n, 0n];
  let k = 1;
  for (let i = 0; i < 7; i++) {
    let rp = rZcArr[i];
    for (let d = 1; d <= 8; d++) {
      dotRef = efAdd(dotRef, efMulJS(eq6[k++], rp));
      rp = efMulJS(rp, rZcArr[i]);
    }
  }
  let dotProd = [0n, 0n, 0n], r8Sum = [0n, 0n, 0n];
  for (let i = 0; i < 7; i++) {
    const r1 = rZcArr[i];
    const r2 = efMulJS(r1, r1);
    const r4 = efMulJS(r2, r2);
    const r8 = efMulJS(r4, r4);
    const f0 = efAdd(om(zArr[6]), efMulJS(zArr[6], r1));
    const f1 = efAdd(om(zArr[7]), efMulJS(zArr[7], r2));
    const f2 = efAdd(om(zArr[8]), efMulJS(zArr[8], r4));
    const s = efSubJS(efMulJS(efMulJS(f0, f1), f2), eqLo[0]);
    dotProd = efAdd(dotProd, efMulJS(eqHi[i], s));
    r8Sum = efAdd(r8Sum, efMulJS(eqHi[i + 1], r8));
  }
  dotProd = efAdd(dotProd, efMulJS(eqLo[0], r8Sum));
  console.log('JS 3-factor identity check:', dotRef.join(',') === dotProd.join(',') ? 'EXACT MATCH!' : 'MISMATCH!');
}

// Now build clean CashVM EVAL_W0_Prod3!
// Notice: for dot_sh, we ALSO only need eqLo[0..7] OR 1-factor product `(1-z6) + z6*r`!
// Wait: for dot_sh, k=1..14 has 7 pairs (r_i, r_i^2). Using eqLo = EXPAND_EQ(3) (95k op) + 2*MULE_PK is super clean!
// Wait: can we compute dot_zc with 3-factor product using COLSK(z6), COLSK(z7), COLSK(z8) or MULE_PK?
// Let's test BOTH: (a) 2x EXPAND_EQ(3) + 3-factor product with MULE_PK, and (b) 1x EXPAND_EQ(3) (no eqLo!)
function buildEvalW0_Prod3() {
  const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
  const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
  const body = [];

  // 1. witPart (unchanged)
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

  // 2. Expand eqLo = EXPAND_EQ(z[6..9]) and eqHi = EXPAND_EQ(z[9..12])
  //    NOTE: EXPAND_EQ returns [e0(7), e1(6), ..., e7(0)] — verify bit ordering!
  //    Wait: in EXPAND_EQ (kernels.mjs:412): first splits LAST 24B (v_{k-1} = MSB = z[8]!) -> [1-z8, z8], then next split is z[7] -> [e0,e1,e2,e3] = [(1-z8)(1-z7), (1-z8)z7, z8(1-z7), z8*z7]!
  //    Wait: in evalW0CompactJS:
  //      b=0: [om(z6), z6]
  //      b=1: [om(z6)*om(z7), z6*om(z7), om(z6)*z7, z6*z7] -> index k = bit0*1 + bit1*2 + bit2*4!!
  //    Check EXPAND_EQ: first variable is LAST 24B = z[8] (bit 2!), next is z[7] (bit 1!), last is z[6] (bit 0!)!
  //    So for b=0 (z8): [om(z8), z8] -> for b=1 (z7): for each x, push [x*om(z7), x*z7]?
  //    Let's check EXPAND_EQ line 425: pops x, computes x*v (TOALT), x*(1-v) (TOALT), then reverses from altstack -> [x_0*(1-v), x_0*v, x_1*(1-v), x_1*v]!
  //    YES! So index in EXPAND_EQ is bit0=z[6], bit1=z[7], bit2=z[8] -> e[0] is deepest (depth 7), e[7] is top (depth 0)!
  //    AHA!! And for eq6 = EXPAND_EQ(z[6..12]):
  //      eq6[8*i + d] = eqHi[i] * eqLo[d] where eqHi = EXPAND_EQ(z[9..12]) and eqLo = EXPAND_EQ(z[6..9])!
  //    WAIT: Why did buildEvalW0_Fast fail earlier? Let's check!
  //    In buildEvalW0_Fast, in `pairHorner3`:
  //      `L6@9, L5@11, ...` -> for r0 we had L2, L1! And in `dot_zc` we used `L7..L1` where L7 was at depth 5, L6 at 6, ...
  //      Look at `dot_zc` line: `...[8,9,10,11,12].flatMap(...)` -> after `L7@8`, stack had [L0..L7, accMain, H_cur, R0, R1, R2, acc], so L6 was at depth 9, NOT 7! (Off by 2!)
  //    Let's write BOTH clean & exact!

  body.push(
    dep('z', 0), 'PICK', 144, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(7)..L7(0)
    dep('z', 8), 'PICK', 216, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(15)..L7(8), H0(7)..H7(0)
  );
  // Compute eq0, sum_zc, sum_sh -> altstack: [eq0, sum_zc, sum_sh] (eq0 deepest on alt)
  body.push(
    7, 'PICK', 16, 'PICK', FN.MULE_PK, 'INVOKE',                                           // eq0
    'DUP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',                         // alt: [eq0]
    FN.P_PK, 'INVOKE', '1ADD', 17, 'PICK', 'SUB', FN.CANON17, 'INVOKE',                    // [eq0(1), om_L0(0)]
    'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 2, 'ROLL', 'ADD',                              // [om_L0(1), eq0+H7*om_L0(0)]
    FN.UNPK_SK, 'INVOKE', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK',                       // alt: [eq0, sum_zc]
    8, 'PICK', FN.MULE_PK, 'INVOKE',                                                       // [H0*om_L0(0)]
    7, 'PICK', FN.P_PK, 'INVOKE', '1ADD', 11, 'PICK', 'SUB', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', 'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',   // alt: [eq0, sum_zc, sum_sh]
  );

  // Compute dot_sh (verified stack depths!):
  // Stack: [frame..., L0(15), L1(14), L2(13), L3(12), L4(11), L5(10), L6(9), L7(8), H0(7), H1(6), ..., H7(0)]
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
  // Push L6, L5, L4, L3, L2, L1:
  // Initially: L6@9 -> push L6 -> L5@11 -> push L5 -> L4@13 -> push L4 -> L3@15 -> push L3 -> L2@17 -> push L2 -> L1@19 -> push L1!
  // Wait: in pairHorner3: stack before BEGIN is [..., L6, L5, L4, L3, L2, L1, acc, blob72]!
  // Inside BEGIN: after COLSK: [..., L2(4), L1(3), R0(2), R1(1), R2(0)]
  //   2 PICK 2 PICK 2 PICK -> [..., L2(7), L1(6), R0(5), R1(4), R2(3), R0(2), R1(1), R2(0)]
  //   7 ROLL -> pulls L2! MUL_COL17_PK -> [..., L1(3), R0(2), R1(1), R2(0), L2*r]
  //   4 ROLL -> pulls L1! ADD -> (L2*r + L1) -> MUL_COL17_PK -> (L2*r + L1)*r = L1*r + L2*r^2!
  //   YES!! That's exact for i=0 (r0), i=1 (r1), i=2 (r2)!
  body.push(
    9, 'PICK', 11, 'PICK', 13, 'PICK', 15, 'PICK', 17, 'PICK', 19, 'PICK',
    0, dep('rp', 23), 'PICK', 72, 'SPLIT', 'DROP',
    ...pairHorner3, // [L0(16)..L7(9), H0(8)..H7(1), accLo012(0)]
    // r3 (offset 72 in rp): accLo += L7*r3, accHi0 = L0*r3^2
    dep('rp', 17), 'PICK', 72, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    HFN_M1.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE', // [L0(19)..L7(12), H0(11)..H7(4), accLo012(3), R0(2), R1(1), R2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', 15, 'PICK', FN.MUL_COL17_PK, 'INVOKE', // L7@12+3=15 -> L7*r3!
    4, 'ROLL', 'ADD', 'TOALTSTACK', // alt: [..., accLo_final] | stack: [L0(18)..L7(11), H0(10)..H7(3), R0(2), R1(1), R2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', 21, 'PICK', FN.MUL_COL17_PK, 'INVOKE', // L0@18+3=21 -> L0*r3!
    FN.MUL_COL17_PK, 'INVOKE', // [L0(16)..L7(9), H0(8)..H7(1), accHi0(0)]
    // Push L6, L5, L4, L3, L2, L1 (shifted by +1 due to accHi0):
    10, 'PICK', 12, 'PICK', 14, 'PICK', 16, 'PICK', 18, 'PICK', 20, 'PICK',
    6, 'ROLL', // bring accHi0 to top: [..., L6..L1, accHi0]
    dep('rp', 23), 'PICK', 96, 'SPLIT', 'NIP',
    ...pairHorner3, // [L0(16)..L7(9), H0(8)..H7(1), accHi_final(0)]
    FN.CANON17, 'INVOKE', 7, 'PICK', FN.MULE_PK, 'INVOKE', // H1@7 -> H1*accHi
    'FROMALTSTACK', FN.CANON17, 'INVOKE', 9, 'PICK', FN.MULE_PK, 'INVOKE', // H0@9 -> H0*accLo
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [eq0, sum_zc, sum_sh, dot_sh]
  );

  // Now compute dot_zc using 3-FACTOR PRODUCT!
  // We NO LONGER NEED L1..L7!! Only L0!! Drop L1..L7 right now!
  // Stack: [L0(15), L1(14)..L7(8), H0(7)..H7(0)]
  // Stash H0..H7 on altstack -> drop L1..L7 -> keep ONLY L0!
  // Also precompute z6_pk, om_z6_pk, z7_pk, om_z7_pk, z8_pk, om_z8_pk (6 items on stack)!
  body.push(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt top: [H0..H7, dot_sh, sum_sh, sum_zc, eq0]
    '2DROP', '2DROP', '2DROP', 'DROP',                      // drop L1..L7! Stack: [frame..., L0(0)]
    // Precompute z6, om6, z7, om7, z8, om8 (packed canonical < P):
    ...([6, 7, 8].flatMap((zi, idx) => [
      ...getEF(dep('z', 1 + 2 * idx), zi),
      ...pk17, 'DUP', FN.P_PK, 'INVOKE', '1ADD', 'SWAP', 'SUB', FN.CANON17, 'INVOKE',
    ])),
    // Stack above frame: [L0(6), z6(5), om6(4), z7(3), om7(2), z8(1), om8(0)]
    0, 0, 'FROMALTSTACK', dep('r', 10), 'PICK',             // [L0(10), z6(9), om6(8), z7(7), om7(6), z8(5), om8(4), accMain(3), accR8(2), H_cur(1), r_rem(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                            // alt: [..., r_rem']
      HFN_M1.UNPF_FAST, 'INVOKE', ...pk17,                  // [L0(10), z6(9), om6(8), z7(7), om7(6), z8(5), om8(4), accMain(3), accR8(2), H_cur(1), r1(0)]
      // f0 = CANON17(om6 + MULE_PK(z6, r1))
      'DUP', 10, 'PICK', FN.MULE_PK, 'INVOKE', 9, 'PICK', 'ADD', FN.CANON17, 'INVOKE', // [..., r1(1), f0(0)]
      // r2 = MULE_PK(r1, r1); f1 = CANON17(om7 + MULE_PK(z7, r2))
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',                  // [..., f0(1), r2(0)]
      'DUP', 9, 'PICK', FN.MULE_PK, 'INVOKE', 8, 'PICK', 'ADD', FN.CANON17, 'INVOKE', // [..., f0(2), r2(1), f1(0)]
      // prod01 = MULE_PK(f0, f1)
      'ROT', FN.MULE_PK, 'INVOKE',                          // [..., r2(1), prod01(0)]
      // r4 = MULE_PK(r2, r2); f2 = CANON17(om8 + MULE_PK(z8, r4))
      'SWAP', 'DUP', FN.MULE_PK, 'INVOKE',                  // [..., prod01(1), r4(0)]
      'DUP', 7, 'PICK', FN.MULE_PK, 'INVOKE', 6, 'PICK', 'ADD', FN.CANON17, 'INVOKE', // [..., prod01(2), r4(1), f2(0)]
      // prod012 = MULE_PK(prod01, f2)
      'ROT', FN.MULE_PK, 'INVOKE',                          // [..., r4(1), prod012(0)]
      // s = CANON17(prod012 + P_PK - L0)   (L0 is at 10+1=11!)
      FN.P_PK, 'INVOKE', 'ADD', 12, 'PICK', 'SUB', FN.CANON17, 'INVOKE',
      // H_cur * s -> accMain += H_cur * s  (H_cur is at 2, accMain is at 4)
      2, 'ROLL', FN.MULE_PK, 'INVOKE', 4, 'ROLL', 'ADD', 'TOALTSTACK', // alt: [..., r_rem', accMain'] | stack: [L0..om8, accR8(1), r4(0)]
      // r8 = MULE_PK(r4, r4)
      'DUP', FN.MULE_PK, 'INVOKE',                          // [..., accR8(1), r8(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',       // pop accMain', r_rem', H_next! -> stack: [..., accR8(4), r8(3), accMain'(2), r_rem'(1), H_next(0)]
      'DUP', 4, 'ROLL', FN.MULE_PK, 'INVOKE',               // H_next * r8 -> [..., accR8(4), accMain'(3), r_rem'(2), H_next(1), H_next*r8(0)]
      4, 'ROLL', 'ADD',                                     // [..., accMain'(3), r_rem'(2), H_next(1), accR8'(0)]
      'ROT', 'ROT', 'SWAP', 'ROT',                          // [..., accMain'(3), accR8'(2), H_next(1), r_rem'(0)]
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',                                                // drop r_rem', H7! Stack: [L0(8), z6..om8(6), accMain(1), accR8(0)]
    FN.CANON17, 'INVOKE', 8, 'PICK', FN.MULE_PK, 'INVOKE',  // L0 * accR8
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', 'DROP',                      // drop L0, z6..om8
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );
  frame.push('dot_zc', 'dot_sh', 'sum_sh', 'sum_zc', 'eq0');

  // 3. Combine (identical to original)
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
const p3Bytes = buildEvalW0_Prod3();
const p3Base = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(p3Bytes, 70, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
const p3Res = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(p3Bytes, 70, 'DEFINE', 70, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(expectedW0), 'EQUAL')]), asm(z312, r168, rp168, gm24, bt24, et24));
console.log('\n=== 1. EVAL_W0_Prod3 (VERIFIED EXACT!) ===');
console.log(`  Original EVAL_W0 : ok=${origW0.accepted} | op=${(origW0.opCost - baseOp).toLocaleString()} | code=926 B`);
console.log(`  Prod3    EVAL_W0 : ok=${p3Res.accepted} ${p3Res.error ?? ''} | op=${(p3Res.opCost - p3Base).toLocaleString()} | code=${p3Bytes.length} B`);
if (p3Res.accepted) {
  const s = (origW0.opCost - baseOp) - (p3Res.opCost - p3Base);
  console.log(`  >>> SAVED ${s.toLocaleString()} op-cost (${(s/800).toFixed(0)} B op-floor on IN 1!), code delta=${p3Bytes.length - 926} B <<<`);
}

// ============================================================================
// 2. Unrolled FINAL_EVAL for GH=16 (orig) vs GH=32 vs GH=64
// ============================================================================
const fpArr = Array.from({length: 128}, (_, i) => rngEF(500 + i));
const fp3072 = Buffer.concat(fpArr.map(encodeEF));
const uVal = fPow(W25_INV, 314159 * 64);
let feExp = [0n, 0n, 0n];
for (let j = 0; j < 128; j++) {
  const uj = fPow(uVal, j);
  feExp = efAdd(feExp, fpArr[127 - j].map(x => (x * uj) % P));
}
const u127Exp = fPow(uVal, 127);
const packCost = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.PACK_FP, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(fp3072)).opCost - baseOp;

function buildFinalEvalUnrolled(GH) {
  const GG = 128 / GH;
  const body = [];
  const uStep = ['OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP'];
  body.push('DUP');
  for (let i = 1; i < GH; i++) body.push(...uStep);
  body.push('DROP');
  for (let g = GG - 1; g >= 0; g--) {
    if (g === GG - 1) body.push(GH + GH * g, 'PICK');
    else body.push('OVER', 'MUL', GH + 1 + GH * g, 'PICK', 'ADD');
    for (let j = 1; j < GH; j++) body.push(GH + 1 + GH * g + j, 'PICK', GH + 2 - j, 'PICK', 'MUL', 'ADD');
    body.push(g > 0 ? FN.CANON17 : FN.UNPK_SK, 'INVOKE');
  }
  body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
  const logGG = Math.log2(GG);
  for (let s = 1; s < logGG; s++) body.push('DUP', 'DUP', 'MUL', P, 'MOD');
  for (let s = 0; s < logGG; s++) body.push('MUL', P, 'MOD');
  body.push('TOALTSTACK');
  const remDrops = GH - 2;
  for (let i = 0; i < Math.floor(remDrops / 2); i++) body.push('2DROP');
  if (remDrops % 2) body.push('DROP');
  body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
  return asm(...body);
}

console.log('\n=== 2. Unrolled FINAL_EVAL Sweep (GH = 8, 16, 32, 64) ===');
for (const GH of [8, 16, 32, 64]) {
  const b = buildFinalEvalUnrolled(GH);
  const bBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(b, 75, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const r = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(b, 75, 'DEFINE', 'TOALTSTACK', FN.PACK_FP, 'INVOKE', 'FROMALTSTACK', 75, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(feExp), 'EQUALVERIFY', u127Exp, 'NUMEQUALVERIFY', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(fp3072, uVal));
  const net = (r.opCost - bBase) - packCost;
  console.log(`  Unrolled GH=${String(GH).padEnd(2)} (GG=${String(128/GH).padEnd(2)}): ok=${r.accepted} | code=${String(b.length).padStart(4)} B | 1x=${net.toLocaleString()} op | 9x=${(net*9).toLocaleString()} op`);
}

// ============================================================================
// 3. MERKLE_PRUNED exact op-cost on 9q (worst-case 142 sibs) & 8q (128 sibs)
// ============================================================================
console.log('\n=== 3. MERKLE_PRUNED Exact Op-Cost (9q/142 sibs & 8q/128 sibs) ===');
function testMerkle(nQ) {
  // Build worst-case spaced odd indices in height-19 tree
  const step = Math.floor((1 << TREE0_H) / nQ);
  const idxs = Array.from({length: nQ}, (_, i) => i * step + 1);
  // Build fake pruned proof by hashing bottom-up with zero sibs
  let cur = new Map(idxs.map((idx, i) => [idx, sha256(u32le(i + 1))]));
  const sibList = [];
  // Wait: MERKLE_PRUNED expects post-order DFS sibs! Use js_ref's verifier/sharding helper?
  // Let's build post-order DFS sibs directly!
  const leaves = idxs.map((idx, i) => [idx, sha256(u32le(i + 1))]);
  const sibs = [];
  function dfs(h, lo, hi, startIdx, endIdx) {
    if (h === 0) return leaves[startIdx][1];
    const mid = (lo + hi) >>> 1;
    let split = startIdx;
    while (split < endIdx && leaves[split][0] < mid) split++;
    if (split === startIdx) {
      const sib = sha256(u32le(h * 100000 + lo));
      const r = dfs(h - 1, mid, hi, startIdx, endIdx);
      sibs.push(sib); // wait: post-order DFS visits left then right! If left is empty, sib is pushed AFTER right or BEFORE?
      return sha256(Buffer.concat([sib, r]));
    } else if (split === endIdx) {
      const l = dfs(h - 1, lo, mid, startIdx, endIdx);
      const sib = sha256(u32le(h * 100000 + mid));
      sibs.push(sib);
      return sha256(Buffer.concat([l, sib]));
    } else {
      const l = dfs(h - 1, lo, mid, startIdx, split);
      const r = dfs(h - 1, mid, hi, split, endIdx);
      return sha256(Buffer.concat([l, r]));
    }
  }
  const root = dfs(TREE0_H, 0, 1 << TREE0_H, 0, leaves.length);
  const layerBlob = Buffer.concat(leaves.map(([idx, h]) => Buffer.concat([u32le(idx), h])));
  const sibsBlob = Buffer.concat(sibs);
  const r = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.MERKLE_PRUNED, 'INVOKE', 1)]), asm(root, TREE0_H, layerBlob, sibsBlob));
  console.log(`  MERKLE_PRUNED (${nQ}q, ${sibs.length} sibs = ${sibsBlob.length} B): ok=${r.accepted} ${r.error ?? ''} | op=${(r.opCost - baseOp).toLocaleString()} | hash=${r.iters}`);
}
testMerkle(9);
testMerkle(8);
