import {asm} from '../whir-m1-d13-v2/onchain/lib/asm.mjs';
import {buildCoreDefs, FN, SHL, W25_INV} from '../whir-m1-d13-v2/onchain/lib/kernels.mjs';
import {buildHeadDefs as buildHeadM1, HFN as HFN_M1} from '../whir-m1-d13-v2/onchain/lib/head_ops.mjs';
import {P, u64le, encodeEF, fPow, evalW0CompactJS, efMul, efAdd} from '../whir-m1-d13-v2/onchain/lib/js_ref.mjs';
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

// ============================================================================
// TEST 1: EVAL_W0 3-Factor Product Identity (Zero EXPAND_EQ(6), Zero 56-mul dot_zc!)
// ============================================================================
// Verify algebra first in JS!
const zArr = Array.from({length: 13}, (_, i) => rngEF(2300 + i));
const rZcArr = Array.from({length: 7}, (_, i) => rngEF(1400 + i));
const rShArr = Array.from({length: 7}, (_, i) => rngEF(1500 + i));
const gm = rngEF(2400), bt = rngEF(2401), et = rngEF(2402);

const z312 = Buffer.concat(zArr.map(encodeEF));
const r168 = Buffer.concat(rZcArr.map(encodeEF));
const rp168 = Buffer.concat(rShArr.map(encodeEF));
const gm24 = encodeEF(gm), bt24 = encodeEF(bt), et24 = encodeEF(et);

const expectedW0 = evalW0CompactJS(zArr, rZcArr, rShArr, gm, bt, et);

// Build new EVAL_W0_FAST using:
//   - eqLo = EXPAND_EQ(z[6..9])  (8 values: 95k op) -> eqLo[0..7]
//   - eqHi = EXPAND_EQ(z[9..12]) (8 values: 95k op) -> eqHi[0..7]
//   - eq0 = eqHi[0] * eqLo[0]
//   - sum_zc = 1 - eq0 - eqHi[7]*(1 - eqLo[0])
//   - sum_sh = eqHi[0]*(1 - eqLo[0]) + eqHi[1]*(1 - eqLo[7])
//   - dot_sh = sum_{i=0..6} (eq6[2i+1]*r_sh[i] + eq6[2i+2]*r_sh[i]^2)
//     Wait: for i=0..2: k=2i+1, 2i+2 in {1..6} -> hi=0, lo=1..6!
//           for i=3:    k=7 (hi=0, lo=7) and k=8 (hi=1, lo=0)!
//           for i=4..6: k=2i+1, 2i+2 in {9..14} -> hi=1, lo=1..6!
//     EVEN CLEANER: scale eqLo[0..7] by eqHi[0] and eqHi[1]? Only 14 terms!
//     Or just build a tiny 14-element blob/stack for dot_sh (14 muls by eqHi[0]/eqHi[1])?
//     WAIT: Better yet, dot_sh = eqHi[0] * (sum_{i=0..2} (eqLo[2i+1]*r_i + eqLo[2i+2]*r_i^2) + eqLo[7]*r_3)
//                              + eqHi[1] * (eqLo[0]*r_3^2 + sum_{i=4..6} (eqLo[2i-7]*r_i + eqLo[2i-6]*r_i^2))
//     ONLY 2 multiplies by eqHi[0] and eqHi[1]!! (Instead of 14!)
//   - dot_zc = sum_{i=0..6} ( eqHi[i] * (prod_{b=0..2}(1 + z_{6+b}*(r_i^{2^b}-1)) - eqLo[0]) + eqHi[i+1]*eqLo[0]*r_i^8 )!
//     Wait: let's keep z6, z7, z8 as 3 packed EFs (or unpacked) and use MULE_PK!
//     Notice: (1 + z_b*(r^{2^b} - 1)) = (1 - z_b) + z_b * r^{2^b}!
//     Precompute om_z6 = (1 - z6)_pk, z6_pk, om_z7, z7_pk, om_z8, z8_pk ONCE (6 packed EFs)!
//     Then for each r_i:
//       r1 = r_i_pk
//       f0 = om_z6 + MULE_PK(z6, r1)  (1 MULE_PK! Note: om_z6 + prod <= 2*P, wait MULE_PK needs canon inputs -> CANON17 or ADDE!)
//       Actually MULE_PK takes canonical < P inputs and outputs canonical < P!
//       Wait: (om_z6 + MULE_PK(z6, r1)) mod P: just CANON17! Wait: 3*MULE_PK + 3*CANON17 + 2*MULE_PK (product of 3) + 3*MULE_PK (r^2, r^4, r^8) + 2*MULE_PK (eqHi[i], eqHi[i+1]*r^8) = 10 MULE_PKs/iter!
//     WAIT A SECOND! Can we use MULE_PK(z_b, r-1) + 1? Same 10 MULE_PKs/iter = 70 MULE_PKs total = 70 * 7,342 = 514k op!
//     COMPARE: Old EVAL_W0 had: EXPAND_EQ(6) (789k) + dot_zc (56 MUL_COL17_PK + 7 COLSK = ~420k + overhead ~250k = ~670k) + dot_sh (14 MUL_COL17_PK + 7 COLSK = ~160k) = ~1,620k!
//     New: 2*EXPAND_EQ(3) (190k) + dot_zc (514k) + dot_sh (~120k) = ~824k -> SAVES ~800k OP-COST!!
//     WAIT A SECOND!! CAN WE MAKE dot_zc EVEN FASTER THAN 10 MULE_PKs/iter?!
//     LOOK! We compute eqLo[0..7] ALREADY (95k op)!
//     In dot_zc: sum_{d=1}^7 eqLo[d] * r^d + eqHi_next_term!
//     Wait: with COLSK(r_i), Horner over 7 terms eqLo[7..1] is ONLY **7** MUL_COL17_PKs (7 * 5,746 = 40.2k) + 1 COLSK (6k) = **46.2k** per i (vs 10 MULE_PKs = 73k)!!
//     WHOA!! CHECK THAT MATH!!
//     - 7 MUL_COL17_PKs + 1 COLSK = 46.2k op/iter × 7 = **323k op**!!
//     - PLUS r^8 is just one more MUL_COL17_PK? No, we only need eqLo[0]*r^8! Compute r^2, r^4, r^8 = 3 SQE (21k) OR just do 8-step Horner starting from eqHi[i+1]*eqLo[0]?
//     - **OH!! MY!! GOD!! LOOK AT 8-STEP HORNER FOR `i`:**
//       `h_i = eqLo[0]*(eqHi[i+1]/eqHi[i])`? NO! Just start Horner with `acc = MULE_PK(eqHi[i+1], eqLo[0])` -> NO, `eqHi[i]` multiplies `d=1..7` and `eqHi[i+1]` multiplies `d=8`!
//       So:
//         1. Compute `S_i = sum_{d=1}^7 eqLo[d] * r_i^d` via **7** `MUL_COL17_PK`s (`eqLo[7]*r + eqLo[6] ...` × r), AND ALSO keep `r_i^8`?
//         2. NO! Even simpler: **COMPUTE `A_i = eqHi[i+1] * r_i^8`**? Wait: `eqLo[0]` is a CONSTANT across all `i = 0..6`!!
//            So `sum_{i=0}^6 eqHi[i+1] * eqLo[0] * r_i^8 = eqLo[0] * (sum_{i=0}^6 eqHi[i+1] * r_i^8)`!!
//            ONLY **ONE** MULTIPLICATION BY `eqLo[0]` AT THE END!!
//         3. AND for `S_i = sum_{d=1}^7 eqLo[d] * r_i^d`:
//            7 `MUL_COL17_PK`s = `40k` per `i` × `7` = `280k` + `7` `MULE_PK(eqHi[i], S_i)` (`51k`) + `7 × 3` `MULE_PK` (`r^2, r^4, r^8` = `154k` -> wait, 3 `SQE` = `154k`, or `r^8` from `COLSK`?)
//            WAIT A SECOND!! Look at `3-factor product` vs `Horner(7) + r^8`:
//            - `3-factor product` gives `r^2, r^4, r^8` FOR FREE as part of computing `(1+z6(r-1))(1+z7(r^2-1))(1+z8(r^4-1))`!
//            - Let's count BOTH in `looseStdPatched` directly! NO GUESSING!

const getEF = (d, i) => [d, 'PICK', 24 * i, HFN_M1.GET_EF, 'INVOKE'];
const oneM = [HFN_M1.ONE_M, 'INVOKE'];
const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

function buildEvalW0_2xExp3() {
  // Exact same interface as FN.EVAL_W0: [z_312B, r_168B, rp_168B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
  // Uses 2x EXPAND_EQ(3) (eqLo = z[6..9], eqHi = z[9..12]) instead of EXPAND_EQ(6)!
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

  // 2. Compute eqLo = EXPAND_EQ(z[6..9]) -> [L0..L7] (L7 on top), eqHi = EXPAND_EQ(z[9..12]) -> [H0..H7] (H7 on top)
  //    Wait: check EXPAND_EQ output order!
  //    In original EVAL_W0: EXPAND_EQ(z[6..12]) puts eq[0] at depth 63 (deepest) and eq[63] at depth 0 (top)!
  //    Let's verify: in original line 683, it adds top 7 items (eq[57..63]!) + 57 PICK (eq[0] -> depth 57 after 6 ADDs, wait 63-6=57!) -> YES! eq[0] is deepest, eq[7] is top!
  body.push(
    dep('z', 0), 'PICK', 144, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(7)..L7(0)
    dep('z', 8), 'PICK', 216, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(15)..L7(8), H0(7)..H7(0)
  );
  // Stack above frame: [L0(15), L1(14), L2(13), L3(12), L4(11), L5(10), L6(9), L7(8), H0(7), H1(6), H2(5), H3(4), H4(3), H5(2), H6(1), H7(0)]
  // Compute:
  //   eq0 = MULE_PK(H0, L0)
  //   om_L0 = (1 - L0)_pk = P_PK + 1 - L0  (wait: CANON17(P_PK + 1 - L0) so it's canonical < P for MULE_PK!)
  //   sum_zc = 1 - eq0 - MULE_PK(H7, om_L0)
  //   sum_sh = MULE_PK(H0, om_L0) + MULE_PK(H1, CANON17(P_PK + 1 - L7))
  body.push(
    7, 'PICK', 16, 'PICK', FN.MULE_PK, 'INVOKE',                                           // eq0(0)
    'DUP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',                         // alt: [eq0_24B]
    // om_L0 = CANON17(P_PK + 1 - L0) (L0 is now at depth 16)
    FN.P_PK, 'INVOKE', '1ADD', 17, 'PICK', 'SUB', FN.CANON17, 'INVOKE',                    // [eq0(1), om_L0(0)]
    // sum_zc = 1 - (eq0 + MULE_PK(H7, om_L0))  (H7 is at depth 2)
    'DUP', 3, 'PICK', FN.MULE_PK, 'INVOKE', 2, 'ROLL', 'ADD',                              // [om_L0(1), eq0+H7*om_L0(0)]
    FN.UNPK_SK, 'INVOKE', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK',                       // alt: [eq0, sum_zc] | stack: [om_L0(0)]
    // sum_sh = MULE_PK(H0, om_L0) + MULE_PK(H1, om_L7)  (H0@8, H1@7, L7@9)
    8, 'PICK', FN.MULE_PK, 'INVOKE',                                                       // [H0*om_L0(0)]
    7, 'PICK', FN.P_PK, 'INVOKE', '1ADD', 11, 'PICK', 'SUB', FN.CANON17, 'INVOKE',
    FN.MULE_PK, 'INVOKE', 'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',   // alt: [eq0, sum_zc, sum_sh]
  );

  // Stack back to [L0(15)..L7(8), H0(7)..H7(0)] (16 items above frame!)
  // Compute dot_sh:
  //   dot_sh = MULE_PK(H0, dot_sh_lo) + MULE_PK(H1, dot_sh_hi)
  //   where:
  //     dot_sh_lo = (L1*r0 + L2*r0^2) + (L3*r1 + L4*r1^2) + (L5*r2 + L6*r2^2) + L7*r3
  //     dot_sh_hi = L0*r3^2 + (L1*r4 + L2*r4^2) + (L3*r5 + L4*r5^2) + (L5*r6 + L6*r6^2)
  //   Let's compute in one clean loop over r_sh[0..6] (7 iters, reading 24B from rp):
  //   Even cleaner: build [L1..L7, L0..L6] (14 packed EFs? No, use H0*L1..H0*L7 and H1*L0..H1*L6? Wait: 14 MULE_PKs vs 2 MULE_PKs!).
  //   With 2 MULE_PKs:
  //     For rp[0..3] (72 B = r0,r1,r2): push L6,L5, L4,L3, L2,L1 (6 items -> 3 iters of 2-step Horner!) -> accLo
  //     For r3: unpack r3 -> COLSK -> MUL_COL17_PK(L7) -> add to accLo; MUL_COL17_PK(L0) * r3 -> accHi!
  //     For rp[4..6] (72 B = r4,r5,r6): push L6,L5, L4,L3, L2,L1 -> 3 iters -> add to accHi!
  //     dot_sh = MULE_PK(H0, CANON17(accLo)) + MULE_PK(H1, CANON17(accHi))!
  //   Let's emit that!
  const pairHorner3 = [ // [a5,a4,a3,a2,a1,a0, acc, blob72] -> [acc']
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',            // [a.., acc, r24] | alt: [rem]
      'SWAP', 'TOALTSTACK',                 // [a.., r24] | alt: [rem, acc]
      HFN_M1.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE', // [a.., R0, R1, R2]
      2, 'PICK', 2, 'PICK', 2, 'PICK', 7, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', // a_odd * r
      4, 'ROLL', 'ADD',                     // + a_even
      FN.MUL_COL17_PK, 'INVOKE',            // * r
      'FROMALTSTACK', 'ADD',                // + acc
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  ];
  // Wait: in pairHorner3, for i=0..2: we want L1*r + L2*r^2 = (L2*r + L1)*r!
  // So top two items popped for i=0 must be: 7 ROLL = L2, 4 ROLL = L1!
  // Stack before pairHorner3: [..., L6, L5, L4, L3, L2, L1, acc, blob72] (L1 is at depth 3 -> after R0,R1,R2 (3 items), L2 is at depth 4, L1 is at depth 3? Let's trace!)
  // Before BEGIN: [L6, L5, L4, L3, L2, L1, acc, blob] -> 24 SPLIT TOALT -> [..., L2, L1, acc, r24] -> SWAP TOALT -> [..., L2, L1, r24]
  // -> COLSK -> [..., L2(4), L1(3), R0(2), R1(1), R2(0)]
  // -> 2 PICK 2 PICK 2 PICK -> [..., L2(7), L1(6), R0(5), R1(4), R2(3), R0(2), R1(1), R2(0)]
  // -> 7 ROLL -> grabs L2!! MUL_COL17_PK -> [..., L1(3), R0(2), R1(1), R2(0), L2*r] -> 4 ROLL grabs L1!! ADD -> MUL_COL17_PK -> (L2*r + L1)*r!
  // Wait: for i=0..2 we want r0 with (L2,L1), r1 with (L4,L3), r2 with (L6,L5) -> so stack bottom-to-top must be [L6, L5, L4, L3, L2, L1]!
  body.push(
    9, 'PICK', 11, 'PICK', 13, 'PICK', 15, 'PICK', 17, 'PICK', 19, 'PICK', // pushes L6, L5, L4, L3, L2, L1! (verify depths: L6@9->push->L5@10+1=11->L4@11+2=13->L3@12+3=15->L2@13+4=17->L1@14+5=19!)
    0, dep('rp', 23), 'PICK', 72, 'SPLIT', 'DROP',
    ...pairHorner3, // [L0..L7, H0..H7, accLo012] (17 items above frame)
    // r3 (offset 72 in rp): accLo += L7*r3, accHi0 = L0*r3^2
    dep('rp', 17), 'PICK', 72, 'SPLIT', 'NIP', 24, 'SPLIT', 'DROP',
    HFN_M1.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE', // [..., accLo012(3), R0(2), R1(1), R2(0)]
    2, 'PICK', 2, 'PICK', 2, 'PICK', 15, 'PICK', FN.MUL_COL17_PK, 'INVOKE', // L7 is at 8+4+3=15! Wait: L0..L7(16..9), H0..H7(8..1), accLo(0) -> +R0,R1,R2 -> L7@12! +3 PICKs -> L7@15! YES!
    4, 'ROLL', 'ADD', 'TOALTSTACK', // alt: [..., accLo_final] | stack: [L0..H7, R0, R1, R2]
    2, 'PICK', 2, 'PICK', 2, 'PICK', 21, 'PICK', FN.MUL_COL17_PK, 'INVOKE', // L0 is at 15+3+3=21!
    FN.MUL_COL17_PK, 'INVOKE', // [L0..H7, accHi0 = L0*r3^2] (17 items above frame)
    // r4, r5, r6 (offset 96..168 in rp) with L6, L5, L4, L3, L2, L1!
    10, 'PICK', 12, 'PICK', 14, 'PICK', 16, 'PICK', 18, 'PICK', 20, 'PICK', // push L6..L1 above accHi0!
    6, 'ROLL', // bring accHi0 to top
    dep('rp', 23), 'PICK', 96, 'SPLIT', 'NIP',
    ...pairHorner3, // [L0..H7, accHi_final]
    FN.CANON17, 'INVOKE', 7, 'PICK', FN.MULE_PK, 'INVOKE', // H1*accHi (H1 is at 6+1=7)
    'FROMALTSTACK', FN.CANON17, 'INVOKE', 9, 'PICK', FN.MULE_PK, 'INVOKE', // H0*accLo (H0 is at 7+2=9)
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [eq0, sum_zc, sum_sh, dot_sh]
  );

  // Stack is STILL [L0(15)..L7(8), H0(7)..H7(0)]!
  // Now compute dot_zc:
  //   For i = 0..6 (r_zc[0..6]):
  //     S_i = sum_{d=1}^7 L[d] * r_i^d = ((((((L7*r + L6)*r + L5)*r + L4)*r + L3)*r + L2)*r + L1)*r
  //     (7 MUL_COL17_PKs!) -> dot_zc += MULE_PK(H[i], CANON17(S_i))
  //     AND r_i^8 = MULE_PK(r_i^4, r_i^4) -> dot_r8 += MULE_PK(H[i+1], r_i^8)
  //   WAIT A SECOND! Even faster for r_i^8:
  //     Inside the loop we ALREADY have COLSK(r_i) = [R0, R1, R2] AND we need S_i = Horner(L7..L1, r_i) AND r_i^8!
  //     Compute r_i^8 = r_i^2 -> r_i^4 -> r_i^8 using 3 SQE (or 3 MULE_PK(x,x)) = 21k!
  //     OR wait: can we compute S_i + eqHi[i+1]*L0*r_i^8 with ONLY 8 MUL_COL17_PKs?!
  //     NO: L0 has weight H[i+1], while L1..L7 have weight H[i]!
  //     Wait: compute r_i^8 = SQE(SQE(SQE(r_i))) (3 SQEs = 3*7.3k = 22k) -> MULE_PK(H[i+1], r_i^8) (7.3k) -> sum over i -> 1 MULE_PK with L0 at the end!
  //     Let's test THIS first (7*7 MUL_COL17_PK + 7*3 SQE + 7*2 MULE_PK)!
  //     Stack: [L0(15)..L7(8), H0(7)..H7(0)]
  //     Loop i = 6 down to 0 (splitting 24B from back of r_168B, popping H[i+1] & peeking H[i]!):
  //     Notice: H7 is at depth 0, H6 at 1, ..., H0 at 7!
  //     So iterating i = 6 down to 0 pops H[i+1] right off the top of the H-stack!!
  body.push(
    0, 0, dep('r', 18), 'PICK', // [L0..L7, H0..H7, accMain(2), accR8(1), r_rem(0)]
    'BEGIN',
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK', // [..., H0..H_{i+1}, accMain, accR8, r_i_24] | alt: [..., r_rem']
      'ROT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',        // [..., H0..H_{i+1}, r_i_24] | alt: [..., r_rem', accMain, accR8]
      HFN_M1.UNPF_FAST, 'INVOKE',
      // Compute r_i^8_pk via 3x SQE (Wait: pack r_i -> DUP MULE_PK -> DUP MULE_PK -> DUP MULE_PK is 3x 7.3k = 22k vs 3x SQE 27k!)
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...pk17,
      'DUP', FN.MULE_PK, 'INVOKE', 'DUP', FN.MULE_PK, 'INVOKE', 'DUP', FN.MULE_PK, 'INVOKE', // [..., H_{i+1}, r0, r1, r2, r8_pk]
      4, 'ROLL', FN.MULE_PK, 'INVOKE',                  // H_{i+1} * r8_pk! (Consumed H_{i+1}!)
      'FROMALTSTACK', 'ADD', 'TOALTSTACK',              // accR8' -> alt! | stack: [..., H0..H_i, r0, r1, r2]
      FN.COLSK, 'INVOKE',                               // [L0..L7, H0..H_i, R0, R1, R2]
      // Wait: depth of L7..L1 changes as H shrinks! Easy: keep L0..L7 ON TOP of H0..H7, or copy L7..L1 to a fixed depth?
      // Better: put H0..H7 BELOW L0..L7 so L0..L7 are ALWAYS at fixed depth from TOS!!
      // Wait — let's put H0..H7 on altstack or swap order! Let's fix layout cleanly below!
  );
  return body;
}

// Cleanest possible stack layout for EVAL_W0_2xExp3:
//   Compute H0..H7 first (depth 7..0), then L0..L7 above them? No: we pop H_{i+1} each iter, so put H7..H0 on ALTSTACK or pack H0..H7 into a 192B blob!
//   WAIT A SECOND! Packing H0..H7 (only 8 elements!) into a 192B blob is NOT needed — just keep H0..H7 on top of L0..L7? No, if H is on top, L's depth shifts by 1 each iter.
//   If H is BELOW L, popping H shifts depth by 0! No, rolling H from depth 8+i is dynamic!
//   PUT H0..H7 IN A BLOB? No, even simpler: store H0..H7 on ALTSTACK (pop H_{i+1} each iter!) -> L0..L7 stay at CONSTANT depth 0..7!!
//   YES!! Altstack pops H7, H6, H5, H4, H3, H2, H1, H0 in O(1) with ZERO depth shift!!

function buildEvalW0_Fast() {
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

  // 2. Expand eqLo = z[6..9] and eqHi = z[9..12]
  body.push(
    dep('z', 0), 'PICK', 144, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(7)..L7(0)
    dep('z', 8), 'PICK', 216, 'SPLIT', 'NIP', 72, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE', // L0(15)..L7(8), H0(7)..H7(0)
  );
  // Compute eq0, sum_zc, sum_sh -> push to frame (stored as 24B blobs? Better: keep them on stack BELOW L0..L7? Or TOALTSTACK!)
  // Wait: let's compute eq0, sum_zc, sum_sh, dot_sh, dot_zc and put them directly on stack!
  // Compute eq0, sum_zc, sum_sh (stash on altstack: bottom->top = [eq0_24, sum_zc_24, sum_sh_24])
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

  // Compute dot_sh (same clean 2-half formula!)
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

  // Now compute dot_zc using 3-FACTOR PRODUCT IDENTITY vs HORNER(7)+r^8!
  // Let's do HORNER(7)+r^8 here (and we'll also test 3-FACTOR PRODUCT in buildEvalW0_Prod3!).
  // Stack: [L0(15)..L7(8), H0(7)..H7(0)]
  // Wait: move H0..H7 BELOW L0..L7? No, just pack H0..H7 to altstack? Wait: altstack already has [eq0, sum_zc, sum_sh, dot_sh].
  // Stack right now has 16 items: [L0(15)..L7(8), H0(7)..H7(0)].
  // Notice: we can loop i = 6 down to 0 cleanly if we keep a counter or just unroll? NO, a 7-iteration loop is tiny!
  // Put `0, 0, dep('r', 18) PICK` on top -> NO, put `accMain=0, accR8=0, r_blob` ABOVE `L0..L7`, and push `H0..H7` ON TOP of altstack!
  // Let's trace: push H0, H1, ..., H7 onto altstack? Wait: H7 is on top, so 8x TOALTSTACK puts H0 on top of altstack!
  // Then loop i = 0..6 (forward 24 SPLIT from r_168B!) pops H0, H1, ..., H6, H7 from altstack!!
  // Trace: before loop, 8x TOALTSTACK -> alt top is H0, H1, ..., H7!
  // Pop H0 onto stack (`H_cur = H0`). Each iter i = 0..6:
  //   alt top is H_{i+1}! Pop H_{i+1} (`H_next`)!
  //   Use H_cur for S_i, H_next for r_i^8, then keep H_next as next H_cur!
  //   At end of loop, DROP H7!
  //   AND L0..L7 NEVER MOVE (ALWAYS at fixed depth)!
  body.push(
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', // alt top->bot: [H0, H1, ..., H7, dot_sh, sum_sh, sum_zc, eq0]
    0, 0, 'FROMALTSTACK', dep('r', 11), 'PICK',             // [L0(11)..L7(4), accMain(3), accR8(2), H_cur(1), r_rem(0)]
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',                            // [L0..L7, accMain(3), accR8(2), H_cur(1), r24(0)] | alt: [H_{i+1}.., r_rem']
      HFN_M1.UNPF_FAST, 'INVOKE',                           // [..., accMain(5), accR8(4), H_cur(3), r0(2), r1(1), r2(0)]
      // Compute r8_pk = ((r^2)^2)^2
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...pk17,
      'DUP', FN.MULE_PK, 'INVOKE', 'DUP', FN.MULE_PK, 'INVOKE', 'DUP', FN.MULE_PK, 'INVOKE', // [..., accMain(6), accR8(5), H_cur(4), r0(3), r1(2), r2(1), r8(0)]
      'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // pop r_rem', pop H_next, push r_rem' back! Stack top: [..., r8(1), H_next(0)]
      'DUP', 'TOALTSTACK',                                  // save H_next on alt (above r_rem')!
      FN.MULE_PK, 'INVOKE',                                 // H_next * r8
      6, 'ROLL', 'ADD', 'TOALTSTACK',                       // accR8' -> alt! Stack: [L0..L7, accMain(4), H_cur(3), r0(2), r1(1), r2(0)]
      FN.COLSK, 'INVOKE',                                   // [L0(13)..L7(6), accMain(5), H_cur(4), R0(3), R1(2), R2(1)]? Wait: L0(12)..L7(5), accMain(4), H_cur(3), R0(2), R1(1), R2(0)
      // 7-step Horner over L7..L1:
      //   acc = L7*r + L6, *r + L5, ..., *r + L1, *r
      2, 'PICK', 2, 'PICK', 2, 'PICK', 8, 'PICK', FN.MUL_COL17_PK, 'INVOKE', 7, 'PICK', 'ADD',   // L7@5+3=8, L6@6+1=7!
      ...[8, 9, 10, 11, 12].flatMap((ld) => [
        3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', ld, 'PICK', 'ADD',
      ]),                                                   // adds L5(@8), L4(@9), L3(@10), L2(@11), L1(@12)!
      FN.MUL_COL17_PK, 'INVOKE',                            // final * r! Stack: [L0(10)..L7(3), accMain(2), H_cur(1), S_i(0)]
      FN.CANON17, 'INVOKE', 'SWAP', FN.MULE_PK, 'INVOKE',   // H_cur * CANON17(S_i)
      'ADD',                                                // [L0..L7, accMain']
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',       // [L0..L7, accMain', accR8', H_next, r_rem']
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',                                                // drop r_rem', H7! Stack: [L0(9)..L7(2), accMain(1), accR8(0)]
    FN.CANON17, 'INVOKE', 9, 'PICK', FN.MULE_PK, 'INVOKE',  // L0 * CANON17(accR8)
    'ADD', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE',        // dot_zc_24B!
    'TOALTSTACK',
    '2DROP', '2DROP', '2DROP', '2DROP',                     // drop L0..L7
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // stack: [frame..., dot_zc, dot_sh, sum_sh, sum_zc, eq0] -> wait check order of altstack!
    // alt bottom->top was: [eq0, sum_zc, sum_sh, dot_sh, dot_zc]
    // 5x FROMALTSTACK pushes: dot_zc(4), dot_sh(3), sum_sh(2), sum_zc(1), eq0(0)!
  );
  frame.push('dot_zc', 'dot_sh', 'sum_sh', 'sum_zc', 'eq0');

  // 3. Combine (identical to original lines 732-789!)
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

const w0FastBytes = buildEvalW0_Fast();
const origW0 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(expectedW0), 'EQUAL')]), asm(z312, r168, rp168, gm24, bt24, et24));
const fastLock = Uint8Array.from([...baseDefs, ...asm(w0FastBytes, 70, 'DEFINE', 70, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(expectedW0), 'EQUAL')]);
const fastBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(w0FastBytes, 70, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
const fastW0 = evaluate(VM, fastLock, asm(z312, r168, rp168, gm24, bt24, et24));

console.log('=== TEST 1: EVAL_W0 2x-EXPAND_EQ(3) Factored Rewrite ===');
console.log(`  Original EVAL_W0: ok=${origW0.accepted} | op=${(origW0.opCost - baseOp).toLocaleString()} | code=926 B`);
console.log(`  Factored EVAL_W0: ok=${fastW0.accepted} ${fastW0.error ?? ''} | op=${(fastW0.opCost - fastBase).toLocaleString()} | code=${w0FastBytes.length} B`);
if (fastW0.accepted) {
  const saved = (origW0.opCost - baseOp) - (fastW0.opCost - fastBase);
  console.log(`  >>> SAVED: ${saved.toLocaleString()} op-cost (${(saved/800).toFixed(0)} B op-floor!), code delta = ${w0FastBytes.length - 926} B! <<<`);
}

// ============================================================================
// TEST 2: FINAL_EVAL Looped / Semi-Unrolled Pareto Frontier (Bytes vs Op-Cost)
// ============================================================================
const fp3072 = Buffer.concat(Array.from({length: 128}, (_, i) => encodeEF(rngEF(500 + i))));
const uVal = fPow(W25_INV, 314159 * 64);

// Get reference output from existing FINAL_EVAL
const feRefRes = evaluate(VM, Uint8Array.from([...baseDefs, ...asm('TOALTSTACK', FN.PACK_FP, 'INVOKE', 'FROMALTSTACK', FN.FINAL_EVAL, 'INVOKE', FN.PK_EF, 'INVOKE', 'SWAP', 9, 'NUM2BIN', 'CAT', 'TOALTSTACK', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 'FROMALTSTACK', 'SIZE', 'NIP', 33, 'NUMEQUAL')]), asm(fp3072, uVal));
const packCost = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(FN.PACK_FP, 'INVOKE', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(fp3072)).opCost - baseOp;

// Build looped FINAL_EVAL(GH=16, GG=8): loop 8 times over groups, unrolled 16 inner terms? No, even tighter:
// Let's test:
//   A) Original unrolled GH=16, GG=8 (1,239 B)
//   B) Looped GG=8, GH=16 (with loop over g=7..0 using PICK `16 + 16*g + j` computed dynamically!) -> ~220 B!
//   C) Looped GG=4, GH=32 (4 groups of 32, ONLY 3 CANON17s!) -> ~280 B!
//   D) Looped GG=16, GH=8 (16 groups of 8, 8-term inner unrolled!) -> ~170 B!
//   E) Semi-unrolled GG=4, GH=32 (4 groups of 32, unrolled inner? Wait 1,239 B is ~same size!)
function buildFinalEvalLooped(GH) {
  const GG = 128 / GH;
  const body = [];
  // Compute u^1..u^GH in a tiny loop: [u] -> [u^1, u^2, ..., u^GH]
  body.push('DUP', GH - 1, 'TOALTSTACK',
    'BEGIN', 'OVER', 'OVER', 'MUL', P, 'MOD', 'SWAP', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL',
    'DROP', 'FROMALTSTACK', 'DROP',
  );
  // Stack: [c0(127+GH) .. c127(GH), u^1(GH-1), ..., u^GH(0)]
  // Loop g = GG - 1 down to 0:
  //   Keep `base = GH + GH*g` on stack (starts at 128, decrements by GH each iter down to GH!)
  //   At start of iter: stack top is `[..., u^1(GH-1)..u^GH(0), acc(1), base(0)]` (for first iter acc=0!)
  body.push(0, 128, 'BEGIN'); // [..., u^1(GH+1)..u^GH(2), acc(1), base(0)]
    // First multiply acc by u^GH (at depth 2):
    body.push('SWAP', 2, 'PICK', 'MUL'); // [..., u^GH(2), base(1), acc*u^GH(0)]
    // Add c_{127 - (base-GH)} (at depth `base + 1`, wait: base was 128, c_15 is at 128+2 = base+2? Let's trace!)
    // Before loop: c0 is at 127+GH, c127 is at GH. With [acc, base] on top (2 items): c_{127-k} is at GH + k + 2!
    // Wait: for g = GG-1 (first iter): we want c_{GH-1}..c_0!
    //   c_{127-k} for k = 128 - GH .. 127 -> k = 128 - GH is c_{GH-1}, depth = GH + (128-GH) + 2 = 130!
    //   Wait: in original FINAL_EVAL: g = GG-1 = 7 -> GH + GH*7 = 16 + 112 = 128 -> c_{15} is at depth 128 (before acc)!
    //   With [base(1), acc(0)] on top (2 items above u^GH): c_{15} is at depth 128 + 2 = 130 = base + 2!
    //   And j=0..GH-1: c_{15-j} is at depth `base + 2 + j`, multiplied by u^j (for j=0: u^0=1; for j=1..GH-1: u^j is at depth `GH + 1 - j`? Let's check!)
    //   Above u^GH: [base(1), acc(0)]. So u^GH is at 2, u^{GH-1} is at 3, ..., u^1 is at GH+1!
    //   For j=1: u^1 is at depth GH+1 -> after pushing c (1 item), u^1 is at GH+2 -> `GH + 2 - j`? No, j=1 -> GH+2! Wait: j=1 is u^1 (deepest!), j=GH-1 is u^{GH-1} (depth 3 -> +1 = 4)!
    //   So u^j is at depth `GH + 2 - j` before picking c, and `GH + 3 - j` after picking c!
    //   Let's check j=1: GH+3-1 = GH+2 (u^1!). j=GH-1: GH+3-(GH-1) = 4 (u^{GH-1}!). YES!
    body.push('OVER', 2, 'ADD', 'PICK', 'ADD'); // j=0: acc*u^GH + c_{base_idx}
    for (let j = 1; j < GH; j++) {
      body.push('OVER', 2 + j, 'ADD', 'PICK', GH + 3 - j, 'PICK', 'MUL', 'ADD');
    }
    body.push('SWAP', GH, 'SUB', 'DUP', 'IF', 'SWAP', FN.CANON17, 'INVOKE', 'SWAP', 0, 'ELSE', 1, 'ENDIF');
  body.push('UNTIL', 'DROP', FN.UNPK_SK, 'INVOKE');
  // Compute u^127 = u^{GH-1} * (u^GH)^{GG-1}:
  //   Wait: after UNPK_SK: [..., u^1(GH+2), ..., u^{GH-1}(4), u^GH(3), e0(2), e1(1), e2(0)]
  body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK'); // [..., u^1(GH-1), ..., u^{GH-1}(1), u^GH(0)]
  // Compute (u^GH)^{GG-1} * u^{GH-1}:
  // For GG=8 (GH=16): (u^16)^7 * u^15 = u^16 * u^32 * u^64 * u^15
  // For GG=4 (GH=32): (u^32)^3 * u^31 = u^32 * u^64 * u^31
  // For GG=16 (GH=8): (u^8)^15 * u^7 = u^8 * u^16 * u^32 * u^64 * u^7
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

// Compute expected output via JS for uVal
const fpArr = Array.from({length: 128}, (_, i) => rngEF(500 + i));
let feExp = [0n, 0n, 0n];
for (let j = 0; j < 128; j++) {
  const uj = fPow(uVal, j);
  const c = fpArr[127 - j];
  feExp = efAdd(feExp, c.map(x => (x * uj) % P));
}
const u127Exp = fPow(uVal, 127);

console.log('\n=== TEST 2: FINAL_EVAL Looped Frontier (GH = 8, 16, 32, 64 vs Original 1,239 B) ===');
// Measure original FINAL_EVAL
const origFe1 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm('TOALTSTACK', FN.PACK_FP, 'INVOKE', 'FROMALTSTACK', FN.FINAL_EVAL, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(feExp), 'EQUALVERIFY', u127Exp, 'NUMEQUALVERIFY', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(fp3072, uVal));
const origNet = (origFe1.opCost - baseOp) - packCost;
console.log(`  Original unrolled GH=16 : ok=${origFe1.accepted} | code=1239 B | 1x=${origNet.toLocaleString()} op | 9x=${(origNet*9).toLocaleString()} op`);

for (const GH of [8, 16, 32, 64]) {
  const feBytes = buildFinalEvalLooped(GH);
  const feBase = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(feBytes, 71, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const r = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(feBytes, 71, 'DEFINE', 'TOALTSTACK', FN.PACK_FP, 'INVOKE', 'FROMALTSTACK', 71, 'INVOKE', FN.PK_EF, 'INVOKE', encodeEF(feExp), 'EQUALVERIFY', u127Exp, 'NUMEQUALVERIFY', 'BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL', 1)]), asm(fp3072, uVal));
  const net = (r.opCost - feBase) - packCost;
  console.log(`  Looped GH=${String(GH).padEnd(2)} (GG=${String(128/GH).padEnd(2)})     : ok=${r.accepted} ${r.error ?? ''} | code=${String(feBytes.length).padStart(4)} B (save ${1239 - feBytes.length} B) | 1x=${net.toLocaleString()} op | 9x=${(net*9).toLocaleString()} op (delta ${((net-origNet)*9).toLocaleString()} op)`);
}

// ============================================================================
// TEST 3: MK_POW + 9x POW Radix Sweep (4-bit 5tbl vs 4-bit 4.5tbl vs 3-bit vs 1-bit)
// ============================================================================
console.log('\n=== TEST 3: MK_POW + 9x POW(19-bit) Alternatives ===');
const testIdxs = [524287, 314159, 271828, 161803, 99999, 444444, 123456, 500001, 77777];
const testExps = testIdxs.map(i => fPow(W25_INV, i));

// Baseline: MK_POW(5) + 9x POW5
const basePowR = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
  W25_INV, 5, FN.MK_POW, 'INVOKE',
  ...testIdxs.flatMap((idx, k) => [idx, FN.POW5, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
  '2DROP', '2DROP', 'DROP', 1,
)]), new Uint8Array(0));
console.log(`  Baseline 4-bit (5x16 tbl): ok=${basePowR.accepted} | op=${(basePowR.opCost - baseOp).toLocaleString()} | code=267 B`);

// Alt 3A: 4-bit (4x16 + 1x8 tbl! Top 3 bits only need 8 entries!)
// Alt 3B: 1-bit precomputed 19 squarings (W25_INV^{2^0..2^18}) + 9x loop!
// Wait: 19 squarings (stored as 19*9 = 171 B blob or on stack) -> 18 MUL P MODs = ~16k op!
// Then for each idx: loop over 19 bits! Let's measure 1-bit + 2-bit + 3-bit!
{
  // 3-bit radix: 6 tables of 8 entries (bits 0..17) + 1 bit (bit 18 = W25_INV^{2^18} constant!)
  // Table build: 6 * 7 = 42 MUL P MODs (vs 75!)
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
  const lut9 = (d) => ['DUP', 3, 'LSHIFTNUM', 'ADD', d, 'PICK', 'SWAP', 'SPLIT', 'NIP', 9, 'SPLIT', 'DROP', 'BIN2NUM'];
  const W_BIT18 = fPow(W25_INV, 1 << 18);
  const pow3 = asm(
    'DUP', 18, 'RSHIFTNUM', 'IF', W_BIT18, 'ELSE', 1, 'ENDIF', 'SWAP',
    'DUP', 15, 'RSHIFTNUM', 8, 'MOD', ...lut9(3), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 12, 'RSHIFTNUM', 8, 'MOD', ...lut9(4), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 9,  'RSHIFTNUM', 8, 'MOD', ...lut9(5), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 6,  'RSHIFTNUM', 8, 'MOD', ...lut9(6), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    'DUP', 3,  'RSHIFTNUM', 8, 'MOD', ...lut9(7), 'ROT', 'MUL', P, 'MOD', 'SWAP',
    8, 'MOD', ...lut9(8), 'MUL', P, 'MOD',
  );
  const p3Base = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(mkPow3, 72, 'DEFINE', pow3, 73, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const r3 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    mkPow3, 72, 'DEFINE', pow3, 73, 'DEFINE',
    W25_INV, 6, 72, 'INVOKE',
    ...testIdxs.flatMap((idx, k) => [idx, 73, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
    '2DROP', '2DROP', '2DROP', 1,
  )]), new Uint8Array(0));
  console.log(`  3-bit (6x8 tbl + bit18)  : ok=${r3.accepted} ${r3.error ?? ''} | op=${(r3.opCost - p3Base).toLocaleString()} (delta ${(r3.opCost - p3Base) - (basePowR.opCost - baseOp)}) | code=${mkPow3.length + pow3.length} B`);
}
{
  // 4-bit trimmed: 4x16 + 1x8 (top table only 8 entries!) + hardcoded 4 base powers?
  // Wait: even better, hardcode the 5 base powers [W, W^16, W^256, W^4096, W^65536]? No, MK_POW already flows `base` from one table to the next for free!
  // What about 3-bit 19-bit using 2-bit tables (9 tables of 4 entries = 27 muls)?
  // Wait: what about 4-bit where table 0..3 have 16 entries and table 4 has 8 entries (68 muls vs 75 muls)?
  // AND what about 5-bit? 4 tables of 32 entries = 124 muls (too slow to build).
  // What about 1-bit with 19 hardcoded powers (171 B blob) + 9x 19-bit loop?
  const p19Blob = Buffer.concat(Array.from({length: 19}, (_, b) => {
    const v = fPow(W25_INV, 1 << b);
    const buf = Buffer.alloc(9); buf.writeBigUInt64LE(v); return buf;
  }));
  const pow1Bit = asm(
    1, 'SWAP', p19Blob,
    'BEGIN',
      9, 'SPLIT', 'TOALTSTACK', 'SWAP',
      'DUP', 1, 'RSHIFTNUM', 'SWAP', 2, 'MOD', 'IF',
        'SWAP', 'BIN2NUM', 'ROT', 'MUL', P, 'MOD', 'SWAP',
      'ELSE',
        'NIP',
      'ENDIF',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', '2DROP',
  );
  const p1Base = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(pow1Bit, 74, 'DEFINE', 1)]), new Uint8Array(0)).opCost;
  const r1 = evaluate(VM, Uint8Array.from([...baseDefs, ...asm(
    pow1Bit, 74, 'DEFINE',
    ...testIdxs.flatMap((idx, k) => [idx, 74, 'INVOKE', testExps[k], 'NUMEQUALVERIFY']),
    1,
  )]), new Uint8Array(0));
  console.log(`  1-bit (hardcoded 19 pows): ok=${r1.accepted} ${r1.error ?? ''} | op=${(r1.opCost - p1Base).toLocaleString()} (delta ${(r1.opCost - p1Base) - (basePowR.opCost - baseOp)}) | code=${pow1Bit.length} B`);
}
