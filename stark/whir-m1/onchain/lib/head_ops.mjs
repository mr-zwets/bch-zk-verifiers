// Compact CashVM (BCH 2026) OP_DEFINE library for HEAD verification (~3 KB total!).
import {asm} from './asm.mjs';
import {P, u64le} from './js_ref.mjs';
import {FN} from './kernels.mjs';

const B0 = Uint8Array.of(0);

export const RC_INIT = [
  [15949291268843349465n, 14644164809401934923n, 18420360874837380316n, 4756469047455716334n,
   8685499049481102115n,  3799221349720045367n,  13676397835037157930n, 6566439050423619635n],
  [17428268347612331188n, 2833135872454503769n,  4767009016213040191n,  2797635963551733652n,
   5312339450141126694n,  5356668452102813289n,  1234059326449530173n,  7724302552453704877n],
  [14868588146468890290n, 12825281145595371185n, 13097885453579304196n, 7905326782341128063n,
   14167525334039893569n, 2082169701994688927n,  12190787523818595537n, 12602917751946636n],
  [14890907856876319003n, 16552240149997473409n, 5634093690795187558n,  4883714163685656967n,
   12440776365164557866n, 3923800234666204307n,  9858064884105950259n,  16040043470428402038n],
];

export const RC_FINAL = [
  [94277733998400326n,    10891359798487446420n, 18280773820738154043n, 13714589910668449566n,
   10639034072771185213n, 14148790895768484219n, 18341268649720100165n, 3096672942770686236n],
  [12277596046563557393n, 400461754528604020n,   12955488253560265444n, 11773677676764285572n,
   4833837465239476573n,  17645852643693996619n, 6605134696140007471n,  588040525114200273n],
  [11001741536026769411n, 17917086578469406776n, 14893530806420712543n, 727997185253761138n,
   3443873847340254325n,  13095911531247069692n, 8330737046680948619n,  6014364575875986011n],
  [16851679856681761121n, 17817965496543149594n, 12823640325246269760n, 13685256787930775147n,
   4682652317564502291n,  4233879762155685988n,  11097258179564187322n, 10804761421745472094n],
];

export const RC_INT = [
  5226594323142090582n,  1243120476974621208n,  12100812801659301173n, 11228203327983058121n,
  13891617888374767564n, 5742893160230537107n,  3763472116988983643n,  2466655769425769160n,
  6254574254498162968n,  14183251225809189357n, 11565357354521717084n, 17300657704266685688n,
  310485250821938281n,   16853586468012618118n, 1978800426240373849n,  6948188224235462572n,
  1486402152218690509n,  5669161690283398991n,  17943970877073781734n, 17926851897715769433n,
  13052837496695000666n, 18138113741095562305n,
];

export const MATRIX_DIAG_8 = [
  18446744069414584319n, 1n, 2n, 9223372034707292161n,
  3n, 9223372034707292160n, 18446744069414584318n, 18446744069414584317n,
];

export const M4 = [
  [2, 3, 1, 1],
  [1, 2, 3, 1],
  [1, 1, 2, 3],
  [3, 1, 1, 2],
];

export const IV_NF = [0n, 0n, 0n, 0x76632E6E66763031n];

const RC_FULL_LANE_MAJOR = Uint8Array.from(Buffer.concat(
  Array.from({length: 8}, (_, lane) => Buffer.concat([
    ...RC_INIT.map((row) => u64le(row[lane])),
    ...RC_FINAL.map((row) => u64le(row[lane])),
  ]))
));
const RC_INT_BLOB = Uint8Array.from(Buffer.concat(RC_INT.map(u64le)));
const DIAG_BLOB = Uint8Array.from(Buffer.concat(MATRIX_DIAG_8.map(u64le)));
const Z9 = new Uint8Array(9);

// Compact internal helper IDs (32..39)
const HFN = {
  UNPF_FAST: 32,
  GET_EF: 33,
  ONE_M: 34,
  UNP_REV_PK: 35,
  HORNER_PK: 36,
  M4_PK: 37,
  ME_PK: 38,
  EQ_STEP: 39,
  COLW_STEP: 40,
  HORNER_ME: 53,
};

export function buildHeadDefs(rootLanes) {
  const defs = [];
  const def = (id, ...body) => {
    defs.push(asm(asm(...body), id, 'DEFINE'));
  };

  // 32. UNPF_FAST: [24B] -> [a0, a1, a2] (no <P check; used on already-verified blobs)
  def(HFN.UNPF_FAST,
    8, 'SPLIT', 8, 'SPLIT',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
    B0, 'CAT', 'BIN2NUM', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 33. GET_EF: [blob, byte_off] -> [a0, a1, a2] (0 OP_SPLIT is valid in CashVM!)
  def(HFN.GET_EF,
    'SPLIT', 'NIP', 24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
  );

  // 34. ONE_M: [a0, a1, a2] -> [(1-a0)%P, (-a1)%P, (-a2)%P]
  def(HFN.ONE_M,
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P + 1n, 'SWAP', 'SUB', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 35. UNP_REV_PK: [blob_24nB] -> [v_{n-1}_pk, ..., v_0_pk] (17B-slot packed, v_0 on top!)
  def(HFN.UNP_REV_PK,
    'BEGIN',
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
      'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 36. HORNER_PK: [v_{n-1}, ..., v_0, n, A0, A1, A2] -> [h0, h1, h2] (n >= 2, A = COLSK(alpha))
  def(HFN.HORNER_PK,
    3, 'ROLL', '1SUB',
    4, 'ROLL',
    'BEGIN',
      4, 'PICK', 4, 'PICK', 4, 'PICK', 3, 'ROLL',
      FN.MUL_COL17_PK, 'INVOKE',
      5, 'ROLL', 'ADD',
      'SWAP', '1SUB', 'DUP', 'NOT', 'ROT', 'SWAP',
    'UNTIL',
    'NIP', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK',
    FN.UNPK_SK, 'INVOKE',
  );

  // 37. M4_PK: [a, b, c, d] -> [r0, r1, r2, r3] (17B-slot packed M4 butterfly)
  def(HFN.M4_PK,
    3, 'PICK', 3, 'PICK', 'ADD', 2, 'PICK', 'ADD', 1, 'PICK', 'ADD',
    'DUP', 2, 'PICK', 'ADD', 5, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK', // r3 = S + d + 2a
    'DUP', 3, 'PICK', 'ADD', 2, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK', // r2 = S + c + 2d
    'DUP', 4, 'PICK', 'ADD', 3, 'PICK', 'DUP', 'ADD', 'ADD', 'TOALTSTACK', // r1 = S + b + 2c
    4, 'ROLL', 'ADD', 3, 'ROLL', 'DUP', 'ADD', 'ADD', 'NIP', 'NIP',        // r0 = S + a + 2b
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 38. ME_PK: [v0, ..., v7] -> [o7, ..., o0] (17B-slot packed M_E butterfly, reversed for HORNER_PK!)
  def(HFN.ME_PK,
    HFN.M4_PK, 'INVOKE',
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    HFN.M4_PK, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    // Stack: [l0(7), l1(6), l2(5), l3(4), h0(3), h1(2), h2(1), h3(0)]
    7, 'PICK', 'DUP', 'ADD', 4, 'PICK', 'ADD', 'TOALTSTACK', // o0 = 2*l0 + h0
    6, 'PICK', 'DUP', 'ADD', 3, 'PICK', 'ADD', 'TOALTSTACK', // o1 = 2*l1 + h1
    5, 'PICK', 'DUP', 'ADD', 2, 'PICK', 'ADD', 'TOALTSTACK', // o2 = 2*l2 + h2
    4, 'PICK', 'DUP', 'ADD', 1, 'PICK', 'ADD', 'TOALTSTACK', // o3 = 2*l3 + h3
    3, 'PICK', 'DUP', 'ADD', 8, 'PICK', 'ADD', 'TOALTSTACK', // o4 = l0 + 2*h0
    2, 'PICK', 'DUP', 'ADD', 7, 'PICK', 'ADD', 'TOALTSTACK', // o5 = l1 + 2*h1
    1, 'PICK', 'DUP', 'ADD', 6, 'PICK', 'ADD', 'TOALTSTACK', // o6 = l2 + 2*h2
    'DUP', 'DUP', 'ADD', 5, 'PICK', 'ADD', 'TOALTSTACK',     // o7 = l3 + 2*h3
    '2DROP', '2DROP', '2DROP', '2DROP',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 39. EQ_STEP: [a0, a1, a2, b0, b1, b2] -> [r0, r1, r2] where r = 2*a*b + 1 - a - b
  def(HFN.EQ_STEP,
    5, 'PICK', 5, 'PICK', 5, 'PICK',
    5, 'PICK', 5, 'PICK', 5, 'PICK',
    FN.MULE, 'INVOKE',
    'DUP', 'ADD', 3, 'ROLL', 'SUB', 5, 'ROLL', 'SUB', 2n * P, 'ADD', P, 'MOD', 'TOALTSTACK',
    'DUP', 'ADD', 2, 'ROLL', 'SUB', 3, 'ROLL', 'SUB', 2n * P, 'ADD', P, 'MOD', 'TOALTSTACK',
    'DUP', 'ADD', 'SWAP', 'SUB', 'SWAP', 'SUB', 2n * P + 1n, 'ADD', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 40. COLW_STEP: [acc(3), p(3), z_b(3)] -> [acc' = acc*(1 + (p-1)*z_b), p(3)]
  def(HFN.COLW_STEP,
    5, 'PICK', 5, 'PICK', 5, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
    FN.MULE, 'INVOKE',
    'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
    8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.MULE, 'INVOKE',
    5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
  );

  // 53. HORNER_ME: [blob_192B, A0, A1, A2] -> [h0, h1, h2] (unpack forward -> ME_PK -> HORNER_PK(8))
  def(HFN.HORNER_ME,
    'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      8, 'SPLIT', 8, 'SPLIT',
      B0, 'CAT', 'SWAP', Z9, 'CAT', 'SWAP', 'CAT',
      'SWAP', Z9, 'CAT', 'SWAP', 'CAT', 'BIN2NUM',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL', 'DROP',
    HFN.ME_PK, 'INVOKE',
    8, 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
    HFN.HORNER_PK, 'INVOKE',
  );

  const getEF = (d, i) => [d, 'PICK', 24 * i, HFN.GET_EF, 'INVOKE'];
  const oneM = [HFN.ONE_M, 'INVOKE'];

  // 23. SC_DEG2: [thresh, rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', chals_blob]
  def(FN.SC_DEG2,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      4, 'ROLL', 48, 'SPLIT',
      5, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
      7, 'PICK', 'IF',
        'SWAP', 8, 'SPLIT', 'ROT', 'ROT',
        8, 'PICK', FN.CHK_POW, 'INVOKE',
      'ENDIF',
      FN.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'ROT', 24, 'SPLIT',
      FN.UNP_EF, 'INVOKE',
      3, 'ROLL', FN.UNP_EF, 'INVOKE',
      10, 'ROLL', 10, 'ROLL', 10, 'ROLL',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      FN.SUBE, 'INVOKE',
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.SUBE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      5, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    6, 'ROLL', 'DROP', 5, 'ROLL', 'DROP', 'FROMALTSTACK',
  );

  // 24. SC_DEG5: [rounds, stream, st, cl0, cl1, cl2] -> [stream', st', cl0', cl1', cl2', r_blob]
  def(FN.SC_DEG5,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      4, 'ROLL', 120, 'SPLIT',
      5, 'ROLL', 2, 'PICK', 'CAT', 'SHA256',
      FN.SQZ_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      'ROT',
      24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT', 24, 'SPLIT',
      FN.UNP_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      ...[0, 1, 2].flatMap(() => [
        2, 'PICK', 2, 'PICK', 2, 'PICK',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
        FN.MULE, 'INVOKE',
        9, 'ROLL', FN.UNP_EF, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
        FN.ADDE, 'INVOKE',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        FN.ADDE, 'INVOKE',
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
      ]),
      9, 'ROLL', FN.UNP_EF, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.ADDE, 'INVOKE',
      13, 'ROLL', 13, 'ROLL', 13, 'ROLL',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      11, 'ROLL', 11, 'ROLL', 11, 'ROLL',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      FN.ADDE, 'INVOKE',
      5, 'ROLL', '1SUB', 'DUP', 'NOT', 'TOALTSTACK',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      'FROMALTSTACK',
    'UNTIL',
    5, 'ROLL', 'DROP', 'FROMALTSTACK',
  );

  // 25. EVAL_EQ10 (fast EQ_STEP + skip first MULE by 1!): [a_240B, b_240B] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ10,
    24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
    HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
    HFN.EQ_STEP, 'INVOKE',
    'FROMALTSTACK', 'FROMALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', 'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      HFN.EQ_STEP, 'INVOKE',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 27. EVAL_AIR (17B-slot Kronecker + M_E butterfly + Horner selector factoring!):
  //     [r_240B, s_192B, u_192B, sn_192B, nf_32B, alpha0, alpha1, alpha2] -> [acc0, acc1, acc2]
  {
    const frame = ['r', 's', 'u', 'sn', 'nf', 'al', 'A0', 'A1', 'A2'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const pushA = (extra = 0) => {
      const d = dep('A0', extra);
      return [d, 'PICK', d, 'PICK', d, 'PICK'];
    };
    const body = [];

    // Save al (24B) + COLSK17(alpha) -> [A0, A1, A2]
    body.push(
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
      3, 'ROLL', 3, 'ROLL', 3, 'ROLL', FN.COLSK, 'INVOKE',
    );

    // 1. Expand eq5[0..31] on stack (17B-slot packed, ctz-bounded lanes!)
    body.push(dep('r', 0), 'PICK', 120, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE');
    // Stack: [frame(9), eq5[0](31), ..., eq5[31](0)]

    // L, C, F, Pt -> save [L, C, F, Pt] on altstack!
    body.push(
      31, 'PICK', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // L
      'DUP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',      // C
      30, 'PICK', 30, 'PICK', 'ADD', 29, 'PICK', 'ADD', 28, 'PICK', 'ADD',
      5, 'PICK', 'ADD', 4, 'PICK', 'ADD', 3, 'PICK', 'ADD', 2, 'PICK', 'ADD',
      FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',             // F
      // Pt = sum_{k=5}^{26} eq5[k] (compact loop: 20 B instead of 80 B!)
      26, 'PICK', 26,
      'BEGIN', 'DUP', '1ADD', 'PICK', 'ROT', 'ADD', 'SWAP', '1SUB', 'DUP', 5, 'NUMEQUAL', 'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK',     // Pt
    );

    // rc0_int_pk = CANON17(sum_{k=5}^{26} eq5[k] * RC_INT[k-5]) -> altstack!
    body.push(
      0, RC_INT_BLOB, 5,                                   // [..., eq5[0..31], acc(2), blob(1), k(0)]
      'BEGIN',
        'SWAP', 8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', // [..., acc(2), k(1), rc_k(0)] | alt: [..., blob']
        34, 2, 'PICK', 'SUB', 'PICK',                      // eq5[k]
        'MUL', 'ROT', 'ADD', 'SWAP', '1ADD',
        'FROMALTSTACK', 'SWAP',
        'OVER', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP', FN.CANON17, 'INVOKE', 'TOALTSTACK',         // alt: [L, C, F, Pt, rc0_int_pk]
    );

    // rc_full[7..0] (reverse lane order so rc_0 ends up on TOP of altstack!)
    {
      const eqfOffs = Uint8Array.of(33, 32, 31, 30, 7, 6, 5, 4); // 34 - idx for idx in [1,2,3,4,27,28,29,30]
      body.push(
        RC_FULL_LANE_MAJOR,                                // [..., eq5[0..31], rc_rem]
        'BEGIN',
          'SIZE', 64, 'SUB', 'SPLIT',                      // [..., eq5[0..31], rc_rem', lane64B]
          0, 'SWAP', eqfOffs,                              // [..., rc_rem', acc(2), lane_rem(1), off_rem(0)]
          'BEGIN',
            1, 'SPLIT', 'TOALTSTACK', 'BIN2NUM',           // [..., rc_rem', acc, lane_rem, d=34-idx]
            'SWAP', 8, 'SPLIT', 'TOALTSTACK',              // [..., rc_rem', acc, d, rc_8B] | alt: [..., off', lane']
            B0, 'CAT', 'BIN2NUM', 'SWAP', 'PICK', 'MUL', 'ADD',
            'FROMALTSTACK', 'FROMALTSTACK',
            'DUP', 'SIZE', 'NIP', 'NOT',
          'UNTIL',
          '2DROP',
          FN.CANON17, 'INVOKE', 'TOALTSTACK',              // alt: [L, C, F, Pt, rc0_int_pk, rc7, ..., rc0]
          'DUP', 'SIZE', 'NIP', 'NOT',
        'UNTIL',
        'DROP',
      );
    }
    // Drop eq5[0..31] (32 items = 16 x 2DROP)!
    for (let i = 0; i < 16; i++) body.push('2DROP');

    // 2. Pop rc0..rc7 and rc0_int_pk; add rc0_int_pk to rc0 -> push rc7..rc0 back? No, keep [rc0..rc7] on stack (8 items)
    //    and also pop [Pt, F, C, L] to build `sel` (192B)!
    body.push(
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [frame, rc0, rc1, ..., rc7]
      'FROMALTSTACK',                                      // rc0_int_pk
      8, 'ROLL', 'ADD', FN.CANON17, 'INVOKE',              // [frame, rc1..rc7, rc0']
      // Pop Pt, F, C, L and combine into LFPC_96B = L||F||Pt||C!
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [..., rc0', Pt, F, C, L]
      'ROT', 'CAT', 'ROT', 'CAT', 'SWAP', 'CAT',           // L || F || Pt || C (96B)
    );
    // Compute z, ls and append [is_first, is_last, c_not_last, c_z] -> SEL (192B)!
    // Stack above frame(9): [rc1..rc7(7), rc0'(1), LFPC(1)] = +9 extra!
    body.push(
      1, 0, 0, 1, 0, 0, dep('r', 15), 'PICK', 120, 'SPLIT', 'NIP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', ...oneM,
        11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.MULE, 'INVOKE',
        'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
        FN.MULE, 'INVOKE',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
      FN.PK_EF, 'INVOKE', 'TOALTSTACK', FN.PK_EF, 'INVOKE', 'FROMALTSTACK', // [..., LFPC, zB, lsB]
      2, 'PICK', 0, HFN.GET_EF, 'INVOKE', 4, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'PICK', 72, HFN.GET_EF, 'INVOKE', 4, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      4, 'PICK', 72, HFN.GET_EF, 'INVOKE', 5, 'PICK', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      5, 'PICK', 72, HFN.GET_EF, 'INVOKE', 7, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      'CAT', 'CAT', 'CAT', 2, 'ROLL', 'DROP', 'SWAP', 'DROP', 'CAT', // [frame(9), rc1..rc7(7), rc0'(1), SEL(1)]
    );
    // Push SEL to altstack? Better: rotate SEL under rc1..rc7? No, put rc0..rc7 on altstack (top = rc0') so SEL sits cleanly in frame!
    body.push(
      'TOALTSTACK',                                        // alt: [SEL]
      // Stack: [frame(9), rc1..rc7, rc0'] -> push rc7..rc1 then rc0' onto alt? Wait:
      // Move SEL into frame! Put rc0', rc7, ..., rc1 on stack: wait, just pop SEL AFTER stashing rc0..rc7!
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK',
      'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'TOALTSTACK', // alt: [SEL, rc7, rc6, rc5, rc4, rc3, rc2, rc1, rc0']
    );
    // Wait: trace `SWAP TOALTSTACK` 7 times on [rc1, rc2, rc3, rc4, rc5, rc6, rc7, rc0']:
    //   1st: [rc1..rc6, rc0'] | alt: [SEL, rc7]
    //   2nd: [rc1..rc5, rc0'] | alt: [SEL, rc7, rc6]
    //   ...
    //   7th: [rc0'] | alt: [SEL, rc7, rc6, rc5, rc4, rc3, rc2, rc1]
    //   last TOALTSTACK: [] | alt: [SEL, rc7, rc6, rc5, rc4, rc3, rc2, rc1, rc0']!
    //   TOP OF ALT IS rc0', THEN rc1, ..., rc7, THEN SEL!!

    // 3. Loop i = 0..7: compute a_i = u_i - x_i^3 (17B-slot packed) and u2x_i = u_i^2 * x_i (17B-slot packed)!
    //    Store u2x_0..7 as a 192B blob `u2xb` (only 8 PK_EFs, clean!), and a_0..7 as a 192B blob `ab`!
    body.push(
      dep('s', 0), 'PICK', dep('u', 1), 'PICK', new Uint8Array(0), new Uint8Array(0),
      // [frame(9), s_rem(3), u_rem(2), u2xb(1), ab(0)]
      'BEGIN',
        3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK',              // [..., u_rem, u2xb, ab, s_iB] | alt: [..., rc_i, s_rem']
        // Pop rc_i from underneath s_rem' -> swap!
        'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK', // [..., u_rem, u2xb, ab, s_iB, rc_i_pk] | alt: [..., s_rem']
        FN.UNPK_SK, 'INVOKE',
        3, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE', // [..., u_rem, u2xb, ab, x_i(3)]
        // Compute x_i^3 (keeping x_i!)
        2, 'PICK', 2, 'PICK', 2, 'PICK',
        2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE', // [..., u_rem, u2xb, ab, x_i(3), x3(3)]
        // Pop u_i from u_rem (depth 8):
        8, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', // [..., u2xb, ab, x_i(3), x3(3), u_i(3)] | alt: [..., s', u']
        // a_i = u_i - x3 (keep u_i!)
        2, 'PICK', 2, 'PICK', 2, 'PICK',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.SUBE, 'INVOKE', FN.PK_EF, 'INVOKE', // [..., u2xb, ab, x_i(3), u_i(3), a_iB]
        7, 'ROLL', 'SWAP', 'CAT', 'TOALTSTACK',            // alt: [..., s', u', ab']
        // u2x_i = u_i^2 * x_i:
        FN.SQE, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', // [..., u2xb, u2x_iB]
        'CAT',                                             // [..., u2xb']
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',    // [..., u2xb', ab', u_rem', s_rem']
        'SWAP', '2SWAP',                                   // [..., s_rem', u_rem', u2xb', ab']
        3, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      3, 'ROLL', 'DROP', 2, 'ROLL', 'DROP',                // [frame(9), u2xb, ab]
      'FROMALTSTACK',                                      // [frame(9), u2xb, ab, sel]
    );
    frame.push('u2xb', 'ab', 'sel');

    // 4. Precompute alpha powers: a2, a3, a4, a5, a7, a8, a9 (pack into `ap` = 7 * 24 = 168B!)
    //    ap[0]=a2, ap[1]=a3, ap[2]=a4, ap[3]=a5, ap[4]=a7, ap[5]=a8, ap[6]=a9
    body.push(
      ...getEF(dep('al', 0), 0), FN.SQE, 'INVOKE',         // a2
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [a2]
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...getEF(dep('al', 6), 0), FN.MULE, 'INVOKE', // [a2, a3]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [a2, a3]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SQE, 'INVOKE',   // [a3, a4]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [a2, a3, a4]
      2, 'PICK', 2, 'PICK', 2, 'PICK', ...getEF(dep('al', 9), 0), FN.MULE, 'INVOKE', // [a3, a4, a5]
      FN.PK_EF, 'INVOKE', 'TOALTSTACK',                    // alt: [a2, a3, a4, a5]
      2, 'PICK', 2, 'PICK', 2, 'PICK', 8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.MULE, 'INVOKE', // [a4, a7]
      FN.PK_EF, 'INVOKE', 'TOALTSTACK',                    // alt: [a2, a3, a4, a5, a7]
      FN.SQE, 'INVOKE',                                    // [a8]
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [a2, a3, a4, a5, a7, a8]
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', // [a9]
      'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT',
      'FROMALTSTACK', 'SWAP', 'CAT', 'FROMALTSTACK', 'SWAP', 'CAT', // ap (168B)
    );
    frame.push('ap');

    // 5. Precompute reusable H_4(s0..3), H_4(u0..3), H_8(sn) (24B each!)
    const hornerBlob = (name, start, len, extra = 0) => [
      dep(name, extra), 'PICK',
      ...(start > 0 ? [start, 'SPLIT', 'NIP'] : []),
      ...(len !== null ? [len, 'SPLIT', 'DROP'] : []),
      HFN.UNP_REV_PK, 'INVOKE',
      (len ?? 192) / 24, ...pushA(extra + (len ?? 192) / 24 + 1),
      HFN.HORNER_PK, 'INVOKE',
    ];
    body.push(
      ...hornerBlob('s', 0, 96, 0), FN.PK_EF, 'INVOKE',    // h4s
      ...hornerBlob('u', 0, 96, 1), FN.PK_EF, 'INVOKE',    // h4u
      ...hornerBlob('sn', 0, null, 2), FN.PK_EF, 'INVOKE', // h8sn
    );
    frame.push('h4s', 'h4u', 'h8sn');

    // 6. Block 1+2 (A0..7): acc = (F+Pt)*a0*a7 + F*H_7(a1..7)
    body.push(
      ...getEF(dep('sel', 0), 1), ...getEF(dep('sel', 3), 2), FN.ADDE, 'INVOKE', // F+Pt
      ...getEF(dep('ab', 3), 0), FN.MULE, 'INVOKE',        // (F+Pt)*a0
      ...getEF(dep('ap', 3), 4), FN.MULE, 'INVOKE',        // * a7
      ...hornerBlob('ab', 24, 168, 3),                     // H_7(a1..7)
      ...getEF(dep('sel', 6), 1), FN.MULE, 'INVOKE',       // * F
      FN.ADDE, 'INVOKE',                                   // [acc(3)]
    );

    // 7. Block 3+4+5 (B0..7)
    body.push(
      // acc = acc * alpha + L * u0
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('sel', 3), 0), ...getEF(dep('u', 6), 0), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // acc = acc * a4 + (L+Pt) * H_4(u1..4)
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('sel', 3), 0), ...getEF(dep('sel', 6), 2), FN.ADDE, 'INVOKE', // L+Pt
      ...hornerBlob('u', 24, 96, 6), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // acc = acc * a3 + (L+Pt+C) * H_3(u5..7)
      ...getEF(dep('ap', 3), 1), FN.MULE, 'INVOKE',
      ...getEF(dep('sel', 3), 0), ...getEF(dep('sel', 6), 2), FN.ADDE, 'INVOKE',
      ...getEF(dep('sel', 6), 3), FN.ADDE, 'INVOKE',
      ...hornerBlob('u', 120, 72, 6), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    );

    // 8. Block 6 (C0..7): acc = acc * a8 + (1-C)*h8sn - F*H(me(u2x)) - L*H(me(s)) - Pt*H(mi)
    const hornerME = (name, extra) => [
      dep(name, extra), 'PICK', ...pushA(extra + 1), HFN.HORNER_ME, 'INVOKE',
    ];
    body.push(
      ...getEF(dep('ap', 3), 5), FN.MULE, 'INVOKE',        // acc * a8
      // + (1-C) * h8sn
      ...getEF(dep('sel', 3), 3), ...oneM,
      ...getEF(dep('h8sn', 6), 0), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      // - F * H(me(u2x))
      ...hornerME('u2xb', 3), ...getEF(dep('sel', 6), 1), FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      // - L * H(me(s))
      ...hornerME('s', 3), ...getEF(dep('sel', 6), 0), FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE',
      // - Pt * H(mi): unpack lane_blob ONCE -> [l7..l0], sum pt_sum_pk, compute mi_j = dg_j*l_j + pt_sum_pk!
      dep('u2xb', 3), 'PICK', 24, 'SPLIT', 'DROP',
      dep('s', 4), 'PICK', 24, 'SPLIT', 'NIP', 'CAT',      // lane_blob (192B: u2x[0] || s[1..7])
      HFN.UNP_REV_PK, 'INVOKE',                            // [acc(3), l7..l0]
      'DUP', 2, 'PICK', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD',
      5, 'PICK', 'ADD', 6, 'PICK', 'ADD', 7, 'PICK', 'ADD', 8, 'PICK', 'ADD', // [acc(3), l7..l0, pt_sum_pk]
      DIAG_BLOB,                                           // [acc(3), l7..l0, pt_sum_pk(1), dg_rem(0)]
      'BEGIN',
        8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
        2, 'ROLL', 'MUL', 'OVER', 'ADD',
        'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // [acc(3), mi7..mi0] (top = mi0!)
      8, ...pushA(12), HFN.HORNER_PK, 'INVOKE',
      ...getEF(dep('sel', 6), 2), FN.MULE, 'INVOKE', FN.SUBE, 'INVOKE', // acc -= Pt * H(mi)!
    );

    // 9. Block 7 (D0..7): acc = acc * a8 + c_not_last * (h8sn - (a4*h4s + h4u + u4*(a4-1)*(h4u-h4s)))
    body.push(
      ...getEF(dep('ap', 3), 5), FN.MULE, 'INVOKE',        // acc * a8
      ...getEF(dep('h8sn', 3), 0),                         // h8sn
      // h8w:
      ...getEF(dep('ap', 6), 2), ...getEF(dep('h4s', 9), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('h4u', 9), 0), FN.ADDE, 'INVOKE',       // a4*h4s + h4u
      ...getEF(dep('u', 9), 4),                            // u4
      ...getEF(dep('ap', 12), 2), 1, 0, 0, FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE', // u4*(a4-1)
      ...getEF(dep('h4u', 12), 0), ...getEF(dep('h4s', 15), 0), FN.SUBE, 'INVOKE', // h4u - h4s
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',                // h8w
      FN.SUBE, 'INVOKE',                                   // h8sn - h8w
      ...getEF(dep('sel', 6), 6), FN.MULE, 'INVOKE',       // * c_not_last
      FN.ADDE, 'INVOKE',
    );

    // 10. Block 8 (E) + Block 9 (F2)
    body.push(
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('sel', 3), 3), ...getEF(dep('u', 6), 4),
      2, 'PICK', 2, 'PICK', 2, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('al', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('sel', 3), 7), ...getEF(dep('u', 6), 4), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    );

    // 11. Block 10 (G0..3): acc = acc * a4 + is_first * (H_4(s4..7) - IV_NF[3])
    body.push(
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...hornerBlob('s', 96, 96, 3),
      IV_NF[3], 0, 0, FN.SUBE, 'INVOKE',
      ...getEF(dep('sel', 6), 4), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    );

    // 12. Block 11 (H0..3): acc = acc * a4 + c_z * (h4s - H_4(nf))
    body.push(
      ...getEF(dep('ap', 3), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('h4s', 3), 0),
      // Unpack nf (32B = 4 u64s) in reverse order [nf3, nf2, nf1, nf0] (already 17B-slot packed!)
      dep('nf', 6), 'PICK', 24, 'SPLIT', 'SWAP', 16, 'SPLIT', 'SWAP', 8, 'SPLIT', 'SWAP',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'TOALTSTACK',
      B0, 'CAT', 'BIN2NUM', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',      // [nf3, nf2, nf1, nf0] (top = nf0!)
      4, ...pushA(11), HFN.HORNER_PK, 'INVOKE',
      FN.SUBE, 'INVOKE',
      ...getEF(dep('sel', 6), 7), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    );

    // 13. Block 12 (I0..3 + J0..4 = 9 constraints): acc = acc * a9 + is_last * (a5*(h4s - H_4(root)) + h4u*alpha + u4)
    body.push(
      ...getEF(dep('ap', 3), 6), FN.MULE, 'INVOKE',        // acc * a9
      ...getEF(dep('h4s', 3), 0),
      rootLanes[3], rootLanes[2], rootLanes[1], rootLanes[0],
      4, ...pushA(11), HFN.HORNER_PK, 'INVOKE',
      FN.SUBE, 'INVOKE',
      ...getEF(dep('ap', 6), 3), FN.MULE, 'INVOKE',        // a5 * (h4s - H_4(root))
      ...getEF(dep('h4u', 6), 0), ...getEF(dep('al', 9), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('u', 9), 4), FN.ADDE, 'INVOKE',         // h5u = h4u*alpha + u4
      FN.ADDE, 'INVOKE',
      ...getEF(dep('sel', 6), 5), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
    );

    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_AIR, ...body);
  }

  // 28. EVAL_NEXT: [x_240B, y_240B] -> [n0, n1, n2]
  def(FN.EVAL_NEXT,
    1, 0, 0, 0, 0, 0, 7, 'ROLL', 7, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE',
      3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      FN.MULE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      8, 'PICK', 8, 'PICK', 8, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.MULE, 'INVOKE',
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', FN.ADDE, 'INVOKE',
  );

  // 29. EVAL_W0 (Kronecker-17B stack-resident eq6 + COLSK Horner dot_zc/dot_sh + closed-form sums!):
  //     [z_360B, r_240B, rp_240B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
  {
    const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    // colW_gamma * eq10(r, z[0..10])
    body.push(1, 0, 0, ...getEF(dep('gm', 3), 0));
    for (let b = 0; b < 4; b++) {
      body.push(
        ...getEF(dep('z', 6), 10 + b), HFN.COLW_STEP, 'INVOKE',
        ...(b < 3 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']),
      );
    }
    body.push(
      dep('r', 3), 'PICK', dep('z', 4), 'PICK', 240, 'SPLIT', 'DROP',
      FN.EVAL_EQ10, 'INVOKE', FN.MULE, 'INVOKE',
    );

    // colW_beta * eq10(rp, z[0..10])
    body.push(...getEF(dep('z', 3), 13), ...oneM, ...getEF(dep('bt', 6), 0));
    for (let b = 0; b < 3; b++) {
      body.push(
        ...getEF(dep('z', 9), 10 + b), HFN.COLW_STEP, 'INVOKE',
        ...(b < 2 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']),
      );
    }
    body.push(
      dep('rp', 6), 'PICK', dep('z', 7), 'PICK', 240, 'SPLIT', 'DROP',
      FN.EVAL_EQ10, 'INVOKE', FN.MULE, 'INVOKE',
      ...getEF(dep('et', 6), 0), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 14), ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
    );
    frame.push('wit');

    // Expand eq6[0..63] directly onto MAIN stack as 17B-slot packed numbers (lanes < 7*P)!
    body.push(dep('z', 0), 'PICK', 144, 'SPLIT', 'DROP', FN.EXPAND_EQ, 'INVOKE');
    // Stack: [frame(7), eq6[0](d=63), ..., eq6[50](d=13), eq6[51](d=12), ..., eq6[63](d=0)]

    // sum_eq_zc = 1 - (eq6[0] + sum_{k=51}^{63} eq6[k])  (12 ADDs + 1 UNPK_SK + 1 ONE_M!)
    for (let k = 0; k < 12; k++) body.push('ADD');         // top = sum(51..63); eq6[0] at depth 51!
    body.push(
      51, 'PICK', 'ADD', FN.UNPK_SK, 'INVOKE', ...oneM, FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [sum_eq_zcB]
      // Save eq6[0] (depth 50)
      50, 'PICK', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [sum_eq_zcB, eq6_0B]
    );

    // sum_eq_sh = sum_{k=1}^{20} eq6[k] (compact loop: 20 B instead of 60 B!)
    body.push(
      49, 'PICK', 49,
      'BEGIN', 'DUP', '1ADD', 'PICK', 'ROT', 'ADD', 'SWAP', '1SUB', 'DUP', 30, 'NUMEQUAL', 'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [sum_eq_zcB, eq6_0B, sum_eq_shB]
    );

    // Copy eq6[1..20] onto top of stack (compact loop: 12 B instead of 60 B!)
    body.push(20, 'BEGIN', 50, 'PICK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP');
    // Stack: [frame(7), eq6[0..50](51), eq6_copy[1..20](20)] -> rp is at dep('rp', 71)!
    body.push(
      0, dep('rp', 72), 'PICK',                            // [..., eq_copy[1..20], dot_sh_pk=0, rp_240B]
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',  // [..., eq1, eq2, dot, rp_iB] | alt: [..., rp_rem']
        'SWAP', 'TOALTSTACK',                              // [..., eq1, eq2, rp_iB] | alt: [..., rp_rem', dot]
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',       // [..., eq1, eq2, R0, R1, R2]
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', // eq2 * rp_i
        4, 'ROLL', 'ADD',                                  // eq1 + eq2 * rp_i
        FN.MUL_COL17_PK, 'INVOKE',                         // rp_i * (eq1 + eq2 * rp_i)
        'FROMALTSTACK', 'ADD',                             // dot'
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [sum_eq_zcB, eq6_0B, sum_eq_shB, dot_shB]
    );

    // Run dot_zc (Horner deg-5 with COLSK17!), consuming eq6[50..1] right off stack!
    // Stack: [frame(7), eq6[0..50](51)] -> r is at dep('r', 51)!
    body.push(
      0, dep('r', 52), 'PICK',                             // [..., eq6[0..50], dot_zc_pk=0, r_240B]
      'BEGIN',
        'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
        'SWAP', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',       // [..., eq1..eq5, R0, R1, R2]
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ...[0, 1, 2].flatMap(() => [
          3, 'PICK', 3, 'PICK', 3, 'PICK', 3, 'ROLL', FN.MUL_COL17_PK, 'INVOKE', 4, 'ROLL', 'ADD',
        ]),
        FN.MUL_COL17_PK, 'INVOKE',
        'FROMALTSTACK', 'ADD',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP', FN.UNPK_SK, 'INVOKE',                        // [frame(7), eq6[0], dot_zc(3)]
      3, 'ROLL', 'DROP',                                   // [frame(7), dot_zc(3)]
    );

    // Right after `3 ROLL DROP`, stack is: [frame(7), dot_zc(3)] | alt (top->bot): [dot_shB, sum_shB, eq0B, sum_zcB]
    body.push(
      FN.PK_EF, 'INVOKE',                                  // dot_zcB
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', // dot_shB, sum_shB, eq0B, sum_zcB
    );
    frame.push('dot_zc', 'dot_sh', 'sum_sh', 'eq0', 'sum_zc');
    // etas = [eta2, eta3, eta4, eta5] (96B)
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

    // zc_acc * (1 - z[6]) = (eta2*(1024*eq0 + 512*sum_zc) + eta3*(eq0 + dot_zc)) * (1 - z[6])
    body.push(
      ...getEF(dep('eq0', 0), 0), 1024, FN.MULF, 'INVOKE',
      ...getEF(dep('sum_zc', 3), 0), 512, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 3), 0), FN.MULE, 'INVOKE',
      ...getEF(dep('eq0', 3), 0),
      ...getEF(dep('dot_zc', 6), 0), FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 6), 1), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 6), ...oneM, FN.MULE, 'INVOKE',
    );
    // sh_acc * z[6] = (eta4*(1024*eq0 + 512*sum_sh) + eta5*(eq0 + dot_sh)) * z[6]
    body.push(
      ...getEF(dep('eq0', 3), 0), 1024, FN.MULF, 'INVOKE',
      ...getEF(dep('sum_sh', 6), 0), 512, FN.MULF, 'INVOKE', FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 6), 2), FN.MULE, 'INVOKE',
      ...getEF(dep('eq0', 6), 0),
      ...getEF(dep('dot_sh', 9), 0), FN.ADDE, 'INVOKE',
      ...getEF(dep('etas', 9), 3), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 6), 6), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
    );

    for (const zi of [7, 8, 9, 12, 13]) {
      body.push(...getEF(dep('z', 3), zi), ...oneM, FN.MULE, 'INVOKE');
    }
    body.push(...getEF(dep('z', 3), 14), FN.MULE, 'INVOKE');
    // lane = u + X*((1-z11) - u) + X^2*((1-z10) - u), where u = (1-z10)*(1-z11) (1 MULE instead of 6!)
    body.push(
      ...getEF(dep('z', 3), 10), ...oneM,                  // [acc(3), a=1-z10(3)]
      ...getEF(dep('z', 6), 11), ...oneM,                  // [acc(3), a(3), b=1-z11(3)]
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',  // [acc(3), a(3), b(3), u(3)]
      // v = b - u -> X*v = [7*v2%P, v0, v1]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',  // [acc(3), a(3), u(3), v0, v1, v2]
      7, 'MUL', P, 'MOD', 'ROT', 'ROT',                    // [acc(3), a(3), u(3), 7v2, v0, v1]
      // w = a - u -> X^2*w = [7*w1%P, 7*w2%P, w0]
      8, 'ROLL', 8, 'ROLL', 8, 'ROLL',
      8, 'PICK', 8, 'PICK', 8, 'PICK', FN.SUBE, 'INVOKE',  // [acc(3), u(3), Xv(3), w0, w1, w2]
      7, 'MUL', P, 'MOD', 'SWAP', 7, 'MUL', P, 'MOD', 'SWAP', 'ROT', // [7w1, 7w2, w0]!
      FN.ADDE, 'INVOKE', FN.ADDE, 'INVOKE',                // [acc(3), lane(3)]
      FN.MULE, 'INVOKE',
      ...getEF(dep('wit', 3), 0), FN.ADDE, 'INVOKE',
    );

    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0, ...body);
  }

  // 30. EVAL_EQ_POW10_EF (fast EQ_STEP!): [z0, z1, z2, r1_240B] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ_POW10_EF,
    1, 0, 0, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',  // [acc(3), z(3), r_j(3)] | alt: [r_rem']
      5, 'PICK', 5, 'PICK', 5, 'PICK',                     // [acc(3), z(3), r_j(3), z(3)]
      HFN.EQ_STEP, 'INVOKE',                               // [acc(3), z(3), eq_j(3)]
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SQE, 'INVOKE',   // [acc(3), eq_j(3), z^2(3)]
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', 'DROP',
  );

  // 31. EVAL_FINAL_MLE (17B-slot COLSK fold, checks canonical < P on all 384 lanes!):
  //     [a_final_3072B, alpha_fin_168B] -> [v0, v1, v2]
  def(FN.EVAL_FINAL_MLE,
    24, 'SPLIT', 'TOALTSTACK',                             // alt: [alpha_rem_144B]
    HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',           // [a_final, R0, R1, R2]
    3, 'ROLL', -1, 'TOALTSTACK',                           // [R0, R1, R2, a_final] | alt: [alpha_rem, -1]
    'BEGIN',
      'SIZE', 192, 'SUB', 'SPLIT',                         // [R0, R1, R2, a_rem, chunk192]
      'BEGIN',
        'SIZE', 48, 'SUB', 'SPLIT',                        // [R0, R1, R2, a_rem, chunk', pair48]
        24, 'SPLIT',
        FN.UNP_EF, 'INVOKE',                               // [R0(8), R1(7), R2(6), a_rem(5), chunk'(4), v0B(3), v1_0(2), v1_1(1), v1_2(0)]
        6, 'PICK', 'MUL', 'SWAP', 7, 'PICK', 'MUL', 'ADD', 'SWAP', 7, 'PICK', 'MUL', 'ADD',
        'SWAP', FN.UNP_EF, 'INVOKE',
        136, 'LSHIFTNUM', 'ADD', 136, 'LSHIFTNUM', 'ADD',
        'ADD', 'TOALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      'DROP',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP', '2DROP',                                      // [] | alt: [alpha_rem, -1, out_63..out_0]
    -1,
    'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP', // [-1, out_0..out_63] | alt: [alpha_rem]
    'BEGIN',
      'FROMALTSTACK', 24, 'SPLIT', 'TOALTSTACK',           // [-1, v_0..v_{2m-1}, alpha_bB] | alt: [alpha_rem']
      -1, 'TOALTSTACK',                                    // alt: [alpha_rem', -1]
      HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',         // [-1, v_0..v_{2m-1}, R0, R1, R2]
      'BEGIN',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 6, 'ROLL',
        FN.MUL_COL17_PK, 'INVOKE',
        4, 'ROLL', 'ADD', 'TOALTSTACK',
        3, 'PICK', 0, 'LESSTHAN',
      'UNTIL',
      '2DROP', 'DROP',
      'BEGIN', 'FROMALTSTACK', 'DUP', 0, 'LESSTHAN', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT', 'SWAP', 'TOALTSTACK',
    'UNTIL',
    'FROMALTSTACK', 'DROP', 'NIP',
    FN.UNPK_SK, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
