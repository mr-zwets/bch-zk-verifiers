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
const ME_BLOB = Uint8Array.from(
  Array.from({length: 8}, (_, j) =>
    Array.from({length: 8}, (_, i) => M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1))
  ).flat()
);

// Compact internal helper IDs (32..39)
const HFN = {
  UNPF_FAST: 32,
  GET_EF: 33,
  ONE_M: 34,
  DOT_ME_ROW: 35,
  DOT_EF_BASE: 36,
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

  // 33. GET_EF: [blob, byte_off] -> [a0, a1, a2]
  def(HFN.GET_EF,
    'DUP', 'IF', 'SPLIT', 'NIP', 'ELSE', 'DROP', 'ENDIF',
    24, 'SPLIT', 'DROP', HFN.UNPF_FAST, 'INVOKE',
  );

  // 34. ONE_M: [a0, a1, a2] -> [(1-a0)%P, (-a1)%P, (-a2)%P]
  def(HFN.ONE_M,
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P, 'SWAP', 'SUB', P, 'MOD', 'TOALTSTACK',
    P + 1n, 'SWAP', 'SUB', P, 'MOD',
    'FROMALTSTACK', 'FROMALTSTACK',
  );

  // 35. DOT_ME_ROW: [vec_192B, me_row_8B] -> [r0, r1, r2]  (sum_{i=0}^7 me_row[i] * vec[i], 1B weights in 1..6!)
  def(HFN.DOT_ME_ROW,
    0, 0, 0, 4, 'ROLL', 4, 'ROLL',                         // [acc(3), vec, row8B]
    'BEGIN',
      1, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',      // [acc(3), vec, m] | alt: [row']
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',                   // [acc(3), m, vB] | alt: [row', vec']
      HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', FN.MULF, 'INVOKE',
      FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 36. DOT_EF_BASE: [ef_blob_24nB, base_blob_8nB] -> [r0, r1, r2]  (sum ef[i] * base[i])
  def(HFN.DOT_EF_BASE,
    0, 0, 0, 4, 'ROLL', 4, 'ROLL',
    'BEGIN',
      8, 'SPLIT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE', 3, 'ROLL', FN.MULF, 'INVOKE',
      FN.ADDE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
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

  // 25. EVAL_EQ10: [a_240B, b_240B] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ10,
    1, 0, 0, 4, 'ROLL', 4, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      'SWAP', 24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE',
      3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      FN.MULE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // 26. EVAL_EQ5: [r_120B] -> [eq5_768B] (works for any k variables: pass r_120B for eq5, r_144B for eq6!)
  def(FN.EVAL_EQ5,
    Uint8Array.from(Buffer.concat([u64le(1n), u64le(0n), u64le(0n)])), 'SWAP',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK',
      HFN.UNPF_FAST, 'INVOKE',
      3, 'ROLL', new Uint8Array(0), new Uint8Array(0),
      'BEGIN',
        'ROT', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', 'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
        7, 'PICK', 7, 'PICK', 7, 'PICK', FN.MULE, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE',
        4, 'ROLL', 'SWAP', 'CAT',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        6, 'ROLL', 6, 'ROLL', 6, 'ROLL', FN.SUBE, 'INVOKE', FN.PK_EF, 'INVOKE',
        'ROT', 'SWAP', 'CAT', 'SWAP',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
        'IF', 'DROP', 1, 'ELSE', 'ROT', 'ROT', 0, 'ENDIF',
      'UNTIL',
      'CAT', 'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP',
  );

  // 27. EVAL_AIR: [r_240B, s_192B, u_192B, sn_192B, nf_32B, alpha0, alpha1, alpha2] -> [acc0, acc1, acc2]
  //     Compact loop-driven implementation (~1.4 KB)!
  {
    const frame = ['r', 's', 'u', 'sn', 'nf', 'al', 'eq5'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    body.push(FN.PK_EF, 'INVOKE');
    body.push(5, 'PICK', 120, 'SPLIT', 'DROP', FN.EVAL_EQ5, 'INVOKE');

    // L = eq5[0], F = sum(1..4, 27..30), Pt = sum(5..26), C = eq5[31] -> pack into SEL (192B)
    // Helper: sum contiguous 24B EFs in a blob
    const sumBlob = [
      0, 0, 0, 'ROT', 'ROT', 'SWAP',                       // Wait: take [blob] -> [sum(3)]:
    ];
    void sumBlob;
    const sumSlice = [
      0, 0, 0, 3, 'ROLL',                                  // [sum(3), blob]
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
    ];

    // eqf = eq5[1..4] || eq5[27..30] (192B)
    body.push(
      dep('eq5', 0), 'PICK', 24, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP',
      dep('eq5', 1), 'PICK', 27 * 24, 'SPLIT', 'NIP', 96, 'SPLIT', 'DROP', 'CAT',
    );
    frame.push('eqf');

    // L (24B)
    body.push(dep('eq5', 0), 'PICK', 24, 'SPLIT', 'DROP');
    // F = sum(eqf) (24B)
    body.push(dep('eqf', 1), 'PICK', ...sumSlice, FN.PK_EF, 'INVOKE', 'CAT');
    // Pt = sum(eq5[5..26]) (24B)
    body.push(dep('eq5', 1), 'PICK', 120, 'SPLIT', 'NIP', 528, 'SPLIT', 'DROP', ...sumSlice, FN.PK_EF, 'INVOKE', 'CAT');
    // C = eq5[31] (24B)
    body.push(dep('eq5', 1), 'PICK', 31 * 24, 'SPLIT', 'NIP', 'CAT'); // [..., LFPC_96B]

    // z = prod_{i=5}^9 (1 - r_i), ls = prod_{i=5}^9 r_i (loop over r[120..240]!)
    body.push(
      1, 0, 0, 1, 0, 0, dep('r', 7), 'PICK', 120, 'SPLIT', 'NIP', // [..., LFPC, z(3), ls(3), r_hi]
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',       // [..., z(3), ls(3), ri(3)] | alt: [r_hi']
        2, 'PICK', 2, 'PICK', 2, 'PICK', ...oneM,                 // [..., z(3), ls(3), ri(3), (1-ri)(3)]
        11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.MULE, 'INVOKE',    // [..., ls(3), ri(3), z'(3)]
        'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',                 // [..., ls(3), ri(3)] | alt: [r_hi', z'(3)]
        FN.MULE, 'INVOKE',                                        // [..., ls'(3)]
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',           // [..., ls'(3), z'(3)]
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL',                          // [..., z'(3), ls'(3)]
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
      FN.PK_EF, 'INVOKE', 'TOALTSTACK', FN.PK_EF, 'INVOKE', 'FROMALTSTACK', // [..., LFPC, zB, lsB]
    );
    // is_first = L*z, is_last = C*ls, c_not_last = C*(1-ls), c_z = C*z
    body.push(
      2, 'PICK', 0, HFN.GET_EF, 'INVOKE', 4, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      3, 'PICK', 72, HFN.GET_EF, 'INVOKE', 4, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      4, 'PICK', 72, HFN.GET_EF, 'INVOKE', 5, 'PICK', HFN.UNPF_FAST, 'INVOKE', ...oneM, FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      5, 'PICK', 72, HFN.GET_EF, 'INVOKE', 7, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE',
      'CAT', 'CAT', 'CAT', 2, 'ROLL', 'DROP', 'SWAP', 'DROP', 'CAT',
    );
    frame.push('sel'); // [0=L, 1=F, 2=Pt, 3=C, 4=is_first, 5=is_last, 6=c_not_last, 7=c_z]

    // Build X_BLOB (192B) and U2X_BLOB (192B) in one loop over 8 lanes!
    body.push(
      dep('eq5', 0), 'PICK', 120, 'SPLIT', 'NIP', 528, 'SPLIT', 'DROP',
      RC_INT_BLOB, HFN.DOT_EF_BASE, 'INVOKE', FN.PK_EF, 'INVOKE', 'TOALTSTACK', // alt: [rc0_int]
      RC_FULL_LANE_MAJOR, dep('s', 1), 'PICK', dep('u', 2), 'PICK',
      new Uint8Array(0), new Uint8Array(0),
      'BEGIN',
        4, 'ROLL', 64, 'SPLIT', 'TOALTSTACK',
        dep('eqf', 5), 'PICK', 'SWAP', HFN.DOT_EF_BASE, 'INVOKE',
        4, 'PICK', 'SIZE', 'NIP', 'NOT', 'IF',
          'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'TOALTSTACK',
          HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'ENDIF',
        6, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK', FN.PK_EF, 'INVOKE', 5, 'ROLL', 'SWAP', 'CAT',
        5, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.SQE, 'INVOKE',
        3, 'ROLL', 'TOALTSTACK', FN.MULE, 'INVOKE', FN.PK_EF, 'INVOKE', 'CAT',
        'FROMALTSTACK', 'SWAP',
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT',
        4, 'ROLL', 4, 'ROLL',
        4, 'PICK', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      4, 'ROLL', 'DROP', 3, 'ROLL', 'DROP', 2, 'ROLL', 'DROP',
    );
    frame.push('xb', 'u2xb');

    // Initialize Horner acc = (0, 0, 0)
    body.push(0, 0, 0);
    const foldC = (extra = 0) => [
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      ...getEF(dep('al', 3 + extra), 0), FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', FN.ADDE, 'INVOKE',
    ];

    // 1-8: A_0..A_7 (loop over i=0..7 using u_rem, xb_rem!)
    body.push(
      0, dep('u', 4), 'PICK', dep('xb', 5), 'PICK',        // [acc(3), i=0, u_rem, xb_rem]
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',// [acc(3), i, u_rem, x(3)] | alt: [xb_rem']
        2, 'PICK', 2, 'PICK', 2, 'PICK', FN.SQE, 'INVOKE', FN.MULE, 'INVOKE', // x^3
        3, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', // [acc(3), i, x^3(3), u(3)] | alt: [xb', u']
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',// u - x^3
        // sigma_i: F + Pt if i==0 else F (i is at depth 3!)
        ...getEF(dep('sel', 7), 1),
        6, 'PICK', 'NOT', 'IF', ...getEF(dep('sel', 10), 2), FN.ADDE, 'INVOKE', 'ENDIF',
        FN.MULE, 'INVOKE',                                 // [acc(3), i, c(3)]
        // Move i (depth 3) to altstack, foldC, restore!
        3, 'ROLL', 'TOALTSTACK',
        ...foldC(0),
        'FROMALTSTACK', '1ADD', 'FROMALTSTACK', 'FROMALTSTACK', // [acc'(3), i+1, u_rem', xb_rem']
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', '2DROP', 'DROP',
    );

    // 9-16: B_0..B_7 (loop over i=0..7 using u_rem!)
    body.push(
      0, dep('u', 4), 'PICK',                              // [acc(3), i=0, u_rem]
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',// [acc(3), i, u(3)] | alt: [u']
        ...getEF(dep('sel', 7), 0),                        // L
        6, 'PICK', 0, 'GREATERTHAN', 'IF', ...getEF(dep('sel', 10), 2), FN.ADDE, 'INVOKE', 'ENDIF', // +Pt if i>=1
        6, 'PICK', 4, 'GREATERTHAN', 'IF', ...getEF(dep('sel', 10), 3), FN.ADDE, 'INVOKE', 'ENDIF', // +C if i>=5
        FN.MULE, 'INVOKE',
        3, 'ROLL', 'TOALTSTACK',
        ...foldC(0),
        'FROMALTSTACK', '1ADD', 'FROMALTSTACK',
        'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', '2DROP',
    );

    // 17-24: C_0..C_7 (loop over j=0..7!)
    // Precompute pt_sum = u2x[0] + sum_{i=1}^7 s[i]
    body.push(
      ...getEF(dep('u2xb', 3), 0),
      dep('s', 6), 'PICK', 24, 'SPLIT', 'NIP', ...sumSlice, FN.ADDE, 'INVOKE',
      FN.PK_EF, 'INVOKE',                                  // [acc(3), pt_sum_24B]
      ME_BLOB, DIAG_BLOB, dep('sn', 6), 'PICK', 0,         // [acc(3), pt_sum, me_rem, dg_rem, sn_rem, j=0]
      'BEGIN',
        // Depths above acc(3): 0=j, 1=sn_rem, 2=dg_rem, 3=me_rem, 4=pt_sum (extra=5)
        'SWAP', 24, 'SPLIT', 'TOALTSTACK',                 // [acc(3), pt_sum, me_rem, dg_rem, j, sn_jB] | alt: [sn']
        'ROT', 8, 'SPLIT', 'TOALTSTACK',                   // [acc(3), pt_sum, me_rem, j, sn_jB, dg_jB] | alt: [sn', dg']
        3, 'ROLL', 8, 'SPLIT', 'TOALTSTACK',               // [acc(3), pt_sum, j, sn_jB, dg_jB, me_row] | alt: [sn', dg', me']
        // Stack above acc(3): [pt_sum(4), j(3), sn_jB(2), dg_jB(1), me_row(0)] (extra=5)
        // 1) lhs = (1 - C) * sn_j
        ...getEF(dep('sel', 8), 3), ...oneM,
        5, 'ROLL', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', // [acc(3), pt_sum, j, dg_jB, me_row, lhs(3)] (extra=7)
        // 2) f_term = F * DOT_ME_ROW(u2xb, me_row)
        dep('u2xb', 10), 'PICK', 4, 'PICK', HFN.DOT_ME_ROW, 'INVOKE',
        ...getEF(dep('sel', 13), 1), FN.MULE, 'INVOKE',    // [..., pt_sum, j, dg_jB, me_row, lhs(3), f(3)] (extra=10)
        // 3) l_term = L * DOT_ME_ROW(s, me_row) (consumes me_row at depth 6)
        dep('s', 13), 'PICK', 7, 'ROLL', HFN.DOT_ME_ROW, 'INVOKE',
        ...getEF(dep('sel', 15), 0), FN.MULE, 'INVOKE',
        FN.ADDE, 'INVOKE',                                 // [acc(3), pt_sum, j, dg_jB, lhs(3), fl(3)] (extra=9)
        // 4) pt_term = Pt * (dg_j * (u2x[0] if j==0 else s[j]) + pt_sum)
        //    j is at depth 7, dg_jB is at depth 6, pt_sum is at depth 8!
        7, 'PICK', 'IF',
          dep('s', 12), 'PICK', 8, 'PICK', 24, 'MUL', HFN.GET_EF, 'INVOKE',
        'ELSE',
          ...getEF(dep('u2xb', 12), 0),
        'ENDIF',                                           // [..., pt_sum, j, dg_jB, lhs(3), fl(3), lane(3)] (extra=12)
        9, 'ROLL', B0, 'CAT', 'BIN2NUM', FN.MULF, 'INVOKE',// consumes dg_jB! (extra=11)
        10, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE', // + pt_sum (pt_sum at depth 10!)
        ...getEF(dep('sel', 14), 2), FN.MULE, 'INVOKE',    // * Pt
        FN.ADDE, 'INVOKE',                                 // rhs = fl + pt_term (extra=8: pt_sum, j, lhs(3), rhs(3))
        FN.SUBE, 'INVOKE',                                 // c_j = lhs - rhs (extra=5: pt_sum, j, c(3))
        // Stash [pt_sum, j] onto altstack to foldC into acc(3):
        4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',  // [acc(3), c(3)] | alt: [sn', dg', me', pt_sum, j]
        ...foldC(0),                                       // [acc'(3)]
        'FROMALTSTACK', '1ADD', 'FROMALTSTACK', 'SWAP',    // [acc'(3), pt_sum, j+1]
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',    // [acc'(3), pt_sum, j+1, me', dg', sn']
        3, 'ROLL',                                         // [acc'(3), pt_sum, me', dg', sn', j+1]
        'OVER', 'SIZE', 'NIP', 'NOT',
      'UNTIL',
      '2DROP', '2DROP', 'DROP',                            // drop pt_sum, me, dg, sn, j -> [acc(3)]
    );

    // 25-32: D_0..D_7 = c_not_last * (sn_j - w_j)
    body.push(
      ...getEF(dep('u', 3), 4), FN.PK_EF, 'INVOKE',        // [acc(3), u4_24B]
      0,                                                   // [acc(3), u4_24B, j=0]
      'BEGIN',
        // extra=2 (u4, j):
        'DUP', 4, 'LESSTHAN', 'IF',
          // w_j = s_j + u4 * (u_j - s_j)
          dep('s', 5), 'PICK', 1, 'PICK', 24, 'MUL', HFN.GET_EF, 'INVOKE', // s_j
          dep('u', 8), 'PICK', 4, 'PICK', 24, 'MUL', HFN.GET_EF, 'INVOKE', // u_j
          dep('s', 11), 'PICK', 7, 'PICK', 24, 'MUL', HFN.GET_EF, 'INVOKE', // s_j
          FN.SUBE, 'INVOKE',
          7, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
        'ELSE',
          // k = j - 4; w_j = u_k + u4 * (s_k - u_k)
          'DUP', 4, 'SUB', 24, 'MUL',                      // [..., u4, j, 24*k]
          dep('u', 6), 'PICK', 1, 'PICK', HFN.GET_EF, 'INVOKE', // u_k
          dep('s', 9), 'PICK', 4, 'PICK', HFN.GET_EF, 'INVOKE', // s_k
          dep('u', 12), 'PICK', 7, 'PICK', HFN.GET_EF, 'INVOKE', // u_k
          FN.SUBE, 'INVOKE',
          8, 'PICK', HFN.UNPF_FAST, 'INVOKE', FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
          3, 'ROLL', 'DROP',                               // drop 24*k
        'ENDIF',                                           // [acc(3), u4, j, w_j(3)]
        dep('sn', 8), 'PICK', 4, 'PICK', 24, 'MUL', HFN.GET_EF, 'INVOKE', // sn_j
        5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',// sn_j - w_j
        ...getEF(dep('sel', 8), 6), FN.MULE, 'INVOKE',     // c_not_last * (sn_j - w_j)
        4, 'ROLL', 'TOALTSTACK', 3, 'ROLL', 'TOALTSTACK',  // [acc(3), c(3)] | alt: [u4, j]
        ...foldC(0),
        'FROMALTSTACK', '1ADD', 'FROMALTSTACK', 'SWAP',    // [acc'(3), u4, j+1]
        'DUP', 8, 'NUMEQUAL',
      'UNTIL',
      '2DROP',                                             // [acc(3)]
    );

    // 33: E = C * u4 * (u4 - 1)
    body.push(
      ...getEF(dep('sel', 3), 3),
      ...getEF(dep('u', 6), 4),
      2, 'PICK', 2, 'PICK', 2, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.MULE, 'INVOKE', ...foldC(0),
    );
    // 34: F2 = c_z * u4
    body.push(...getEF(dep('sel', 3), 7), ...getEF(dep('u', 6), 4), FN.MULE, 'INVOKE', ...foldC(0));
    // 35-38: G_0..3 = is_first * (s_{4+k} - IV_NF[k])
    for (let k = 0; k < 4; k++) {
      body.push(
        ...getEF(dep('sel', 3), 4),
        ...getEF(dep('s', 6), 4 + k),
        ...(IV_NF[k] === 0n ? [] : [IV_NF[k], 0, 0, FN.SUBE, 'INVOKE']),
        FN.MULE, 'INVOKE', ...foldC(0),
      );
    }
    // 39-42: H_0..3 = c_z * (s_j - nf_j)
    for (let j = 0; j < 4; j++) {
      body.push(
        ...getEF(dep('sel', 3), 7),
        ...getEF(dep('s', 6), j),
        dep('nf', 9), 'PICK', ...(j > 0 ? [8 * j, 'SPLIT', 'NIP'] : []), 8, 'SPLIT', 'DROP', B0, 'CAT', 'BIN2NUM', 0, 0,
        FN.SUBE, 'INVOKE', FN.MULE, 'INVOKE', ...foldC(0),
      );
    }
    // 43-46: I_0..3 = is_last * (s_j - ROOT_j)
    for (let j = 0; j < 4; j++) {
      body.push(
        ...getEF(dep('sel', 3), 5),
        ...getEF(dep('s', 6), j),
        rootLanes[j], 0, 0, FN.SUBE, 'INVOKE',
        FN.MULE, 'INVOKE', ...foldC(0),
      );
    }
    // 47-51: J_0..4 = is_last * u_i
    for (let i = 0; i < 5; i++) {
      body.push(...getEF(dep('sel', 3), 5), ...getEF(dep('u', 6), i), FN.MULE, 'INVOKE', ...foldC(0));
    }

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

  // 29. EVAL_W0: [z_360B, r_240B, rp_240B, gamma_24B, beta_24B, eta_24B] -> [w0, w1, w2]
  {
    const frame = ['z', 'r', 'rp', 'gm', 'bt', 'et'];
    const dep = (name, extra = 0) => (frame.length - 1 - frame.indexOf(name)) + extra;
    const body = [];

    // colW_gamma
    body.push(1, 0, 0, ...getEF(dep('gm', 3), 0));
    for (let b = 0; b < 4; b++) {
      body.push(
        2, 'PICK', 2, 'PICK', 2, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
        ...getEF(dep('z', 9), 10 + b), FN.MULE, 'INVOKE',
        'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.MULE, 'INVOKE',
        'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
        ...(b < 3 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']),
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        ...(b < 3 ? [5, 'ROLL', 5, 'ROLL', 5, 'ROLL'] : []),
      );
    }
    body.push(
      dep('r', 3), 'PICK', dep('z', 4), 'PICK', 240, 'SPLIT', 'DROP',
      FN.EVAL_EQ10, 'INVOKE', FN.MULE, 'INVOKE',
    );

    // colW_beta
    body.push(...getEF(dep('z', 3), 13), ...oneM, ...getEF(dep('bt', 6), 0));
    for (let b = 0; b < 3; b++) {
      body.push(
        2, 'PICK', 2, 'PICK', 2, 'PICK', 1, 0, 0, FN.SUBE, 'INVOKE',
        ...getEF(dep('z', 12), 10 + b), FN.MULE, 'INVOKE',
        'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
        8, 'ROLL', 8, 'ROLL', 8, 'ROLL', FN.MULE, 'INVOKE',
        'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
        ...(b < 2 ? [FN.SQE, 'INVOKE'] : ['2DROP', 'DROP']),
        'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
        ...(b < 2 ? [5, 'ROLL', 5, 'ROLL', 5, 'ROLL'] : []),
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

    // eq6(z[0..6]) -> reuse EVAL_EQ5 on 144B!! (EVAL_EQ5 loops over any k variables!)
    body.push(dep('z', 0), 'PICK', 144, 'SPLIT', 'DROP', FN.EVAL_EQ5, 'INVOKE');
    frame.push('eq6');

    // etas = [eta2, eta3, eta4, eta5]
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

    // zc_acc * (1 - z[6]):
    // Factor out 512*eta2 and eta3:
    //   zc_acc = eq6[0]*(1024*eta2 + eta3) + 512*eta2 * sum_{k=1}^{50} eq6[k] + eta3 * sum_{i=0}^9 sum_{d=1}^5 eq6[k]*r_i^d
    //   Saves 100 MULEs + 50 MULFs!
    body.push(
      // sum_eq_zc = sum_{k=1}^{50} eq6[k] (50 ADDEs, ZERO MULEs!)
      0, 0, 0, dep('eq6', 3), 'PICK', 24, 'SPLIT', 'NIP', 1200, 'SPLIT', 'DROP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
      ...getEF(dep('etas', 3), 0), 512, FN.MULF, 'INVOKE', FN.MULE, 'INVOKE', // [512*eta2 * sum_eq_zc]
      // Add eq6[0]*(1024*eta2 + eta3)
      ...getEF(dep('eq6', 3), 0),
      ...getEF(dep('etas', 6), 0), 1024, FN.MULF, 'INVOKE',
      ...getEF(dep('etas', 9), 1), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',                // [zc_base(3)]
      // Compute dot_zc = sum_{i=0}^9 sum_{d=1}^5 eq6[1+5i+d-1] * r_i^d (50 MULEs total!)
      0, 0, 0,
      dep('r', 6), 'PICK',
      dep('eq6', 7), 'PICK', 24, 'SPLIT', 'NIP', 1200, 'SPLIT', 'DROP',
      'BEGIN',
        'SWAP', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', // [dot(3), eq_rem, ri(3)] | alt: [r_rem']
        2, 'PICK', 2, 'PICK', 2, 'PICK',                   // [dot(3), eq_rem, ri(3), pw(3)]
        ...[1, 2, 3, 4, 5].flatMap((d) => [
          6, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', // [dot(3), ri(3), pw(3), eq_k(3)] | alt: [r_rem', eq_rem']
          5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',            // eq_k * pw
          11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.ADDE, 'INVOKE',         // [ri(3), pw(3), dot'(3)]
          'FROMALTSTACK',
          9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
          9, 'ROLL', 9, 'ROLL', 9, 'ROLL',                               // [dot'(3), eq_rem', ri(3), pw(3)]
          ...(d < 5 ? [5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE'] : []),
        ]),
        '2DROP', '2DROP', '2DROP',
        'FROMALTSTACK', 'SWAP',
        'OVER', 'SIZE', 'NIP', 'NOT',
      'UNTIL', '2DROP',
      ...getEF(dep('etas', 6), 1), FN.MULE, 'INVOKE',      // eta3 * dot_zc
      FN.ADDE, 'INVOKE',                                   // zc_acc
      ...getEF(dep('z', 3), 6), ...oneM, FN.MULE, 'INVOKE',
      FN.PK_EF, 'INVOKE',
    );
    frame.push('zcm');

    // sh_acc * z[6] (same factoring: saves 40 MULEs + 20 MULFs!)
    body.push(
      0, 0, 0, dep('eq6', 3), 'PICK', 24, 'SPLIT', 'NIP', 480, 'SPLIT', 'DROP',
      'BEGIN',
        24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE', FN.ADDE, 'INVOKE',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
      ...getEF(dep('etas', 3), 2), 512, FN.MULF, 'INVOKE', FN.MULE, 'INVOKE',
      ...getEF(dep('eq6', 3), 0),
      ...getEF(dep('etas', 6), 2), 1024, FN.MULF, 'INVOKE',
      ...getEF(dep('etas', 9), 3), FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      0, 0, 0,
      dep('rp', 6), 'PICK',
      dep('eq6', 7), 'PICK', 24, 'SPLIT', 'NIP', 480, 'SPLIT', 'DROP',
      'BEGIN',
        'SWAP', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
        2, 'PICK', 2, 'PICK', 2, 'PICK',
        ...[1, 2].flatMap((d) => [
          6, 'ROLL', 24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
          5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
          11, 'ROLL', 11, 'ROLL', 11, 'ROLL', FN.ADDE, 'INVOKE',
          'FROMALTSTACK',
          9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
          9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
          ...(d < 2 ? [5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE'] : []),
        ]),
        '2DROP', '2DROP', '2DROP',
        'FROMALTSTACK', 'SWAP',
        'OVER', 'SIZE', 'NIP', 'NOT',
      'UNTIL', '2DROP',
      ...getEF(dep('etas', 6), 3), FN.MULE, 'INVOKE',
      FN.ADDE, 'INVOKE',
      ...getEF(dep('z', 3), 6), FN.MULE, 'INVOKE',
      ...getEF(dep('zcm', 3), 0), FN.ADDE, 'INVOKE',
    );

    for (const zi of [7, 8, 9, 12, 13]) {
      body.push(...getEF(dep('z', 3), zi), ...oneM, FN.MULE, 'INVOKE');
    }
    body.push(...getEF(dep('z', 3), 14), FN.MULE, 'INVOKE');
    body.push(
      ...getEF(dep('z', 3), 10), ...oneM,
      ...getEF(dep('z', 6), 11), ...oneM, FN.MULE, 'INVOKE',
      0, 1, 0,
      ...getEF(dep('z', 9), 10), FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 11), ...oneM, FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      0, 0, 1,
      ...getEF(dep('z', 9), 10), ...oneM, FN.MULE, 'INVOKE',
      ...getEF(dep('z', 9), 11), FN.MULE, 'INVOKE', FN.ADDE, 'INVOKE',
      FN.MULE, 'INVOKE',
      ...getEF(dep('wit', 3), 0), FN.ADDE, 'INVOKE',
    );

    body.push('TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK');
    for (let i = 0; i < frame.length; i++) body.push('DROP');
    body.push('FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK');
    def(FN.EVAL_W0, ...body);
  }

  // 30. EVAL_EQ_POW10_EF: [z0, z1, z2, r1_240B] -> [eq0, eq1, eq2]
  def(FN.EVAL_EQ_POW10_EF,
    1, 0, 0, 6, 'ROLL', 6, 'ROLL', 6, 'ROLL', 6, 'ROLL',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.MULE, 'INVOKE',
      2, 'PICK', 2, 'PICK', 2, 'PICK', FN.ADDE, 'INVOKE',
      'ROT', 1, 'ADD', P, 'MOD', 'ROT', 'ROT',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SUBE, 'INVOKE',
      5, 'PICK', 5, 'PICK', 5, 'PICK', FN.SUBE, 'INVOKE',
      5, 'ROLL', 5, 'ROLL', 5, 'ROLL', FN.SQE, 'INVOKE',
      'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
      FN.MULE, 'INVOKE',
      'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', '2DROP', 'DROP',
  );

  // 31. EVAL_FINAL_MLE: [a_final_3072B, alpha_fin_168B] -> [v0, v1, v2]
  def(FN.EVAL_FINAL_MLE,
    24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
    3, 'ROLL', new Uint8Array(0),
    'BEGIN',
      'SWAP', 192, 'SPLIT', 'TOALTSTACK',
      'BEGIN',
        24, 'SPLIT', 24, 'SPLIT', 'TOALTSTACK',
        FN.UNP_EF, 'INVOKE',
        7, 'PICK', 7, 'PICK', 7, 'PICK', FN.MULE, 'INVOKE',
        3, 'ROLL', FN.UNP_EF, 'INVOKE',
        FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE', 'CAT',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'UNTIL', 'DROP',
      'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
      'IF', 'DROP', 1, 'ELSE', 'SWAP', 0, 'ENDIF',
    'UNTIL',
    'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
    'BEGIN',
      24, 'SPLIT', 'TOALTSTACK', HFN.UNPF_FAST, 'INVOKE',
      3, 'ROLL', new Uint8Array(0),
      'BEGIN',
        'SWAP', 24, 'SPLIT', 24, 'SPLIT', 'TOALTSTACK',
        HFN.UNPF_FAST, 'INVOKE',
        7, 'PICK', 7, 'PICK', 7, 'PICK', FN.MULE, 'INVOKE',
        3, 'ROLL', HFN.UNPF_FAST, 'INVOKE',
        FN.ADDE, 'INVOKE', FN.PK_EF, 'INVOKE', 'CAT',
        'FROMALTSTACK', 'DUP', 'SIZE', 'NIP', 'NOT',
        'IF', 'DROP', 1, 'ELSE', 'SWAP', 0, 'ENDIF',
      'UNTIL',
      'TOALTSTACK', '2DROP', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK',
      'DUP', 'SIZE', 'NIP', 'NOT',
    'UNTIL',
    'DROP', HFN.UNPF_FAST, 'INVOKE',
  );

  return Uint8Array.from(defs.flatMap((d) => [...d]));
}
