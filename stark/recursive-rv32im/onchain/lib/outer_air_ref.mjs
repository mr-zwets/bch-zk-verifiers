// Pure-JS bit-exact reference mirror of `prover/src/outer_air.rs::eval_outer_air_precomp`
// for Stage 3 (`REC3-RV32IM-v1`): 8,192 x 64, M0 = 19, N_NEXT = 32, DEG_ZC = 9, 770 constraints.
//
// Exports:
//   - DM-GL16 constants (DIAG_16, RC_INIT, RC_INT, RC_FINAL, DOMAIN_*, TAG_POW)
//   - InnerWhirConfig presets (INNER_PROD_CFG, INNER_DEV_CFG, headerElems)
//   - OuterAirPrecompJS (precomputed tables from PubStmtBytes + InnerChalRv32 + InnerWhirConfig)
//   - evalOuterAirPartsJS (returns exact partial Horner sums for P0=197, P1=141, P2=135, P3a=192, P3b=105,
//     plus P3=297 and combined 770-constraint airV, 100% bit-exact against Rust `parity.air_v`!)
import {
  P, W, INV_2, fMod, fAdd, fSub, fMul, fPow, fInv, twoAdicGen, bitrev,
  efZero, efOne, efFromBase, efAdd, efSub, efNeg, efScale, efAddBase, efMul, efSq, efEq,
  readU64le, readU32le, readU24le, readEF, buildEqTableJS, evalEqJS,
  OUTER_LOG_ROWS, OUTER_N_COLS, OUTER_N_NEXT, PUB_STMT_BYTES, INNER_CHAL_BYTES,
} from './js_ref.mjs';
import {
  computeInPubRv32JS, evalRv32imAirJS, evalRv32imLeafCombinedJS,
  IC_OFF, RV32_LOG_ROWS, RV32_M0_IN, RV32_LB_IN, RV32_K0_IN, RV32_K1_IN,
  RV32_M_FIN_IN, RV32_Q0, RV32_Q1, TAG_ROM,
} from './rv32im_ref.mjs';

export const T = 16;
export const RATE = 11;
export const CAP = 5;
export const R_P = 22;
export const MAX_ROM = 320;
export const MAX_INIT = 320;
export const ELF_STREAM_ELEMS = 2 + MAX_ROM * 7 + MAX_INIT * 3; // 3,202
export const ELF_STREAM_PERMS = Math.ceil(ELF_STREAM_ELEMS / RATE); // 292
export const MERKLE3_DEPTH = 13;
export const GKR4_LAYERS = 6;
export const LEAF0_IN_ELEMS = 1 << RV32_K0_IN; // 64
export const LEAF1_IN_ELEMS = 1 << RV32_K1_IN; // 32
export const SALT_IN_ELEMS = 2;
export const LOG_N0_IN = RV32_M0_IN + RV32_LB_IN; // 26
export const LOG_N1_IN = LOG_N0_IN - 1; // 25

export const BLK_ELF_START = 20;
export const ELF_PERMS_PER_BLK = 48;
export const TR_TOTAL_PERMS = 191;

export const C_SBOX_A = 32;
export const C_SBOX_B = 48;
export const C_TRIT = 31;

export const DOMAIN_LEAF = 0x524543334c454146n;
export const DOMAIN_NODE_3 = 0x524543334e4f4433n;
export const DOMAIN_ELF_PROG = 0x52454333454c4650n;
export const TAG_POW = 0x52454333504f5700n;

export const DOMAIN_FS_IN = [
  0xe3b0645ad7278c26n,
  0x07eedc163ed12029n,
  0xf68382e4c2a86608n,
  0x6d7761f98e27f793n,
];

export const DIAG_16 = [
  0xfffffffeffffffffn, 0x0000000000000001n, 0x0000000000000002n, 0x0000000000000004n,
  0x0000000000000008n, 0x0000000000000010n, 0x0000000000000020n, 0x0000000000000040n,
  0x0000000000000080n, 0x0000000000000100n, 0x0000000000000200n, 0x0000000000000400n,
  0x0000000000000800n, 0x0000000000001000n, 0x0000000000002000n, 0x0000000000004000n,
];

export const RC_INIT = [
  [
    0xf7c109b60b59b537n, 0xcf563b71d3ee3071n, 0x94f1fd88b26268aen, 0x8e221715e495c582n,
    0x2b7974dd0b02d87bn, 0x2dcee8f15b84acf0n, 0xf85817774c694b0bn, 0x2b8e89cc43127cf7n,
    0xe69cd64fe58c1812n, 0xb0771f554cd33942n, 0x10979a85e11b007an, 0x1fb1ab93bc2d2e57n,
    0xdc7c6d2d52d3a064n, 0xae5434d5a62f79f6n, 0x969f3efbbbbf53dan, 0x2c7837f3622e54f5n,
  ],
  [
    0x4bd0eeb87a1e1c53n, 0x7eefa60e5818b560n, 0xe7cf0bdc4b6c709fn, 0xc34230a154abdd91n,
    0x42fe5cc0274bac01n, 0x0f28ae413fa71a4dn, 0x6dbabe622646cb06n, 0x9e818f6e162d3a79n,
    0x1cb6785a4c1ad7c0n, 0x477e452d7a36a63cn, 0x58cb29ec0f2e17a6n, 0xaeda42710a853d9an,
    0xb3fa00101b1cd77bn, 0x80177cf092264ecfn, 0x22ee1f7087caa6e3n, 0x42e20bc52bb493c7n,
  ],
  [
    0x75c60577886e3ed8n, 0x2fc81c5285c31bbcn, 0xb670d66590377cd1n, 0x4ac069aed0dfad1bn,
    0x6f000543fbdbdb63n, 0xd20e32df5e0af0bbn, 0x1de5ac910137ee9cn, 0x82a9003608f1fcc9n,
    0x37b3068ee138e8e7n, 0xefef4b417130a338n, 0xf8f0e9cf3bd86770n, 0xd80944e0ce22f2d7n,
    0x3b4d8440d3784b97n, 0x64f5b2ef22e32c9fn, 0xfe44623d0226ff2bn, 0x41437667a9a698a3n,
  ],
  [
    0x70d364493f0d90b7n, 0xbdad506e12e9624cn, 0xeda261c0006d10e0n, 0xdeec34c9e98d359an,
    0x343f613656ca6c2an, 0xfb62a5576dbc2055n, 0x864af01279efae37n, 0x95746544370924cbn,
    0xbea8b467633f1f68n, 0x800b515fde6fd4aan, 0xaa7bc94670dd74a9n, 0x23287ad0c311deacn,
    0xdb61913711a85b7en, 0x0980acd2f11a576dn, 0x37aca4ec5253b4cdn, 0x304773a275ee32c1n,
  ],
];

export const RC_INT = [
  0xbd01fbeda9f4d7c8n, 0x723af21f4f5ccde5n, 0x2d12cb97a2e9d937n, 0xc96b282fc4fcd331n,
  0xa87c548d41f6c7b2n, 0xc33110d595b5b867n, 0x2016667de63bd5a9n, 0x163507d9222d28acn,
  0x4b5de72cf982a73bn, 0x13c0187e22426e45n, 0xedaa1fb053ccb50bn, 0xe67b793aea2fef7bn,
  0x35881639f256ed51n, 0xf4b5bed54f1596a7n, 0xe2d08b68ae907a65n, 0xa47c44ff8dda239fn,
  0x974e7c6b7dd5dbcan, 0x6251656316920ba9n, 0x3f150040623a9b75n, 0x072d4ff779313906n,
  0xdb69ea19a305eff1n, 0xeafe790f6e0d8f5cn,
];

export const RC_FINAL = [
  [
    0x85dd3ff737b9e3efn, 0x2445fe12bb713076n, 0x30967065d6670678n, 0xcaddfead241dd955n,
    0xfbbb67a1f7720965n, 0x9125c9f2160ecee2n, 0xbffcc758eb6259bfn, 0x23d4c7a8e4ac3bcdn,
    0x8aa1806ac0426dd3n, 0xda5a120d22e3c55cn, 0x1f19221c5c570903n, 0xb7f1b275078a8580n,
    0x4a5575aa8d7d6333n, 0x80d0e89d76ddcd99n, 0xf23e4f23a6aee265n, 0x1aacf2a9124a83f7n,
  ],
  [
    0x38d05d354d261cbcn, 0x224e936ff9d58d5bn, 0x2b1e358e4e31c32en, 0x688e2555bbc3af7dn,
    0x29036d4b96dad348n, 0x73d544ee792c846fn, 0x5745457044bb654bn, 0x4be4acc2a9d87964n,
    0x1425bae6f938e749n, 0x43bd84442ad4c6e1n, 0x9e8e4a5440c11acdn, 0xd1afa6b2a7efdaabn,
    0x90e24abfc09cb25cn, 0xd89d409d4a06ba66n, 0x8f167f10936b538en, 0x5d96559694d83cbcn,
  ],
  [
    0x6bb720ef74449c20n, 0xe450e355b8658905n, 0xd73af8b7e09fe686n, 0x4e463bb80cb84185n,
    0xa06383f202303d73n, 0x3efda405aa671353n, 0x18bb7e5d73cf69a3n, 0x43d14038bbfb241en,
    0x7c7ad6c158b478d9n, 0x112fe3c76ae3e470n, 0x5f9c31253bb48a43n, 0x47b8f51d4f56fe9en,
    0xb9ca58bb9b72c6f8n, 0x86d9cda38fb884c2n, 0x7502c4a98b4c8c68n, 0x7eb000a78825f03cn,
  ],
  [
    0x8beff0d9d89f1927n, 0x5d502f278f636e69n, 0xd7919a2d0a4598f5n, 0x0c3c5942eb4432c8n,
    0xf892ed54cc626c89n, 0x4a0efa6a124164aen, 0x48d2d7c29cbbd971n, 0x850a0c3178a4c1fcn,
    0xcf0446d4ac6c1fd7n, 0xaa20980f4ce3a315n, 0x64421e5f88f1a7dcn, 0xda01e85f8c0f1940n,
    0xb3b4e25a0e92925en, 0xf4e2d481777dd0b5n, 0x8ae1f73643ca7f5dn, 0x3d215c7c84147bc0n,
  ],
];

export const INNER_PROD_CFG = {foldPow: [24, 26], queryPow: [22, 20]};
export const INNER_DEV_CFG = {foldPow: [8, 8], queryPow: [8, 8]};

export const PART_COUNTS_4 = [197, 141, 135, 297]; // 770
export const PART_COUNTS_5 = [197, 141, 135, 192, 105]; // 770

export function innerHeaderElems(innerCfg) {
  return [
    0x5245433352563332n, // "REC3RV32"
    BigInt(RV32_M0_IN),
    BigInt(RV32_LB_IN),
    BigInt(RV32_K0_IN),
    BigInt(RV32_K1_IN),
    BigInt(RV32_Q0),
    BigInt(RV32_Q1),
    BigInt(GKR4_LAYERS),
    BigInt(innerCfg.foldPow[0]),
    BigInt(innerCfg.foldPow[1]),
    BigInt(innerCfg.queryPow[0]),
    BigInt(innerCfg.queryPow[1]),
  ];
}

export function parsePubStmtBytes(raw) {
  if (raw.length !== PUB_STMT_BYTES) throw new Error(`bad pubStmt len ${raw.length}`);
  const progHashGl16 = Array.from({length: 5}, (_, i) => readU64le(raw, 8 * i));
  const pcInit = readU32le(raw, 40);
  const exitCode = readU32le(raw, 44);
  const nPubIn = raw[48];
  const nPubOut = raw[49];
  const pubIn = Array.from({length: 8}, (_, i) => readU32le(raw, 52 + 4 * i));
  const pubOut = Array.from({length: 8}, (_, k) => [readU32le(raw, 84 + 8 * k), readU32le(raw, 88 + 8 * k)]);
  const ctx = Array.from({length: 4}, (_, i) => readU64le(raw, 148 + 8 * i));
  const transcriptElems = [
    ...progHashGl16,
    BigInt(pcInit), BigInt(exitCode), BigInt(nPubIn), BigInt(nPubOut),
    ...pubIn.map((v) => BigInt(v)),
    ...pubOut.flatMap(([a, b]) => [BigInt(a), BigInt(b)]),
    ...ctx,
  ];
  return {
    progHashGl16, pcInit, exitCode, nPubIn, nPubOut,
    pubIn, pubOut,
    activePubIn: pubIn.slice(0, nPubIn),
    activePubOut: pubOut.slice(0, nPubOut),
    ctx,
    transcriptElems,
  };
}

export function parseInnerChalBytes(ic) {
  if (ic.length !== INNER_CHAL_BYTES) throw new Error(`bad innerChal len ${ic.length}`);
  const rt0In = Array.from({length: 5}, (_, i) => readU64le(ic, IC_OFF.RT0_IN + 8 * i));
  const rt1In = Array.from({length: 5}, (_, i) => readU64le(ic, IC_OFF.RT1_IN + 8 * i));
  const aFinalIn = Array.from({length: 32}, (_, i) => readEF(ic, IC_OFF.A_FINAL + 24 * i));
  const alphas0 = Array.from({length: 6}, (_, i) => readEF(ic, IC_OFF.ALPHAS0 + 24 * i));
  const alphas1 = Array.from({length: 5}, (_, i) => readEF(ic, IC_OFF.ALPHAS1 + 24 * i));
  const alphasFin = Array.from({length: 5}, (_, i) => readEF(ic, IC_OFF.ALPHAS_FIN + 24 * i));
  const oodZ1 = readEF(ic, IC_OFF.OOD_Z1);
  const oodY1 = readEF(ic, IC_OFF.OOD_Y1);
  const gamma0 = readEF(ic, IC_OFF.GAMMA_0);
  const sumS0 = readEF(ic, IC_OFF.SUM_S0);
  const gkrR = Array.from({length: 49}, (_, i) => readEF(ic, IC_OFF.GKR_R + 24 * i));
  const gammaLu = readEF(ic, IC_OFF.GAMMA_LU);
  const betaLu = readEF(ic, IC_OFF.BETA_LU);
  const alphaAir = readEF(ic, IC_OFF.ALPHA_AIR);
  const lambdaLu = readEF(ic, IC_OFF.LAMBDA_LU);
  const kappa = readEF(ic, IC_OFF.KAPPA);
  const rhoZc = readEF(ic, IC_OFF.RHO_ZC);
  const betaSh = readEF(ic, IC_OFF.BETA_SH);
  const rhoSh = readEF(ic, IC_OFF.RHO_SH);
  const gammaCol = readEF(ic, IC_OFF.GAMMA_COL);
  const eta = readEF(ic, IC_OFF.ETA);
  const rZc = Array.from({length: 9}, (_, i) => readEF(ic, IC_OFF.R_ZC + 24 * i));
  const rSh = Array.from({length: 9}, (_, i) => readEF(ic, IC_OFF.R_SH + 24 * i));
  const colEval = Array.from({length: 64}, (_, i) => readEF(ic, IC_OFF.COL_EVAL + 24 * i));
  const nextEval = Array.from({length: 4}, (_, i) => readEF(ic, IC_OFF.NEXT_EVAL + 24 * i));
  const pubElf = Array.from({length: 6}, (_, i) => readEF(ic, IC_OFF.PUB_ELF + 24 * i));
  const q0Idx = Array.from({length: RV32_Q0}, (_, i) => readU24le(ic, IC_OFF.Q0_IDX + 3 * i));
  const q1Idx = Array.from({length: RV32_Q1}, (_, i) => readU24le(ic, IC_OFF.Q1_IDX + 3 * i));
  return {
    rt0In, rt1In, aFinalIn, alphas0, alphas1, alphasFin,
    oodZ1, oodY1, gamma0, sumS0, gkrR,
    gammaLu, betaLu, alphaAir, lambdaLu, kappa, rhoZc, betaSh, rhoSh, gammaCol, eta,
    rZc, rSh, colEval, nextEval, pubElf, q0Idx, q1Idx,
  };
}

// ===================================================================== E3 = [EF_outer; 3]
const e3Zero = () => [efZero(), efZero(), efZero()];
const e3One = () => [efOne(), efZero(), efZero()];
const e3FromInnerEF = (v) => [efFromBase(v[0]), efFromBase(v[1]), efFromBase(v[2])];
const e3FromSlice = (arr, off) => [arr[off], arr[off + 1], arr[off + 2]];
const e3Add = (a, b) => [efAdd(a[0], b[0]), efAdd(a[1], b[1]), efAdd(a[2], b[2])];
const e3Sub = (a, b) => [efSub(a[0], b[0]), efSub(a[1], b[1]), efSub(a[2], b[2])];
const e3ScaleF = (a, s) => [efScale(a[0], s), efScale(a[1], s), efScale(a[2], s)];
const e3ScaleEF = (a, s) => [efMul(a[0], s), efMul(a[1], s), efMul(a[2], s)];
const e3MulConst = (a, c) => {
  const [a0, a1, a2] = a;
  const [b0, b1, b2] = c;
  return [
    efAdd(efScale(a0, b0), efScale(efAdd(efScale(a1, b2), efScale(a2, b1)), W)),
    efAdd(efAdd(efScale(a0, b1), efScale(a1, b0)), efScale(efScale(a2, b2), W)),
    efAdd(efAdd(efScale(a0, b2), efScale(a1, b1)), efScale(a2, b0)),
  ];
};
const e3Mul = (a, b) => {
  const [a0, a1, a2] = a;
  const [b0, b1, b2] = b;
  return [
    efAdd(efMul(a0, b0), efScale(efAdd(efMul(a1, b2), efMul(a2, b1)), W)),
    efAdd(efAdd(efMul(a0, b1), efMul(a1, b0)), efScale(efMul(a2, b2), W)),
    efAdd(efAdd(efMul(a0, b2), efMul(a1, b1)), efMul(a2, b0)),
  ];
};

const sbox7EF = (x) => {
  const x2 = efSq(x);
  const x4 = efSq(x2);
  return efMul(x4, efMul(x2, x));
};

function applyM4EF(c) {
  const [x0, x1, x2, x3] = c;
  const t01 = efAdd(x0, x1);
  const t23 = efAdd(x2, x3);
  const t0123 = efAdd(t01, t23);
  const t01123 = efAdd(t0123, x1);
  const t01233 = efAdd(t0123, x3);
  return [
    efAdd(t01123, t01),
    efAdd(t01123, efAdd(x2, x2)),
    efAdd(t01233, t23),
    efAdd(t01233, efAdd(x0, x0)),
  ];
}

export function applyMeEF(st) {
  const out = new Array(T);
  for (let g = 0; g < 4; g++) {
    const b = 4 * g;
    const c = applyM4EF([st[b], st[b + 1], st[b + 2], st[b + 3]]);
    for (let j = 0; j < 4; j++) out[b + j] = c[j];
  }
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], out[4 * g + j]);
  }
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) out[4 * g + j] = efAdd(out[4 * g + j], s[j]);
  }
  return out;
}

export function applyMiEF(st) {
  let sum = st[0];
  for (let i = 1; i < T; i++) sum = efAdd(sum, st[i]);
  return st.map((v, i) => efAdd(efScale(v, DIAG_16[i]), sum));
}

// ===================================================================== Transcript Schedule
export function trPermStart(p) {
  if (p < 48) return 27 * 256 + 1 + 5 * p;
  if (p < 96) return 28 * 256 + 1 + 5 * (p - 48);
  if (p < 144) return 29 * 256 + 1 + 5 * (p - 96);
  if (p < 160) return 30 * 256 + 1 + 5 * (p - 144);
  if (p < 166) return 30 * 256 + 129 + 8 * (p - 160);
  if (p === 166) return 30 * 256 + 177;
  if (p === 167) return 30 * 256 + 182;
  if (p === 168) return 30 * 256 + 198;
  if (p === 169) return 30 * 256 + 214;
  if (p < 175) return 31 * 256 + 1 + 8 * (p - 170);
  if (p < 190) return 31 * 256 + 41 + 5 * (p - 175);
  return 31 * 256 + 128; // p === 190
}

export function trAbsUsesCur(p) {
  return (
    p === 0 || p === 48 || p === 96 || p === 144 ||
    (p >= 160 && p <= 166) || p === 168 || p === 169 ||
    (p >= 170 && p <= 175) || p === 190
  );
}

export function trExitCopiesMe(p) {
  return (
    p === 47 || p === 95 || p === 143 || p === 159 ||
    (p >= 160 && p <= 165) || p === 167 || p === 168 || p === 169 ||
    (p >= 170 && p <= 174) || p === 189 || p === 190
  );
}

export function gkrLayerPerms(k) {
  const tbl = [null, [8, 1, 10], [13, 3, 19], [22, 5, 32], [35, 7, 49], [52, 9, 70], [73, 11, 95]];
  return tbl[k];
}

// ===================================================================== Precomp
export function buildOuterAirPrecompJS(pubStmtBytes, innerChalBytes, innerCfg) {
  const pubStmt = parsePubStmtBytes(pubStmtBytes);
  const ch = parseInnerChalBytes(innerChalBytes);
  const inpubRaw = computeInPubRv32JS(innerChalBytes, pubStmt.activePubIn, pubStmt.activePubOut);
  const airVPub = evalRv32imAirJS(
    inpubRaw.rc, ch.colEval, ch.nextEval, inpubRaw.pubRow,
    pubStmt.pcInit, pubStmt.exitCode, ch.alphaAir,
  );
  const leafVPub = evalRv32imLeafCombinedJS(
    inpubRaw.rc, ch.colEval, ch.nextEval, inpubRaw.pubRow,
    ch.gammaLu, ch.betaLu, inpubRaw.rGroup, ch.lambdaLu,
  );
  const inpub = {
    airVPub,
    leafVPub,
    eqLuPub: inpubRaw.eqLu,
    eqGkrPub: inpubRaw.eqGkr,
    tShiftPub: inpubRaw.tShift,
    sigColPub: inpubRaw.sigCol,
    sigNextPub: inpubRaw.sigNext,
    w0Pub: inpubRaw.w0,
    wOodPub: inpubRaw.wOod,
    sumW0Pub: inpubRaw.sumW0,
    fFinPub: inpubRaw.fFin,
    wFinalFFinPub: inpubRaw.clExp,
  };

  const pow3_13 = [1n];
  for (let l = 1; l < MERKLE3_DEPTH; l++) pow3_13.push(fMul(pow3_13[l - 1], 3n));

  const wN0Inv = fInv(twoAdicGen(LOG_N0_IN));
  const wN1Inv = fInv(twoAdicGen(LOG_N1_IN));
  const gT0 = [], g2T0 = [], gT1 = [], g2T1 = [];
  let c0 = wN0Inv, c1 = wN1Inv;
  for (let l = 0; l < MERKLE3_DEPTH; l++) {
    gT0.push(c0); g2T0.push(fMul(c0, c0));
    gT1.push(c1); g2T1.push(fMul(c1, c1));
    c0 = fMul(fMul(c0, c0), c0);
    c1 = fMul(fMul(c1, c1), c1);
  }

  const eqLo = buildEqTableJS(ch.rZc.slice(0, 5));
  const eqHi = buildEqTableJS(ch.rZc.slice(5, 9));
  const eqAt = (idx) => efMul(eqHi[idx >> 5], eqLo[idx & 31]);

  const gp = [efOne()];
  for (let i = 1; i < 7; i++) gp.push(efMul(gp[i - 1], ch.gammaLu));
  const fpW = [efFromBase(TAG_ROM), gp[1], gp[2], gp[3], gp[4], gp[5], gp[6]];

  const elfRomActW = Array.from({length: 204}, () => Array.from({length: RATE}, efZero));
  const elfRomFpW = Array.from({length: 204}, () => Array.from({length: RATE}, efZero));
  for (let i = 0; i < MAX_ROM; i++) {
    const wi = eqAt(i);
    const bp = 2 + 7 * i;
    elfRomActW[Math.floor(bp / RATE)][bp % RATE] = wi;
    for (let k = 0; k < 7; k++) {
      const pos = bp + k;
      elfRomFpW[Math.floor(pos / RATE)][pos % RATE] = efMul(wi, fpW[k]);
    }
  }

  const nInitPerms = ELF_STREAM_PERMS - 203;
  const elfInitActW = Array.from({length: nInitPerms}, () => Array.from({length: RATE}, efZero));
  const elfInitAddrW = Array.from({length: nInitPerms}, () => Array.from({length: RATE}, efZero));
  const elfInitValW = Array.from({length: nInitPerms}, () => Array.from({length: RATE}, efZero));
  const elfInitLastW = Array.from({length: nInitPerms}, () => Array.from({length: RATE}, efZero));
  for (let k = 0; k < MAX_INIT; k++) {
    const wk = eqAt(32 + k);
    const wLast = k === 0 ? wk : efSub(wk, eqAt(32 + k - 1));
    const bp = 2 + MAX_ROM * 7 + 3 * k;
    const p0 = Math.floor(bp / RATE) - 203, l0 = bp % RATE;
    elfInitActW[p0][l0] = wk;
    elfInitLastW[p0][l0] = wLast;
    elfInitAddrW[Math.floor((bp + 1) / RATE) - 203][(bp + 1) % RATE] = wk;
    elfInitValW[Math.floor((bp + 2) / RATE) - 203][(bp + 2) % RATE] = wk;
  }

  const hdrBuf = [...innerHeaderElems(innerCfg), ...pubStmt.transcriptElems, ...ch.rt0In];
  const trHdrChunks = Array.from({length: 5}, () => new Array(RATE).fill(0n));
  hdrBuf.forEach((v, i) => { trHdrChunks[Math.floor(i / RATE)][i % RATE] = v; });

  const colBuf = [...ch.colEval.flat(), ...ch.nextEval.flat()];
  const trColChunks = Array.from({length: 19}, () => new Array(RATE).fill(0n));
  colBuf.forEach((v, i) => { trColChunks[Math.floor(i / RATE)][i % RATE] = v; });

  const afinBuf = ch.aFinalIn.flat();
  const trAfinChunks = Array.from({length: 9}, () => new Array(RATE).fill(0n));
  afinBuf.forEach((v, i) => { trAfinChunks[Math.floor(i / RATE)][i % RATE] = v; });

  const gkrSc = [];
  const gkrChild = [];
  for (let k = 1; k <= GKR4_LAYERS; k++) {
    const [scStart, nRounds, childA] = gkrLayerPerms(k);
    const rSlice = ch.gkrR.slice(k * k + 2, (k + 1) * (k + 1));
    for (let rd = 0; rd < nRounds; rd++) {
      const r = rSlice[rd];
      const r2 = efSq(r), r3 = efMul(r2, r), r4 = efMul(r3, r), r5 = efMul(r4, r);
      gkrSc.push({
        permA: scStart + 2 * rd,
        ri: r,
        c0W: efSub(efOne(), efAdd(r, r)),
        c2W: efSub(r2, r),
        c3W: efSub(r3, r),
        c4W: efSub(r4, r),
        c5W: efSub(r5, r),
      });
    }
    const s0 = ch.gkrR[k * k], s1 = ch.gkrR[k * k + 1];
    const om0 = efSub(efOne(), s0), om1 = efSub(efOne(), s1);
    gkrChild.push({
      layerK: k, permA: childA, eqGkr: inpub.eqGkrPub[k - 1], s0, s1,
      w: [efMul(om0, om1), efMul(s0, om1), efMul(om0, s1), efMul(s0, s1)],
    });
  }

  const zcSc = Array.from({length: RV32_LOG_ROWS}, (_, rd) => {
    const r = ch.rZc[rd];
    let pw = efSq(r);
    const cdW = [];
    for (let d = 0; d < 7; d++) { cdW.push(efSub(pw, r)); pw = efMul(pw, r); }
    return {permA: 103 + 3 * rd, ri: r, c0W: efSub(efOne(), efAdd(r, r)), cdW};
  });

  const makeDeg2 = (perm, r) => ({perm, ri: r, c0W: efSub(efOne(), efAdd(r, r)), c2W: efSub(efSq(r), r)});
  const shSc = ch.rSh.map((r, rd) => makeDeg2(150 + rd, r));
  const r0Sc = ch.alphas0.map((r, s) => makeDeg2(160 + s, r));
  const r1Sc = ch.alphas1.map((r, s) => makeDeg2(170 + s, r));
  const finSc = ch.alphasFin.map((r, s) => makeDeg2(184 + s, r));

  const powRows = [];
  for (let s = 0; s < RV32_K0_IN; s++) powRows.push({row: 30 * 256 + 134 + 8 * s, bits: innerCfg.foldPow[0], expectedAlpha: ch.alphas0[s]});
  powRows.push({row: 30 * 256 + 187, bits: innerCfg.queryPow[0], expectedAlpha: null});
  for (let s = 0; s < RV32_K1_IN; s++) powRows.push({row: 31 * 256 + 6 + 8 * s, bits: innerCfg.foldPow[1], expectedAlpha: ch.alphas1[s]});
  powRows.push({row: 31 * 256 + 116, bits: innerCfg.queryPow[1], expectedAlpha: null});

  const qidxRows = [];
  for (let m = 0; m < 10; m++) qidxRows.push({row: 30 * 256 + 188 + m, lane: 1 + m, qIdx: ch.q0Idx[m]});
  for (let m = 0; m < 11; m++) qidxRows.push({row: 30 * 256 + 203 + m, lane: m, qIdx: ch.q0Idx[10 + m]});
  for (let m = 0; m < 2; m++) qidxRows.push({row: 30 * 256 + 219 + m, lane: m, qIdx: ch.q0Idx[21 + m]});
  for (let m = 0; m < 10; m++) qidxRows.push({row: 31 * 256 + 117 + m, lane: 1 + m, qIdx: ch.q1Idx[m]});
  for (let m = 0; m < 6; m++) qidxRows.push({row: 31 * 256 + 133 + m, lane: m, qIdx: ch.q1Idx[10 + m]});

  const rotK6 = Array.from({length: RV32_K0_IN}, (_, s) => {
    const pairs = 1 << (RV32_K0_IN - 1 - s);
    const wInv = fInv(twoAdicGen(RV32_K0_IN - s));
    return Array.from({length: pairs}, (_, m) => fPow(wInv, bitrev(m, RV32_K0_IN - 1 - s)));
  });
  const rotK5 = Array.from({length: RV32_K1_IN}, (_, s) => {
    const pairs = 1 << (RV32_K1_IN - 1 - s);
    const wInv = fInv(twoAdicGen(RV32_K1_IN - s));
    return Array.from({length: pairs}, (_, m) => fPow(wInv, bitrev(m, RV32_K1_IN - 1 - s)));
  });

  const eta2 = efSq(ch.eta), eta3 = efMul(eta2, ch.eta), eta4 = efMul(eta3, ch.eta), eta5 = efMul(eta4, ch.eta);
  return {
    pubStmt, innerCfg, ch, inpub,
    pow3_13, gT0, g2T0, gT1, g2T1,
    elfRomActW, elfRomFpW, elfInitActW, elfInitAddrW, elfInitValW, elfInitLastW,
    trHdrChunks, trColChunks, trAfinChunks,
    gkrSc, gkrChild, zcSc, shSc, r0Sc, r1Sc, finSc,
    powRows, qidxRows,
    gamma0Sq: efSq(ch.gamma0), eta2, eta3, eta4, eta5,
    zcTermConst: efMul(ch.kappa, efMul(inpub.eqLuPub, inpub.leafVPub)),
    r0CombineAdd: efAdd(efMul(ch.gamma0, ch.oodY1), ch.sumS0),
    rotK6, rotK5,
  };
}

function foldK6Linear(vals, y, pre) {
  let cur = new Array(32);
  const halfA0 = e3ScaleEF(e3FromInnerEF(efScale(pre.ch.alphas0[0], INV_2)), y[0]);
  for (let m = 0; m < 32; m++) {
    const v0 = vals[2 * m], v1 = vals[2 * m + 1];
    const sumH = efScale(efAdd(v0, v1), INV_2);
    const diffRot = efScale(efSub(v0, v1), pre.rotK6[0][m]);
    const t = e3ScaleEF(halfA0, diffRot);
    cur[m] = [efAdd(t[0], sumH), t[1], t[2]];
  }
  for (let s = 1; s < RV32_K0_IN; s++) {
    const pairs = 1 << (RV32_K0_IN - 1 - s);
    const aHalf = efScale(pre.ch.alphas0[s], INV_2);
    const ys = y[s];
    const next = new Array(pairs);
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = e3ScaleF(e3Add(v0, v1), INV_2);
      const diffRot = e3ScaleF(e3Sub(v0, v1), pre.rotK6[s][m]);
      next[m] = e3Add(sumH, e3ScaleEF(e3MulConst(diffRot, aHalf), ys));
    }
    cur = next;
  }
  return cur[0];
}

function foldK5Linear(vals, y, pre) {
  let cur = vals.slice();
  for (let s = 0; s < RV32_K1_IN; s++) {
    const pairs = 1 << (RV32_K1_IN - 1 - s);
    const aHalf = efScale(pre.ch.alphas1[s], INV_2);
    const ys = y[s];
    const next = new Array(pairs);
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = e3ScaleF(e3Add(v0, v1), INV_2);
      const diffRot = e3ScaleF(e3Sub(v0, v1), pre.rotK5[s][m]);
      next[m] = e3Add(sumH, e3ScaleEF(e3MulConst(diffRot, aHalf), ys));
    }
    cur = next;
  }
  return cur[0];
}

class Acc {
  constructor(alpha) {
    this.sum = efZero();
    this.alpha = alpha;
    this.count = 0;
  }
  push(c) {
    this.sum = efAdd(efMul(this.sum, this.alpha), c);
    this.count++;
  }
  pushE3(e) {
    this.push(e[0]);
    this.push(e[1]);
    this.push(e[2]);
  }
}

export function evalPermSelectorsJS(eq5, eq7, r7, om7) {
  const sel = Array.from({length: 5}, efZero);
  let b015 = efZero();
  for (let b = 0; b < 16; b++) b015 = efAdd(b015, eq5[b]);
  const b1618 = efAdd(efAdd(eq5[16], eq5[17]), eq5[18]);
  const t0Half = efAdd(efAdd(efMul(b015, om7), b1618), efMul(eq5[19], om7));
  {
    const lo = Array.from({length: 5}, efZero);
    for (let k = 0; k < 19; k++) for (let r = 0; r < 5; r++) lo[r] = efAdd(lo[r], eq7[1 + 5 * k + r]);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efMul(t0Half, lo[r]));
  }
  const t1Half = efMul(b015, r7);
  {
    const lo = Array.from({length: 5}, efZero);
    for (let k = 0; k < 22; k++) for (let r = 0; r < 5; r++) lo[r] = efAdd(lo[r], eq7[2 + 5 * k + r]);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efMul(t1Half, lo[r]));
  }
  let b48 = efZero();
  for (const b of [20, 21, 22, 23, 24, 25, 27, 28, 29]) b48 = efAdd(b48, eq5[b]);
  {
    const lo0 = Array.from({length: 5}, efZero), lo1 = Array.from({length: 5}, efZero);
    for (let k = 0; k < 48; k++) {
      for (let r = 0; r < 5; r++) {
        const off = 1 + 5 * k + r;
        if (off < 128) lo0[r] = efAdd(lo0[r], eq7[off]);
        else lo1[r] = efAdd(lo1[r], eq7[off - 128]);
      }
    }
    const b48_0 = efMul(b48, om7), b48_1 = efMul(b48, r7);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efAdd(efMul(b48_0, lo0[r]), efMul(b48_1, lo1[r])));
  }
  {
    const b26_0 = efMul(eq5[26], om7);
    const lo = Array.from({length: 5}, efZero);
    for (let k = 0; k < 4; k++) for (let r = 0; r < 5; r++) lo[r] = efAdd(lo[r], eq7[1 + 5 * k + r]);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efMul(b26_0, lo[r]));
  }
  {
    const b30_0 = efMul(eq5[30], om7), b30_1 = efMul(eq5[30], r7);
    const lo0 = Array.from({length: 5}, efZero), lo1 = Array.from({length: 5}, efZero);
    for (let k = 0; k < 16; k++) for (let r = 0; r < 5; r++) lo0[r] = efAdd(lo0[r], eq7[1 + 5 * k + r]);
    for (let s = 0; s < 6; s++) for (let r = 0; r < 5; r++) lo1[r] = efAdd(lo1[r], eq7[1 + 8 * s + r]);
    for (const st7 of [49, 54, 70, 86]) for (let r = 0; r < 5; r++) lo1[r] = efAdd(lo1[r], eq7[st7 + r]);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efAdd(efMul(b30_0, lo0[r]), efMul(b30_1, lo1[r])));
  }
  {
    const b31_0 = efMul(eq5[31], om7), b31_1 = efMul(eq5[31], r7);
    const lo0 = Array.from({length: 5}, efZero), lo1 = Array.from({length: 5}, efZero);
    for (let s = 0; s < 5; s++) for (let r = 0; r < 5; r++) lo0[r] = efAdd(lo0[r], eq7[1 + 8 * s + r]);
    for (let k = 0; k < 15; k++) for (let r = 0; r < 5; r++) lo0[r] = efAdd(lo0[r], eq7[41 + 5 * k + r]);
    for (let r = 0; r < 5; r++) lo1[r] = efAdd(lo1[r], eq7[r]);
    for (let r = 0; r < 5; r++) sel[r] = efAdd(sel[r], efAdd(efMul(b31_0, lo0[r]), efMul(b31_1, lo1[r])));
  }
  return sel;
}

export function evalOuterAirPartsJS(cur, nxt, rRow, pre, alpha) {
  const eq5 = buildEqTableJS(rRow.slice(8, 13));
  const eq7 = buildEqTableJS(rRow.slice(0, 7));
  const r7 = rRow[7];
  const om7 = efSub(efOne(), r7);
  const selP = evalPermSelectorsJS(eq5, eq7, r7, om7);

  // ==================== Part P0a (64 constraints: Row 0, Row 1) + P0b (133 constraints: Row 2, Row 3, Row 4, shared)
  const acc0a = new Acc(alpha);
  const sMeCur = applyMeEF(cur.slice(0, T));
  const sMid = applyMeEF(cur.slice(C_SBOX_A, C_SBOX_A + T));
  const outMe = applyMeEF(cur.slice(C_SBOX_B, C_SBOX_B + T));

  for (let i = 0; i < T; i++) {
    acc0a.push(efMul(selP[0], efSub(cur[C_SBOX_A + i], sbox7EF(efAddBase(sMeCur[i], RC_INIT[0][i])))));
    acc0a.push(efMul(selP[0], efSub(cur[C_SBOX_B + i], sbox7EF(efAddBase(sMid[i], RC_INIT[1][i])))));
  }
  for (let i = 0; i < T; i++) {
    acc0a.push(efMul(selP[1], efSub(cur[C_SBOX_A + i], sbox7EF(efAddBase(cur[i], RC_INIT[2][i])))));
    acc0a.push(efMul(selP[1], efSub(cur[C_SBOX_B + i], sbox7EF(efAddBase(sMid[i], RC_INIT[3][i])))));
  }
  if (acc0a.count !== 64) throw new Error(`P0a count ${acc0a.count}`);

  const acc0b = new Acc(alpha);
  {
    let st = cur.slice(0, T);
    for (let r = 0; r < R_P; r++) {
      const y = cur[C_SBOX_A + r];
      acc0b.push(efMul(selP[2], efSub(y, sbox7EF(efAddBase(st[0], RC_INT[r])))));
      st[0] = y;
      st = applyMiEF(st);
    }
    for (let i = 0; i < T; i++) acc0b.push(efMul(selP[2], efSub(nxt[i], st[i])));
  }
  for (let i = 0; i < T; i++) {
    acc0b.push(efMul(selP[3], efSub(cur[C_SBOX_A + i], sbox7EF(efAddBase(cur[i], RC_FINAL[0][i])))));
    acc0b.push(efMul(selP[3], efSub(cur[C_SBOX_B + i], sbox7EF(efAddBase(sMid[i], RC_FINAL[1][i])))));
  }
  for (let i = 0; i < T; i++) {
    acc0b.push(efMul(selP[4], efSub(cur[C_SBOX_A + i], sbox7EF(efAddBase(cur[i], RC_FINAL[2][i])))));
    acc0b.push(efMul(selP[4], efSub(cur[C_SBOX_B + i], sbox7EF(efAddBase(sMid[i], RC_FINAL[3][i])))));
  }
  const selP013 = efAdd(efAdd(selP[0], selP[1]), selP[3]);
  for (let i = 0; i < T; i++) acc0b.push(efMul(selP013, efSub(nxt[i], outMe[i])));
  const selP0123 = efAdd(selP013, selP[2]);
  for (let j = 0; j < 15; j++) acc0b.push(efMul(selP0123, efSub(nxt[16 + j], cur[16 + j])));
  if (acc0b.count !== 133) throw new Error(`P0b count ${acc0b.count}`);

  // ==================== Part P1a (Tree 0, 58 constraints) + P1b (Tree 1 + acc_s0, 83 constraints)
  const acc1a = new Acc(alpha);
  const acc1 = acc1a;
  let b015 = efZero();
  for (let b = 0; b < 16; b++) b015 = efAdd(b015, eq5[b]);
  const b1618 = efAdd(efAdd(eq5[16], eq5[17]), eq5[18]);
  const b019 = efAdd(efAdd(b015, b1618), eq5[19]);
  const t0Half = efAdd(efAdd(efMul(b015, om7), b1618), efMul(eq5[19], om7));
  const t1Half = efMul(b015, r7);
  const deltaMe = Array.from({length: RATE}, (_, i) => efSub(nxt[i], outMe[i]));
  const deltaCur = Array.from({length: RATE}, (_, i) => efSub(nxt[i], cur[i]));

  // Tree 0 (58 constraints)
  {
    const selInit = efMul(t0Half, eq7[0]);
    const selCh = [selInit];
    for (let c = 1; c < 6; c++) selCh.push(efMul(t0Half, eq7[5 * c]));
    let selChRest = efZero();
    for (let c = 1; c < 6; c++) selChRest = efAdd(selChRest, selCh[c]);
    const selChAll = efAdd(selInit, selChRest);

    for (let k = 0; k < 5; k++) acc1.push(efMul(selInit, efSub(cur[25 + k], efSq(cur[24 + k]))));
    acc1.push(efMul(selInit, efSub(nxt[11], efFromBase(DOMAIN_LEAF))));
    acc1.push(efMul(selInit, efSub(nxt[12], efFromBase(BigInt(LEAF0_IN_ELEMS + SALT_IN_ELEMS)))));
    acc1.push(efMul(selInit, nxt[13]));
    acc1.push(efMul(selInit, nxt[14]));
    acc1.push(efMul(selInit, nxt[15]));
    for (let i = 11; i < T; i++) acc1.push(efMul(selChRest, efSub(nxt[i], outMe[i])));
    for (let k = 0; k < 6; k++) acc1.push(efMul(selChAll, efSub(nxt[24 + k], cur[24 + k])));

    const v64 = Array.from({length: LEAF0_IN_ELEMS}, efZero);
    for (let i = 0; i < RATE; i++) v64[i] = efMul(selCh[0], nxt[i]);
    for (let c = 1; c < 6; c++) {
      const base = c * RATE;
      for (let i = 0; i < RATE; i++) {
        if (base + i < LEAF0_IN_ELEMS) v64[base + i] = efMul(selCh[c], deltaMe[i]);
      }
    }
    const y6 = [cur[24], cur[25], cur[26], cur[27], cur[28], cur[29]];
    const foldContrib = foldK6Linear(v64, y6, pre);
    const lhsFold = e3Sub(e3ScaleEF(e3FromSlice(nxt, 16), selChAll), e3ScaleEF(e3FromSlice(cur, 16), selChRest));
    acc1.pushE3(e3Sub(lhsFold, foldContrib));

    const selM0 = efMul(t0Half, eq7[30]);
    let selMl = efZero(), gSel = efZero(), g2Sel = efZero(), p3Sel = efZero();
    for (let l = 1; l < MERKLE3_DEPTH; l++) {
      const sl = efMul(t0Half, eq7[30 + 5 * l]);
      selMl = efAdd(selMl, sl);
      gSel = efAdd(gSel, efScale(sl, pre.gT0[l]));
      g2Sel = efAdd(g2Sel, efScale(sl, pre.g2T0[l]));
      p3Sel = efAdd(p3Sel, efScale(sl, pre.pow3_13[l]));
    }
    const selMAll = efAdd(selM0, selMl);
    const trit = cur[C_TRIT];
    const tm1 = efSub(trit, efOne()), tm2 = efSub(trit, efFromBase(2n));
    acc1.push(efMul(selMAll, efMul(efMul(trit, tm1), tm2)));
    const isT0 = efScale(efMul(tm1, tm2), INV_2);
    const isT1 = efMul(trit, efNeg(tm2));
    const isT2 = efScale(efMul(trit, tm1), INV_2);
    for (let k = 0; k < 5; k++) {
      const hW = efAdd(efMul(selM0, outMe[k]), efMul(selMl, efAdd(outMe[k], cur[16 + k])));
      acc1.push(efMul(isT0, efSub(efMul(selMAll, nxt[k]), hW)));
      acc1.push(efMul(isT1, efSub(efMul(selMAll, nxt[5 + k]), hW)));
      acc1.push(efMul(isT2, efSub(efMul(selMAll, nxt[10 + k]), hW)));
      acc1.push(efMul(selMAll, efSub(nxt[16 + k], nxt[k])));
    }
    acc1.push(efMul(selMAll, efSub(nxt[15], efFromBase(DOMAIN_NODE_3))));
    acc1.push(efMul(selMAll, efSub(nxt[24], cur[24])));
    const fac0 = efAdd(efAdd(isT0, efScale(isT1, pre.gT0[0])), efScale(isT2, pre.g2T0[0]));
    acc1.push(efMul(selM0, efSub(nxt[25], fac0)));
    acc1.push(efMul(selM0, efSub(nxt[26], trit)));
    const facLW = efAdd(efAdd(efMul(isT0, selMl), efMul(isT1, gSel)), efMul(isT2, g2Sel));
    acc1.push(efSub(efMul(selMl, nxt[25]), efMul(cur[25], facLW)));
    acc1.push(efSub(efMul(selMl, efSub(nxt[26], cur[26])), efMul(p3Sel, trit)));
  }
  if (acc1a.count !== 51) throw new Error(`P1a count ${acc1a.count}`);

  // Tree 0 Root (7) + Tree 1 Leaf/Afin/Fold (34) = 41 constraints -> P1b
  const acc1b = new Acc(alpha);
  // Tree 1 Merkle+Root (37) + Global acc_s0 (12) + ELF Fixed (111) = 160 constraints -> P2a
  const acc2a = new Acc(alpha);
  {
    const acc1 = acc1b;
    const selRoot = efMul(t0Half, eq7[95]);
    for (let k = 0; k < 5; k++) acc1.push(efMul(selRoot, efSub(efAdd(outMe[k], cur[16 + k]), efFromBase(pre.ch.rt0In[k]))));
    let q0PubW = efZero();
    for (let b = 0; b < 16; b++) q0PubW = efAdd(q0PubW, efScale(efMul(eq5[b], om7), BigInt(pre.ch.q0Idx[RV32_Q0 - 1 - b])));
    for (let b = 16; b < 19; b++) {
      const j0 = RV32_Q0 - 1 - (16 + 2 * (b - 16));
      q0PubW = efAdd(q0PubW, efScale(efMul(eq5[b], om7), BigInt(pre.ch.q0Idx[j0])));
      q0PubW = efAdd(q0PubW, efScale(efMul(eq5[b], r7), BigInt(pre.ch.q0Idx[j0 - 1])));
    }
    q0PubW = efAdd(q0PubW, efScale(efMul(eq5[19], om7), BigInt(pre.ch.q0Idx[0])));
    acc1.push(efSub(efMul(selRoot, cur[26]), efMul(eq7[95], q0PubW)));
    acc1.push(efMul(selRoot, efSub(cur[25], cur[24])));
  }
  {
    const acc1 = acc1b;
    const selAfin = efMul(t1Half, eq7[0]);
    const selInit = efMul(t1Half, eq7[1]);
    const selCh = [selInit];
    for (let c = 1; c < 9; c++) selCh.push(efMul(t1Half, eq7[1 + 5 * c]));
    let selChRest = efZero();
    for (let c = 1; c < 9; c++) selChRest = efAdd(selChRest, selCh[c]);
    const selChAll = efAdd(selInit, selChRest);

    const [u1, u2, u3, u4, u8, u12, u16, y5] = cur.slice(32, 40);
    acc1.push(efMul(selAfin, efSub(cur[25], efSq(cur[24]))));
    acc1.push(efMul(selAfin, efSub(cur[26], efSq(cur[25]))));
    acc1.push(efMul(selAfin, efSub(cur[27], efSq(cur[26]))));
    acc1.push(efMul(selAfin, efSub(cur[28], efSq(cur[27]))));
    acc1.push(efMul(selAfin, efSub(y5, efSq(cur[28]))));
    acc1.push(efMul(selAfin, efSub(efMul(u1, y5), efOne())));
    acc1.push(efMul(selAfin, efSub(u2, efSq(u1))));
    acc1.push(efMul(selAfin, efSub(u3, efMul(u2, u1))));
    acc1.push(efMul(selAfin, efSub(u4, efSq(u2))));
    acc1.push(efMul(selAfin, efSub(u8, efSq(u4))));
    acc1.push(efMul(selAfin, efSub(u12, efMul(u8, u4))));
    acc1.push(efMul(selAfin, efSub(u16, efSq(u8))));

    const blk4 = Array.from({length: 8}, (_, m) => e3Add(
      e3Add(e3FromInnerEF(pre.ch.aFinalIn[4 * m]), e3ScaleEF(e3FromInnerEF(pre.ch.aFinalIn[4 * m + 1]), u1)),
      e3Add(e3ScaleEF(e3FromInnerEF(pre.ch.aFinalIn[4 * m + 2]), u2), e3ScaleEF(e3FromInnerEF(pre.ch.aFinalIn[4 * m + 3]), u3)),
    ));
    const bLo = e3Add(e3Add(blk4[0], e3ScaleEF(blk4[1], u4)), e3Add(e3ScaleEF(blk4[2], u8), e3ScaleEF(blk4[3], u12)));
    const bHi = e3Add(e3Add(blk4[4], e3ScaleEF(blk4[5], u4)), e3Add(e3ScaleEF(blk4[6], u8), e3ScaleEF(blk4[7], u12)));
    const afinU = e3Add(bLo, e3ScaleEF(bHi, u16));
    acc1.pushE3(e3ScaleEF(e3Add(e3FromSlice(nxt, 16), afinU), selAfin));

    acc1.push(efMul(selInit, efSub(nxt[11], efFromBase(DOMAIN_LEAF))));
    acc1.push(efMul(selInit, efSub(nxt[12], efFromBase(BigInt(LEAF1_IN_ELEMS * 3 + SALT_IN_ELEMS)))));
    acc1.push(efMul(selInit, nxt[13]));
    acc1.push(efMul(selInit, nxt[14]));
    acc1.push(efMul(selInit, nxt[15]));
    for (let i = 11; i < T; i++) acc1.push(efMul(selChRest, efSub(nxt[i], outMe[i])));
    acc1.push(efMul(selCh[8], deltaMe[10]));
    const selYKeep = efAdd(selAfin, selChAll);
    for (let k = 0; k < 5; k++) acc1.push(efMul(selYKeep, efSub(nxt[24 + k], cur[24 + k])));

    const v32 = Array.from({length: LEAF1_IN_ELEMS}, e3Zero);
    for (let i = 0; i < RATE; i++) v32[Math.floor(i / 3)][i % 3] = efMul(selCh[0], nxt[i]);
    for (let c = 1; c < 9; c++) {
      const base = c * RATE;
      for (let i = 0; i < RATE; i++) {
        const pos = base + i;
        if (pos < LEAF1_IN_ELEMS * 3) v32[Math.floor(pos / 3)][pos % 3] = efMul(selCh[c], deltaMe[i]);
      }
    }
    const y5Arr = [cur[24], cur[25], cur[26], cur[27], cur[28]];
    const foldContrib = foldK5Linear(v32, y5Arr, pre);
    const lhsFold = e3ScaleEF(e3Sub(e3FromSlice(nxt, 16), e3FromSlice(cur, 16)), selChAll);
    acc1.pushE3(e3Sub(lhsFold, foldContrib));
  }
  if (acc1b.count !== 41) throw new Error(`P1b count ${acc1b.count}`);
  {
    const acc1 = acc2a;
    const selM0 = efMul(t1Half, eq7[46]);
    acc1.pushE3(e3ScaleEF(e3FromSlice(cur, 16), selM0));

    let selMl = efZero(), gSel = efZero(), g2Sel = efZero(), p3Sel = efZero();
    for (let l = 1; l < MERKLE3_DEPTH; l++) {
      const sl = efMul(t1Half, eq7[46 + 5 * l]);
      selMl = efAdd(selMl, sl);
      gSel = efAdd(gSel, efScale(sl, pre.gT1[l]));
      g2Sel = efAdd(g2Sel, efScale(sl, pre.g2T1[l]));
      p3Sel = efAdd(p3Sel, efScale(sl, pre.pow3_13[l]));
    }
    const selMAll = efAdd(selM0, selMl);
    const trit = cur[C_TRIT];
    const tm1 = efSub(trit, efOne()), tm2 = efSub(trit, efFromBase(2n));
    acc1.push(efMul(selMAll, efMul(efMul(trit, tm1), tm2)));
    const isT0 = efScale(efMul(tm1, tm2), INV_2);
    const isT1 = efMul(trit, efNeg(tm2));
    const isT2 = efScale(efMul(trit, tm1), INV_2);
    for (let k = 0; k < 5; k++) {
      const hW = efAdd(efMul(selM0, outMe[k]), efMul(selMl, efAdd(outMe[k], cur[16 + k])));
      acc1.push(efMul(isT0, efSub(efMul(selMAll, nxt[k]), hW)));
      acc1.push(efMul(isT1, efSub(efMul(selMAll, nxt[5 + k]), hW)));
      acc1.push(efMul(isT2, efSub(efMul(selMAll, nxt[10 + k]), hW)));
      acc1.push(efMul(selMAll, efSub(nxt[16 + k], nxt[k])));
    }
    acc1.push(efMul(selMAll, efSub(nxt[15], efFromBase(DOMAIN_NODE_3))));
    acc1.push(efMul(selMAll, efSub(nxt[24], cur[24])));
    const fac0 = efAdd(efAdd(isT0, efScale(isT1, pre.gT1[0])), efScale(isT2, pre.g2T1[0]));
    acc1.push(efMul(selM0, efSub(nxt[25], fac0)));
    acc1.push(efMul(selM0, efSub(nxt[26], trit)));
    const facLW = efAdd(efAdd(efMul(isT0, selMl), efMul(isT1, gSel)), efMul(isT2, g2Sel));
    acc1.push(efSub(efMul(selMl, nxt[25]), efMul(cur[25], facLW)));
    acc1.push(efSub(efMul(selMl, efSub(nxt[26], cur[26])), efMul(p3Sel, trit)));

    const selRoot = efMul(t1Half, eq7[111]);
    for (let k = 0; k < 5; k++) acc1.push(efMul(selRoot, efSub(efAdd(outMe[k], cur[16 + k]), efFromBase(pre.ch.rt1In[k]))));
    let q1PubW = efZero();
    for (let j = 0; j < RV32_Q1; j++) q1PubW = efAdd(q1PubW, efScale(efMul(eq5[j], r7), BigInt(pre.ch.q1Idx[j])));
    acc1.push(efSub(efMul(selRoot, cur[26]), efMul(eq7[111], q1PubW)));
    acc1.push(efMul(selRoot, efSub(cur[25], cur[24])));
  }

  const eq8At = (off) => (off < 128 ? efMul(om7, eq7[off]) : efMul(r7, eq7[off - 128]));

  // Global acc_s0 chain (12 constraints) -> appended to P2a
  {
    const selStart = efMul(efMul(eq5[0], om7), eq7[0]);
    const selT0Upd = efMul(t0Half, eq7[30]);
    const selT0End = efMul(efMul(eq5[19], om7), eq7[95]);
    const selBlk19Last = efMul(efMul(eq5[19], r7), eq7[127]);
    const selKeep = efSub(efSub(b019, selT0Upd), selBlk19Last);
    const curS0 = e3FromSlice(cur, 21), nxtS0 = e3FromSlice(nxt, 21);
    acc2a.pushE3(e3ScaleEF(curS0, selStart));
    acc2a.pushE3(e3ScaleEF(e3Sub(nxtS0, curS0), selKeep));
    acc2a.pushE3(e3ScaleEF(e3Sub(nxtS0, e3Add(e3MulConst(curS0, pre.ch.gamma0), e3FromSlice(cur, 16))), selT0Upd));
    acc2a.pushE3(e3ScaleEF(e3Sub(e3MulConst(curS0, pre.gamma0Sq), e3FromInnerEF(pre.ch.sumS0)), selT0End));
  }

  // ELF Region Fixed (111 constraints -> P2a), ROM (12 -> P2b), INIT (12 -> P2c)
  const acc2b = new Acc(alpha);
  const acc2c = new Acc(alpha);
  {
    const acc2 = acc2a;
    let b2025 = efZero();
    for (let b = 20; b < 26; b++) b2025 = efAdd(b2025, eq5[b]);
    const bElf = efAdd(b2025, eq5[26]);

    const selP0 = efMul(efMul(eq5[20], om7), eq7[0]);
    for (let i = 0; i < 28; i++) acc2.push(efMul(selP0, cur[i]));
    acc2.push(efMul(selP0, efSub(nxt[0], efFromBase(DOMAIN_ELF_PROG))));
    acc2.push(efMul(selP0, efSub(nxt[1], efFromBase(BigInt(pre.pubStmt.pcInit)))));

    const selAbsCur = efMul(efMul(bElf, om7), eq7[0]);
    let loAbsMe47 = efZero();
    for (let k = 1; k < 48; k++) loAbsMe47 = efAdd(loAbsMe47, eq8At(5 * k));
    const loAbsMe3 = efAdd(efAdd(eq8At(5), eq8At(10)), eq8At(15));
    const selAbsMe = efAdd(efMul(b2025, loAbsMe47), efMul(eq5[26], loAbsMe3));
    for (let i = 11; i < T; i++) {
      acc2.push(efMul(selAbsCur, efSub(nxt[i], cur[i])));
      acc2.push(efMul(selAbsMe, efSub(nxt[i], outMe[i])));
    }

    const selBlkExit = efMul(b2025, eq8At(240));
    let loIdle = efZero();
    for (let off = 241; off < 256; off++) loIdle = efAdd(loIdle, eq8At(off));
    const selBlkIdle = efMul(b2025, loIdle);
    for (let i = 0; i < T; i++) {
      acc2.push(efMul(selBlkExit, efSub(nxt[i], outMe[i])));
      acc2.push(efMul(selBlkIdle, efSub(nxt[i], cur[i])));
    }
    const selCopyCarries = efAdd(selBlkExit, selBlkIdle);
    for (let j = 0; j < 12; j++) acc2.push(efMul(selCopyCarries, efSub(nxt[16 + j], cur[16 + j])));

    const selP291Abs = efMul(efMul(eq5[26], om7), eq7[15]);
    for (let l = 1; l < RATE; l++) acc2.push(efMul(selP291Abs, efSub(nxt[l], outMe[l])));

    const selP291Exit = efMul(efMul(eq5[26], om7), eq7[20]);
    for (let k = 0; k < 5; k++) acc2.push(efMul(selP291Exit, efSub(outMe[k], efFromBase(pre.pubStmt.progHashGl16[k]))));
    for (let m = 0; m < 4; m++) {
      acc2.pushE3(e3ScaleEF(e3Sub(e3FromSlice(cur, 16 + 3 * m), e3FromInnerEF(pre.ch.pubElf[2 + m])), selP291Exit));
    }
    if (acc2a.count !== 160) throw new Error(`P2a count ${acc2a.count}`);

    // ELF ROM (12 constraints -> P2b)
    let selRomUpd = efZero(), romActD = e3Zero(), romFpD = e3Zero();
    for (let p = 0; p < 203; p++) {
      const blk = BLK_ELF_START + Math.floor(p / ELF_PERMS_PER_BLK);
      const k = p % ELF_PERMS_PER_BLK;
      const sp = efMul(eq5[blk], eq8At(5 * k));
      selRomUpd = efAdd(selRomUpd, sp);
      const d = k === 0 ? deltaCur : deltaMe;
      for (let l = 0; l < RATE; l++) {
        const dl = efMul(sp, d[l]);
        const wa = pre.elfRomActW[p][l];
        if (wa[0] || wa[1] || wa[2]) romActD = e3Add(romActD, e3ScaleEF(e3FromInnerEF(wa), dl));
        const wf = pre.elfRomFpW[p][l];
        if (wf[0] || wf[1] || wf[2]) romFpD = e3Add(romFpD, e3ScaleEF(e3FromInnerEF(wf), dl));
      }
    }
    acc2b.pushE3(e3Sub(e3ScaleEF(e3Sub(e3FromSlice(nxt, 16), e3FromSlice(cur, 16)), selRomUpd), romActD));
    acc2b.pushE3(e3Sub(e3ScaleEF(e3Sub(e3FromSlice(nxt, 19), e3FromSlice(cur, 19)), selRomUpd), romFpD));

    const selP203 = efMul(efMul(eq5[24], om7), eq7[55]);
    let r203Act = e3Zero(), r203Fp = e3Zero();
    for (let l = 0; l < RATE; l++) {
      const dl = efMul(selP203, deltaMe[l]);
      const wa = pre.elfRomActW[203][l];
      if (wa[0] || wa[1] || wa[2]) r203Act = e3Add(r203Act, e3ScaleEF(e3FromInnerEF(wa), dl));
      const wf = pre.elfRomFpW[203][l];
      if (wf[0] || wf[1] || wf[2]) r203Fp = e3Add(r203Fp, e3ScaleEF(e3FromInnerEF(wf), dl));
    }
    acc2b.pushE3(e3Add(e3ScaleEF(e3Sub(e3FromSlice(cur, 16), e3FromInnerEF(pre.ch.pubElf[0])), selP203), r203Act));
    acc2b.pushE3(e3Add(e3ScaleEF(e3Sub(e3FromSlice(cur, 19), e3FromInnerEF(pre.ch.pubElf[1])), selP203), r203Fp));
    if (acc2b.count !== 12) throw new Error(`P2b count ${acc2b.count}`);

    // ELF INIT (12 constraints -> P2c)
    let selInitUpd = efZero();
    const initD = [e3Zero(), e3Zero(), e3Zero(), e3Zero()];
    for (let p = 203; p < ELF_STREAM_PERMS; p++) {
      const blk = BLK_ELF_START + Math.floor(p / ELF_PERMS_PER_BLK);
      const k = p % ELF_PERMS_PER_BLK;
      const sp = efMul(eq5[blk], eq8At(5 * k));
      if (p > 203) selInitUpd = efAdd(selInitUpd, sp);
      const d = k === 0 ? deltaCur : deltaMe;
      const q = p - 203;
      for (let l = 0; l < RATE; l++) {
        const dl = efMul(sp, d[l]);
        const w0 = pre.elfInitActW[q][l];
        if (w0[0] || w0[1] || w0[2]) initD[0] = e3Add(initD[0], e3ScaleEF(e3FromInnerEF(w0), dl));
        const w1 = pre.elfInitAddrW[q][l];
        if (w1[0] || w1[1] || w1[2]) initD[1] = e3Add(initD[1], e3ScaleEF(e3FromInnerEF(w1), dl));
        const w2 = pre.elfInitValW[q][l];
        if (w2[0] || w2[1] || w2[2]) initD[2] = e3Add(initD[2], e3ScaleEF(e3FromInnerEF(w2), dl));
        const w3 = pre.elfInitLastW[q][l];
        if (w3[0] || w3[1] || w3[2]) initD[3] = e3Add(initD[3], e3ScaleEF(e3FromInnerEF(w3), dl));
      }
    }
    const selInitAll = efAdd(selP203, selInitUpd);
    for (let m = 0; m < 4; m++) {
      const lhs = e3Sub(
        e3ScaleEF(e3FromSlice(nxt, 16 + 3 * m), selInitAll),
        e3ScaleEF(e3FromSlice(cur, 16 + 3 * m), selInitUpd),
      );
      acc2c.pushE3(e3Sub(lhs, initD[m]));
    }
    if (acc2c.count !== 12) throw new Error(`P2c count ${acc2c.count}`);
  }

  // ==================== Part P3 (split cleanly into P3a=192 and P3b=105!)
  const eqRow = (row) => efMul(eq5[row >> 8], eq8At(row & 255));
  const eqAbs = (p) => eqRow(trPermStart(p) - 1);
  const eqExit = (p) => eqRow(trPermStart(p) + 4);
  const deltaFor = (p) => (trAbsUsesCur(p) ? deltaCur : deltaMe);

  // ---- Part P3 (9 natural contiguous sections: 57, 49, 12, 22, 9, 43 | 51, 21, 33 = 297 constraints)
  const p3Accs = Array.from({length: 9}, () => new Acc(alpha));
  let acc3a = p3Accs[0];
  const curClaim = e3FromSlice(cur, 16), curLam = e3FromSlice(cur, 19);
  const nxtClaim = e3FromSlice(nxt, 16), nxtLam = e3FromSlice(nxt, 19);
  {
    // 1. Capacity Preservation & Copy Rows (57 constraints)
    let selCapCur = efZero(), selCapMe = efZero();
    for (let p = 0; p < TR_TOTAL_PERMS; p++) {
      if (p === 168 || p === 169 || p === 190) continue;
      const sa = eqAbs(p);
      if (trAbsUsesCur(p)) selCapCur = efAdd(selCapCur, sa);
      else selCapMe = efAdd(selCapMe, sa);
    }
    for (let i = 11; i < T; i++) {
      acc3a.push(efMul(selCapCur, efSub(nxt[i], cur[i])));
      acc3a.push(efMul(selCapMe, efSub(nxt[i], outMe[i])));
    }

    let selExitCopy = efZero(), selExitC31 = efZero(), selExitC19 = efZero();
    for (let p = 0; p < TR_TOTAL_PERMS; p++) {
      if (trExitCopiesMe(p)) {
        const se = eqExit(p);
        selExitCopy = efAdd(selExitCopy, se);
        if (p === 47 || p === 95 || p === 143) selExitC31 = efAdd(selExitC31, se);
        else if (p !== 189 && p !== 190) selExitC19 = efAdd(selExitC19, se);
      }
    }
    for (let i = 0; i < T; i++) acc3a.push(efMul(selExitCopy, efSub(nxt[i], outMe[i])));

    let selCopySt16 = efZero(), selCopyC19 = efZero(), selCopyC31 = efZero();
    for (const blk of [27, 28, 29]) {
      for (let off = 241; off < 256; off++) {
        const s = eqRow(blk * 256 + off);
        selCopySt16 = efAdd(selCopySt16, s);
        selCopyC31 = efAdd(selCopyC31, s);
      }
    }
    for (let off = 81; off < 128; off++) {
      const s = eqRow(30 * 256 + off);
      selCopySt16 = efAdd(selCopySt16, s); selCopyC19 = efAdd(selCopyC19, s);
    }
    for (let si = 0; si < RV32_K0_IN; si++) {
      const sum = efAdd(eqRow(30 * 256 + 134 + 8 * si), eqRow(30 * 256 + 135 + 8 * si));
      selCopySt16 = efAdd(selCopySt16, sum); selCopyC19 = efAdd(selCopyC19, sum);
    }
    for (let off = 187; off <= 197; off++) { const s = eqRow(30 * 256 + off); selCopySt16 = efAdd(selCopySt16, s); selCopyC19 = efAdd(selCopyC19, s); }
    for (let off = 203; off <= 213; off++) { const s = eqRow(30 * 256 + off); selCopySt16 = efAdd(selCopySt16, s); selCopyC19 = efAdd(selCopyC19, s); }
    for (let off = 219; off <= 255; off++) { const s = eqRow(30 * 256 + off); selCopySt16 = efAdd(selCopySt16, s); selCopyC19 = efAdd(selCopyC19, s); }
    for (let si = 0; si < RV32_K1_IN; si++) {
      const sum = efAdd(eqRow(31 * 256 + 6 + 8 * si), eqRow(31 * 256 + 7 + 8 * si));
      selCopySt16 = efAdd(selCopySt16, sum); selCopyC19 = efAdd(selCopyC19, sum);
    }
    for (let off = 116; off <= 127; off++) selCopySt16 = efAdd(selCopySt16, eqRow(31 * 256 + off));
    for (let off = 133; off <= 137; off++) selCopySt16 = efAdd(selCopySt16, eqRow(31 * 256 + off));

    for (let i = 0; i < T; i++) acc3a.push(efMul(selCopySt16, efSub(nxt[i], cur[i])));
    const selCarry1619 = efAdd(efAdd(selExitC31, selExitC19), efAdd(selCopyC31, selCopyC19));
    const selCarry1931 = efAdd(selExitC31, selCopyC31);
    for (let j = 0; j < 3; j++) acc3a.push(efMul(selCarry1619, efSub(nxt[16 + j], cur[16 + j])));
    for (let j = 3; j < 15; j++) acc3a.push(efMul(selCarry1931, efSub(nxt[16 + j], cur[16 + j])));
    if (p3Accs[0].count !== 57) throw new Error(`P3[0] count ${p3Accs[0].count}`);
    acc3a = p3Accs[1];

    // 2. Init (Perm 0) & Batched Public Absorbs (49 constraints)
    const selP0 = eqAbs(0);
    for (let i = 0; i < T; i++) acc3a.push(efMul(selP0, cur[i]));
    for (let i = 0; i < 4; i++) acc3a.push(efMul(selP0, efSub(nxt[i], efFromBase(DOMAIN_FS_IN[i]))));
    for (let i = 4; i < RATE; i++) acc3a.push(efMul(selP0, nxt[i]));

    const pubCurS = Array.from({length: RATE}, efZero), pubCurV = Array.from({length: RATE}, efZero);
    const pubMeS = Array.from({length: RATE}, efZero), pubMeV = Array.from({length: RATE}, efZero);
    const addPub = (p, l, val) => {
      const sp = eqAbs(p);
      if (trAbsUsesCur(p)) {
        pubCurS[l] = efAdd(pubCurS[l], sp);
        pubCurV[l] = efAdd(pubCurV[l], efScale(sp, val));
      } else {
        pubMeS[l] = efAdd(pubMeS[l], sp);
        pubMeV[l] = efAdd(pubMeV[l], efScale(sp, val));
      }
    };
    for (let k = 0; k < 5; k++) for (let l = 0; l < RATE; l++) addPub(1 + k, l, pre.trHdrChunks[k][l]);
    for (let k = 0; k < 18; k++) for (let l = 0; l < RATE; l++) addPub(130 + k, l, pre.trColChunks[k][l]);
    for (let l = 0; l < 6; l++) addPub(148, l, pre.trColChunks[18][l]);
    for (let l = 0; l < 5; l++) addPub(166, l, pre.ch.rt1In[l]);
    for (let l = 5; l < RATE; l++) addPub(166, l, 0n);
    for (let l = 0; l < 3; l++) addPub(167, l, pre.ch.oodY1[l]);
    addPub(167, 3, TAG_POW);
    for (let l = 5; l < RATE; l++) addPub(167, l, 0n);
    for (let p = 160; p <= 165; p++) { addPub(p, 6, TAG_POW); for (let l = 8; l < RATE; l++) addPub(p, l, 0n); }
    for (let p = 170; p <= 174; p++) { addPub(p, 6, TAG_POW); for (let l = 8; l < RATE; l++) addPub(p, l, 0n); }
    for (let k = 0; k < 8; k++) for (let l = 0; l < RATE; l++) addPub(175 + k, l, pre.trAfinChunks[k][l]);
    for (let l = 0; l < 8; l++) addPub(183, l, pre.trAfinChunks[8][l]);
    for (let l = 1; l < RATE; l++) addPub(7, l, 0n);
    for (const m of pre.gkrSc) for (let l = 4; l < RATE; l++) addPub(m.permA + 1, l, 0n);
    for (const m of pre.gkrChild) for (let l = 2; l < RATE; l++) addPub(m.permA + 2, l, 0n);
    for (let l = 3; l < RATE; l++) addPub(98, l, 0n);
    for (let p = 99; p <= 102; p++) for (let l = 0; l < RATE; l++) addPub(p, l, 0n);
    for (const m of pre.zcSc) for (let l = 2; l < RATE; l++) addPub(m.permA + 2, l, 0n);
    for (let l = 1; l < RATE; l++) addPub(149, l, 0n);
    for (let p = 150; p <= 159; p++) for (let l = 6; l < RATE; l++) addPub(p, l, 0n);
    for (let l = 3; l < RATE; l++) addPub(184, l, 0n);
    for (let p = 185; p <= 188; p++) for (let l = 6; l < RATE; l++) addPub(p, l, 0n);
    addPub(189, 0, TAG_POW);
    for (let l = 2; l < RATE; l++) addPub(189, l, 0n);

    for (let l = 0; l < RATE; l++) {
      acc3a.push(efSub(efMul(pubCurS[l], deltaCur[l]), pubCurV[l]));
      acc3a.push(efSub(efMul(pubMeS[l], deltaMe[l]), pubMeV[l]));
    }
    if (p3Accs[1].count !== 49) throw new Error(`P3[1] count ${p3Accs[1].count}`);
    acc3a = p3Accs[2];

    // 3. Batched Public Squeeze Bindings (12 constraints)
    const sqS = Array.from({length: 9}, efZero), sqV = Array.from({length: 9}, efZero);
    const addSqEF = (p, ls, expected) => {
      const se = eqExit(p);
      for (let j = 0; j < 3; j++) {
        sqS[ls + j] = efAdd(sqS[ls + j], se);
        sqV[ls + j] = efAdd(sqV[ls + j], efScale(se, expected[j]));
      }
    };
    addSqEF(5, 0, pre.ch.gammaLu);
    addSqEF(5, 3, pre.ch.betaLu);
    addSqEF(7, 0, pre.ch.gkrR[0]);
    for (const m of pre.gkrSc) addSqEF(m.permA + 1, 0, m.ri);
    for (const m of pre.gkrChild) { addSqEF(m.permA + 2, 0, m.s0); addSqEF(m.permA + 2, 3, m.s1); }
    addSqEF(98, 0, pre.ch.alphaAir);
    addSqEF(101, 3, pre.ch.lambdaLu);
    addSqEF(101, 6, pre.ch.kappa);
    addSqEF(102, 0, pre.ch.rhoZc);
    for (const m of pre.zcSc) addSqEF(m.permA + 2, 0, m.ri);
    addSqEF(149, 0, pre.ch.betaSh);
    addSqEF(149, 3, pre.ch.rhoSh);
    for (const m of pre.shSc) addSqEF(m.perm, 0, m.ri);
    addSqEF(159, 0, pre.ch.gammaCol);
    addSqEF(159, 3, pre.ch.eta);
    addSqEF(166, 0, pre.ch.oodZ1);
    for (const m of pre.finSc) addSqEF(m.perm, 0, m.ri);
    for (let l = 0; l < 9; l++) acc3a.push(efSub(efMul(sqS[l], outMe[l]), sqV[l]));
    acc3a.pushE3(e3ScaleEF(e3Sub(e3FromSlice(cur, 2), e3FromInnerEF(pre.ch.gamma0)), eqRow(30 * 256 + 220)));
    if (p3Accs[2].count !== 12) throw new Error(`P3[2] count ${p3Accs[2].count}`);
    acc3a = p3Accs[3];

    // 4. GKR Layer 0 (22 constraints)
    const selL0A = eqAbs(6);
    {
      const pl0 = e3FromSlice(deltaMe, 0);
      const ql0 = e3FromSlice(deltaMe, 3);
      const pr0 = e3FromSlice(deltaMe, 6);
      const qr0 = [deltaMe[9], deltaMe[10], nxt[28]];
      const invDen0 = e3FromSlice(cur, 16);
      const s00 = pre.ch.gkrR[0], omS0 = efSub(efOne(), s00);
      acc3a.pushE3(e3ScaleEF(e3Add(e3Mul(pl0, qr0), e3Mul(pr0, ql0)), selL0A));
      acc3a.pushE3(e3ScaleEF(e3Sub(e3Mul(e3Mul(ql0, qr0), invDen0), e3One()), selL0A));
      const pC0 = e3Add(e3MulConst(pl0, omS0), e3MulConst(pr0, s00));
      const qC0 = e3Add(e3MulConst(ql0, omS0), e3MulConst(qr0, s00));
      acc3a.pushE3(e3ScaleEF(e3Sub(e3FromSlice(nxt, 16), pC0), selL0A));
      acc3a.pushE3(e3ScaleEF(e3Sub(e3FromSlice(nxt, 19), qC0), selL0A));
    }
    const selL0B = eqAbs(7);
    acc3a.push(efMul(selL0B, efSub(deltaMe[0], cur[28])));
    for (let j = 0; j < 6; j++) acc3a.push(efMul(selL0B, efSub(nxt[16 + j], cur[16 + j])));
    const selL0Exit = eqExit(7);
    const lam1 = e3FromSlice(outMe, 3);
    const cl1 = e3Add(curClaim, e3Mul(lam1, curLam));
    acc3a.pushE3(e3ScaleEF(e3Sub(nxtLam, lam1), selL0Exit));
    if (p3Accs[3].count !== 22) throw new Error(`P3[3] count ${p3Accs[3].count}`);
    acc3a = p3Accs[4];

    // 5. GKR Layers 1..=6 (52 constraints)
    let selGkrScLamKeep = efZero(), gkrScLhs = e3Zero(), gkrScRhs = e3Zero();
    pre.gkrSc.forEach((m, idx) => {
      const pa = m.permA, pb = pa + 1;
      const sa = eqAbs(pa), sb = eqAbs(pb);
      const da = deltaFor(pa);
      const c0 = e3FromSlice(da, 0), c2 = e3FromSlice(da, 3), c3 = e3FromSlice(da, 6);
      const c4Lo = [da[9], da[10], efZero()];
      const isLayerFirst = idx === 0 || idx === 1 || idx === 4 || idx === 9 || idx === 16 || idx === 25;
      let cin;
      if (idx === 0) cin = cl1;
      else if (isLayerFirst) cin = e3Add(curClaim, e3Mul(e3FromSlice(outMe, 6), curLam));
      else { selGkrScLamKeep = efAdd(selGkrScLamKeep, sa); cin = curClaim; }
      const updA = e3Add(
        e3Add(e3MulConst(cin, m.ri), e3MulConst(c0, m.c0W)),
        e3Add(e3Add(e3MulConst(c2, m.c2W), e3MulConst(c3, m.c3W)), e3MulConst(c4Lo, m.c4W)),
      );
      gkrScLhs = e3Add(gkrScLhs, e3ScaleEF(nxtClaim, sa));
      gkrScRhs = e3Add(gkrScRhs, e3ScaleEF(updA, sa));

      const db = deltaFor(pb);
      const c4Hi = [efZero(), efZero(), db[0]];
      const c5 = e3FromSlice(db, 1);
      const updB = e3Add(curClaim, e3Add(e3MulConst(c4Hi, m.c4W), e3MulConst(c5, m.c5W)));
      gkrScLhs = e3Add(gkrScLhs, e3ScaleEF(nxtClaim, sb));
      gkrScRhs = e3Add(gkrScRhs, e3ScaleEF(updB, sb));
      selGkrScLamKeep = efAdd(selGkrScLamKeep, sb);
    });
    acc3a.pushE3(e3Sub(gkrScLhs, gkrScRhs));
    acc3a.pushE3(e3ScaleEF(e3Sub(nxtLam, curLam), selGkrScLamKeep));

    let selCExit15 = efZero();
    for (let k = 1; k < 6; k++) selCExit15 = efAdd(selCExit15, eqExit(pre.gkrChild[k - 1].permA + 2));
    acc3a.pushE3(e3ScaleEF(e3Sub(nxtLam, e3FromSlice(outMe, 6)), selCExit15));
    if (p3Accs[4].count !== 9) throw new Error(`P3[4] count ${p3Accs[4].count}`);
    acc3a = p3Accs[5];

    let selCa = efZero(), eqGkrW = e3Zero(), w0W = e3Zero(), w1W = e3Zero();
    let selCbCur = efZero(), selCbMe = efZero(), w2Cur = e3Zero(), w3Cur = e3Zero(), w2Me = e3Zero(), w3Me = e3Zero();
    let selCc = efZero();
    for (const m of pre.gkrChild) {
      const sa = eqAbs(m.permA);
      selCa = efAdd(selCa, sa);
      eqGkrW = e3Add(eqGkrW, e3ScaleEF(e3FromInnerEF(m.eqGkr), sa));
      w0W = e3Add(w0W, e3ScaleEF(e3FromInnerEF(m.w[0]), sa));
      w1W = e3Add(w1W, e3ScaleEF(e3FromInnerEF(m.w[1]), sa));
      const sb = eqAbs(m.permA + 1);
      if (trAbsUsesCur(m.permA + 1)) {
        selCbCur = efAdd(selCbCur, sb);
        w2Cur = e3Add(w2Cur, e3ScaleEF(e3FromInnerEF(m.w[2]), sb));
        w3Cur = e3Add(w3Cur, e3ScaleEF(e3FromInnerEF(m.w[3]), sb));
      } else {
        selCbMe = efAdd(selCbMe, sb);
        w2Me = e3Add(w2Me, e3ScaleEF(e3FromInnerEF(m.w[2]), sb));
        w3Me = e3Add(w3Me, e3ScaleEF(e3FromInnerEF(m.w[3]), sb));
      }
      selCc = efAdd(selCc, eqAbs(m.permA + 2));
    }
    {
      const p0 = e3FromSlice(deltaMe, 0), q0 = e3FromSlice(deltaMe, 3);
      const p1 = e3FromSlice(deltaMe, 6), q1 = [deltaMe[9], deltaMe[10], nxt[28]];
      const p23 = e3FromSlice(nxt, 16), q23 = e3FromSlice(nxt, 19);
      const p01 = e3Add(e3Mul(p0, q1), e3Mul(p1, q0));
      const q01 = e3Mul(q0, q1);
      const pOut = e3Add(e3Mul(p01, q23), e3Mul(p23, q01));
      const qOut = e3Mul(q01, q23);
      const rhs = e3Mul(eqGkrW, e3Add(pOut, e3Mul(curLam, qOut)));
      acc3a.pushE3(e3Sub(e3ScaleEF(curClaim, selCa), rhs));
      acc3a.pushE3(e3Sub(e3ScaleEF(e3FromSlice(nxt, 22), selCa), e3Add(e3Mul(w0W, p0), e3Mul(w1W, p1))));
      acc3a.pushE3(e3Sub(e3ScaleEF(e3FromSlice(nxt, 25), selCa), e3Add(e3Mul(w0W, q0), e3Mul(w1W, q1))));
    }
    for (const [sb, d, w2w, w3w] of [[selCbMe, deltaMe, w2Me, w3Me], [selCbCur, deltaCur, w2Cur, w3Cur]]) {
      const p2 = e3FromSlice(d, 1), q2 = e3FromSlice(d, 4);
      const p3 = e3FromSlice(d, 7), q3 = [d[10], nxt[22], nxt[23]];
      acc3a.push(efMul(sb, efSub(d[0], cur[28])));
      acc3a.pushE3(e3ScaleEF(e3Sub(e3FromSlice(cur, 16), e3Add(e3Mul(p2, q3), e3Mul(p3, q2))), sb));
      acc3a.pushE3(e3ScaleEF(e3Sub(e3FromSlice(cur, 19), e3Mul(q2, q3)), sb));
      acc3a.pushE3(e3Sub(e3ScaleEF(e3Sub(e3FromSlice(nxt, 16), e3FromSlice(cur, 22)), sb), e3Add(e3Mul(w2w, p2), e3Mul(w3w, p3))));
      acc3a.pushE3(e3Sub(e3ScaleEF(e3Sub(e3FromSlice(nxt, 19), e3FromSlice(cur, 25)), sb), e3Add(e3Mul(w2w, q2), e3Mul(w3w, q3))));
    }
    acc3a.push(efMul(selCc, efSub(deltaMe[0], cur[22])));
    acc3a.push(efMul(selCc, efSub(deltaMe[1], cur[23])));
    for (let j = 0; j < 6; j++) acc3a.push(efMul(selCc, efSub(nxt[16 + j], cur[16 + j])));
  }
  if (p3Accs[5].count !== 43) throw new Error(`P3[5] count ${p3Accs[5].count}`);

  let acc3b = p3Accs[6];
  {
    // 6. ZC Init + eq_tau + 9 ZC SC + ZC Terminal (51 constraints)
    const selP98 = eqAbs(98);
    {
      const hZc = e3FromSlice(deltaMe, 0);
      const leafT = e3Add(curClaim, e3MulConst(curLam, pre.ch.lambdaLu));
      const zcInit = e3Add(e3MulConst(leafT, pre.ch.kappa), e3MulConst(hZc, pre.ch.rhoZc));
      const whInit = e3Add(e3FromInnerEF(pre.inpub.sigColPub), e3MulConst(hZc, pre.eta2));
      acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, zcInit), selP98));
      acc3b.pushE3(e3ScaleEF(e3Sub(nxtLam, whInit), selP98));
      acc3b.pushE3(e3ScaleEF(e3Sub(e3FromSlice(nxt, 22), e3One()), selP98));
    }
    const eq1E3 = (v, r) => e3Add(e3MulConst(v, efSub(efAdd(r, r), efOne())), e3FromInnerEF(efSub(efOne(), r)));
    const curEqt = e3FromSlice(cur, 22), nxtEqt = e3FromSlice(nxt, 22);
    const selE98 = eqExit(98), selE99 = eqExit(99), selE100 = eqExit(100), selE101 = eqExit(101);
    const f98 = e3Mul(eq1E3(e3FromSlice(outMe, 3), pre.ch.rZc[0]), eq1E3(e3FromSlice(outMe, 6), pre.ch.rZc[1]));
    const f99 = e3Mul(e3Mul(eq1E3(e3FromSlice(outMe, 0), pre.ch.rZc[2]), eq1E3(e3FromSlice(outMe, 3), pre.ch.rZc[3])), eq1E3(e3FromSlice(outMe, 6), pre.ch.rZc[4]));
    const f100 = e3Mul(e3Mul(eq1E3(e3FromSlice(outMe, 0), pre.ch.rZc[5]), eq1E3(e3FromSlice(outMe, 3), pre.ch.rZc[6])), eq1E3(e3FromSlice(outMe, 6), pre.ch.rZc[7]));
    const f101 = eq1E3(e3FromSlice(outMe, 0), pre.ch.rZc[8]);
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtEqt, e3Mul(curEqt, f98)), selE98));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtEqt, e3Mul(curEqt, f99)), selE99));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtEqt, e3Mul(curEqt, f100)), selE100));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtEqt, e3Mul(curEqt, f101)), selE101));

    const selKeep99102 = efAdd(efAdd(selE98, selE99), efAdd(selE100, selE101));
    let selKeepCol = efZero();
    for (let p = 130; p <= 147; p++) selKeepCol = efAdd(selKeepCol, eqAbs(p));
    const selKeepZcWh = efAdd(selKeep99102, selKeepCol);
    for (let j = 0; j < 6; j++) acc3b.push(efMul(selKeepZcWh, efSub(nxt[16 + j], cur[16 + j])));

    let zcLhs = e3Zero(), zcRhs = e3Zero(), selZcKeepWhEqt = efZero();
    for (const m of pre.zcSc) {
      const sa = eqAbs(m.permA), sb = eqAbs(m.permA + 1), sc = eqAbs(m.permA + 2);
      selZcKeepWhEqt = efAdd(selZcKeepWhEqt, efAdd(efAdd(sa, sb), sc));
      const da = deltaFor(m.permA);
      const updA = e3Add(
        e3Add(e3MulConst(curClaim, m.ri), e3MulConst(e3FromSlice(da, 0), m.c0W)),
        e3Add(
          e3Add(e3MulConst(e3FromSlice(da, 3), m.cdW[0]), e3MulConst(e3FromSlice(da, 6), m.cdW[1])),
          e3MulConst([da[9], da[10], efZero()], m.cdW[2]),
        ),
      );
      zcLhs = e3Add(zcLhs, e3ScaleEF(nxtClaim, sa));
      zcRhs = e3Add(zcRhs, e3ScaleEF(updA, sa));

      const db = deltaFor(m.permA + 1);
      const updB = e3Add(
        e3Add(curClaim, e3MulConst([efZero(), efZero(), db[0]], m.cdW[2])),
        e3Add(
          e3Add(e3MulConst(e3FromSlice(db, 1), m.cdW[3]), e3MulConst(e3FromSlice(db, 4), m.cdW[4])),
          e3Add(e3MulConst(e3FromSlice(db, 7), m.cdW[5]), e3MulConst([db[10], efZero(), efZero()], m.cdW[6])),
        ),
      );
      zcLhs = e3Add(zcLhs, e3ScaleEF(nxtClaim, sb));
      zcRhs = e3Add(zcRhs, e3ScaleEF(updB, sb));

      const dc = deltaFor(m.permA + 2);
      const updC = e3Add(curClaim, e3MulConst([efZero(), dc[0], dc[1]], m.cdW[6]));
      zcLhs = e3Add(zcLhs, e3ScaleEF(nxtClaim, sc));
      zcRhs = e3Add(zcRhs, e3ScaleEF(updC, sc));
    }
    acc3b.pushE3(e3Sub(zcLhs, zcRhs));
    for (let j = 3; j < 6; j++) acc3b.push(efMul(selZcKeepWhEqt, efSub(nxt[16 + j], cur[16 + j])));
    const selKeepEqt = efAdd(selZcKeepWhEqt, selKeepCol);
    for (let j = 6; j < 9; j++) acc3b.push(efMul(selKeepEqt, efSub(nxt[16 + j], cur[16 + j])));

    const selP148 = eqAbs(148);
    {
      const vGZc = e3FromSlice(deltaMe, 6);
      const hShLo = [deltaMe[9], deltaMe[10], efZero()];
      const expZc = e3Add(e3Add(e3MulConst(curEqt, pre.inpub.airVPub), e3FromInnerEF(pre.zcTermConst)), e3MulConst(vGZc, pre.ch.rhoZc));
      acc3b.pushE3(e3ScaleEF(e3Sub(curClaim, expZc), selP148));
      const shI = e3Add(e3FromInnerEF(pre.inpub.sigNextPub), e3MulConst(hShLo, pre.ch.rhoSh));
      const whU = e3Add(e3Add(curLam, e3MulConst(vGZc, pre.eta3)), e3MulConst(hShLo, pre.eta4));
      acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, shI), selP148));
      acc3b.pushE3(e3ScaleEF(e3Sub(nxtLam, whU), selP148));
    }
    const selP149 = eqAbs(149);
    const hShHi = [efZero(), efZero(), deltaMe[0]];
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, e3Add(curClaim, e3MulConst(hShHi, pre.ch.rhoSh))), selP149));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtLam, e3Add(curLam, e3MulConst(hShHi, pre.eta4))), selP149));
    if (p3Accs[6].count !== 51) throw new Error(`P3[6] count ${p3Accs[6].count}`);
    acc3b = p3Accs[7];

    // 7. 9 SH SC + SH Terminal + WHIR Init/R0/R1/Fin + Terminal (21 constraints)
    let deg2Lhs = e3Zero(), deg2Rhs = e3Zero(), selShAll = efZero();
    for (const m of [...pre.shSc, ...pre.r0Sc, ...pre.r1Sc, ...pre.finSc.slice(1)]) {
      const sp = eqAbs(m.perm);
      if (m.perm >= 150 && m.perm < 159) selShAll = efAdd(selShAll, sp);
      const d = deltaFor(m.perm);
      const upd = e3Add(e3Add(e3MulConst(curClaim, m.ri), e3MulConst(e3FromSlice(d, 0), m.c0W)), e3MulConst(e3FromSlice(d, 3), m.c2W));
      deg2Lhs = e3Add(deg2Lhs, e3ScaleEF(nxtClaim, sp));
      deg2Rhs = e3Add(deg2Rhs, e3ScaleEF(upd, sp));
    }
    {
      const sp = eqAbs(183), m = pre.finSc[0];
      const upd = e3Add(e3MulConst(curClaim, m.ri), e3MulConst(e3FromSlice(deltaMe, 8), m.c0W));
      deg2Lhs = e3Add(deg2Lhs, e3ScaleEF(nxtClaim, sp));
      deg2Rhs = e3Add(deg2Rhs, e3ScaleEF(upd, sp));
    }
    {
      const sp = eqAbs(184), m = pre.finSc[0];
      const upd = e3Add(curClaim, e3MulConst(e3FromSlice(deltaMe, 0), m.c2W));
      deg2Lhs = e3Add(deg2Lhs, e3ScaleEF(nxtClaim, sp));
      deg2Rhs = e3Add(deg2Rhs, e3ScaleEF(upd, sp));
    }
    acc3b.pushE3(e3Sub(deg2Lhs, deg2Rhs));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtLam, curLam), selShAll));

    const selP159 = eqAbs(159);
    const sigSh = e3FromSlice(deltaMe, 0), vGSh = e3FromSlice(deltaMe, 3);
    const expSh = e3Add(e3MulConst(sigSh, pre.inpub.tShiftPub), e3MulConst(vGSh, pre.ch.rhoSh));
    acc3b.pushE3(e3ScaleEF(e3Sub(curClaim, expSh), selP159));
    const whInit = e3Add(e3Add(curLam, e3MulConst(sigSh, pre.ch.eta)), e3MulConst(vGSh, pre.eta5));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, whInit), selP159));

    acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, e3Add(curClaim, e3FromInnerEF(pre.r0CombineAdd))), eqAbs(166)));
    let selKeepWh = eqAbs(167);
    for (let p = 175; p <= 182; p++) selKeepWh = efAdd(selKeepWh, eqAbs(p));
    acc3b.pushE3(e3ScaleEF(e3Sub(nxtClaim, curClaim), selKeepWh));
    acc3b.pushE3(e3ScaleEF(e3Sub(curClaim, e3FromInnerEF(pre.inpub.wFinalFFinPub)), eqExit(188)));
    if (p3Accs[7].count !== 21) throw new Error(`P3[7] count ${p3Accs[7].count}`);
    acc3b = p3Accs[8];

    // 8. Unified 2-bit Limb < P Check for 13 PoWs & 39 qIdx (33 constraints)
    let selRcAll = efZero(), targetW = efZero(), pow2BitsW = efZero(), qidxW = efZero(), alphaChkS = efZero();
    let alphaChkV = e3Zero();
    const selMid2b = Array.from({length: 12}, efZero);
    const selMid1b = Array.from({length: 12}, efZero);
    const selMid0 = Array.from({length: 12}, efZero);
    for (const pm of pre.powRows) {
      const s = eqRow(pm.row);
      selRcAll = efAdd(selRcAll, s);
      targetW = efAdd(targetW, efMul(s, cur[0]));
      pow2BitsW = efAdd(pow2BitsW, efScale(s, 1n << BigInt(pm.bits)));
      const rem = 32 - pm.bits;
      const full2b = Math.floor(rem / 2), hasOdd = (rem % 2) === 1;
      for (let k = 0; k < 12; k++) {
        if (k < full2b) selMid2b[k] = efAdd(selMid2b[k], s);
        else if (k === full2b && hasOdd) selMid1b[k] = efAdd(selMid1b[k], s);
        else selMid0[k] = efAdd(selMid0[k], s);
      }
      if (pm.expectedAlpha) {
        alphaChkS = efAdd(alphaChkS, s);
        alphaChkV = e3Add(alphaChkV, e3ScaleEF(e3FromInnerEF(pm.expectedAlpha), s));
      }
    }
    for (const qm of pre.qidxRows) {
      const s = eqRow(qm.row);
      selRcAll = efAdd(selRcAll, s);
      targetW = efAdd(targetW, efMul(s, cur[qm.lane]));
      pow2BitsW = efAdd(pow2BitsW, efScale(s, 1n << 20n));
      qidxW = efAdd(qidxW, efScale(s, BigInt(qm.qIdx)));
      for (let k = 0; k < 6; k++) selMid2b[k] = efAdd(selMid2b[k], s);
      for (let k = 6; k < 12; k++) selMid0[k] = efAdd(selMid0[k], s);
    }
    acc3b.pushE3(e3Sub(e3ScaleEF(e3FromSlice(cur, 1), alphaChkS), alphaChkV));

    const f2 = efFromBase(2n), f3 = efFromBase(3n);
    let top32Val = efZero();
    for (let k = 0; k < 16; k++) {
      const d = cur[32 + k];
      const dRange = efMul(efMul(d, efSub(d, efOne())), efMul(efSub(d, f2), efSub(d, f3)));
      acc3b.push(efMul(selRcAll, dRange));
      top32Val = efAdd(top32Val, efScale(d, 1n << BigInt(2 * k)));
    }
    let midVal = efZero();
    for (let k = 0; k < 12; k++) {
      const d = cur[48 + k];
      const d1b = efMul(d, efSub(d, efOne()));
      const d2b = efMul(d1b, efMul(efSub(d, f2), efSub(d, f3)));
      acc3b.push(efAdd(efAdd(efMul(selMid2b[k], d2b), efMul(selMid1b[k], d1b)), efMul(selMid0[k], d)));
      midVal = efAdd(midVal, efScale(d, 1n << BigInt(2 * k)));
    }
    const loPartW = efAdd(efMul(pow2BitsW, midVal), qidxW);
    acc3b.push(efSub(efSub(targetW, efMul(selRcAll, efScale(top32Val, 1n << 32n))), loPartW));
    const guard = efSub(efOne(), efMul(efSub(efFromBase(0xffffffffn), top32Val), cur[60]));
    acc3b.push(efMul(loPartW, guard));
  }
  if (p3Accs[8].count !== 33) throw new Error(`P3[8] count ${p3Accs[8].count}`);

  // Helper: alpha^n
  const efPow = (base, exp) => {
    let r = efOne(), b = base, e = exp;
    while (e > 0) {
      if (e & 1) r = efMul(r, b);
      b = efSq(b);
      e >>= 1;
    }
    return r;
  };

  const p0a = acc0a.sum;
  const p0b = acc0b.sum;
  const p0 = efAdd(efMul(p0a, efPow(alpha, 133)), p0b);
  const p1a = acc1a.sum;
  const p1b = acc1b.sum;
  const p2a = acc2a.sum;
  const p2b = acc2b.sum;
  const p2c = acc2c.sum;
  const p2 = efAdd(efMul(efAdd(efMul(p2a, efPow(alpha, 12)), p2b), efPow(alpha, 12)), p2c);
  const p3s = p3Accs.map((a) => a.sum);
  const p3Cnts = [57, 49, 12, 22, 9, 43, 51, 21, 33];
  const combineRange = (lo, hi) => {
    let s = p3s[lo];
    for (let i = lo + 1; i <= hi; i++) s = efAdd(efMul(s, efPow(alpha, p3Cnts[i])), p3s[i]);
    return s;
  };
  const p3a1 = combineRange(0, 2);
  const p3a2 = combineRange(3, 5);
  const p3a = efAdd(efMul(p3a1, efPow(alpha, 74)), p3a2);
  const p3b1 = p3s[6];
  const p3b2 = combineRange(7, 8);
  const p3b = efAdd(efMul(p3b1, efPow(alpha, 54)), p3b2);
  const p3 = efAdd(efMul(p3a, efPow(alpha, 105)), p3b);

  let airV = p0;
  airV = efAdd(efMul(airV, efPow(alpha, 51)), p1a);
  airV = efAdd(efMul(airV, efPow(alpha, 41)), p1b);
  airV = efAdd(efMul(airV, efPow(alpha, 184)), p2);
  airV = efAdd(efMul(airV, efPow(alpha, 297)), p3);

  return {p0a, p0b, p0, p1a, p1b, p2a, p2b, p2c, p2, p3s, p3a1, p3a2, p3a, p3b1, p3b2, p3b, p3, airV, selP, outMe};
}

export function evalOuterAirJS(rRow, colEval, nextEval, pubStmtBytes, innerChalBytes, alpha, innerCfg) {
  const pre = buildOuterAirPrecompJS(pubStmtBytes, innerChalBytes, innerCfg);
  return evalOuterAirPartsJS(colEval, nextEval, rRow, pre, alpha).airV;
}
