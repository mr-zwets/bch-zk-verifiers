// Exact pure-JS reference implementation of Gate 2a Outer Recursive AIR (`prover/src/outer_air.rs`):
//   - 100% bit-exact with Rust `eval_outer_air_parts_precomp`, `eval_outer_air_precomp`, and `eval_minivm_air`!
//   - 4 independent CashVM-aligned parts (total 373 Horner constraints):
//       * Part A0 ( 63 constraints): Sec 1 (Poseidon2 S-boxes + internal linear transitions)
//       * Part A1 (104 constraints): Sec 2 (Tree 0) + Sec 3 (Tree 1) + Sec 4 (Merkle)
//       * Part B0 (102 constraints): Sec 5 + Sec 7a (Pass 1 Transcript binding col_eval/next_eval + inpub)
//       * Part B1 (104 constraints): Sec 7b (11 PoW + 40 qidx) + Sec 8 (Tail: sum_w0 + ROW_TERMINAL)
//   - Identity: (((a0 * alpha^104 + a1) * alpha^102 + b0) * alpha^104 + b1) == airV!
import {
  P, W, INV_2,
  fMod, fAdd, fSub, fMul, fPow, fInv, twoAdicGen, bitrev,
  efZero, efOne, efFromBase, efAdd, efSub, efNeg, efScale, efMul, efSq,
  readU64le, readU32le, readU16le, readEF, evalEqJS, powVecEF, powVecBase,
} from './js_ref.mjs';

export const OUTER_AIR_PART_A0_COUNT  = 63;
export const OUTER_AIR_PART_A1A_COUNT = 79;
export const OUTER_AIR_PART_A1B_COUNT = 58;
export const OUTER_AIR_PART_B0A_COUNT = 67;
export const OUTER_AIR_PART_B0B_COUNT = 35;
export const OUTER_AIR_PART_B1_COUNT  = 51;
export const OUTER_AIR_TOTAL_COUNT =
  OUTER_AIR_PART_A0_COUNT + OUTER_AIR_PART_A1A_COUNT + OUTER_AIR_PART_A1B_COUNT +
  OUTER_AIR_PART_B0A_COUNT + OUTER_AIR_PART_B0B_COUNT + OUTER_AIR_PART_B1_COUNT;

export const INNER_PROD_CFG = {foldPow: [21, 19], queryPow: [20, 18]};
export const INNER_DEV8_CFG = {foldPow: [8, 8], queryPow: [8, 8]};

export const T = 20;
export const DOMAIN_LEAF = 0x524543314c454146n;
export const TAG_POW = 0x52454331504f5700n;
export const DOMAIN_FS_IN = [
  0xade81d9677e8faabn, 0xd72d7dbaad12051an, 0xb12a1231bc049858n, 0x5c37537dc8ef059dn,
];
export const DIAG_20 = [
  0xfffffffeffffffffn, 1n, 2n, 4n, 8n, 16n, 32n, 64n, 128n, 256n,
  512n, 1024n, 2048n, 4096n, 8192n, 16384n, 32768n, 65536n, 131072n, 262144n,
];
export const RC_FULL = [
  [
    0x7ea8d6d9dd63cd3en, 0x6b80fcffaedc0bcan, 0xc19b3dd6b8ed60ean, 0x791610e11473d213n,
    0xca0acbcfe0337f38n, 0x227c7fd32bdfee21n, 0x8e1a810cf0880c9cn, 0x3e4953755a32bd42n,
    0xf529f499f28d1756n, 0x10a9372ac9812743n, 0xd5466df59e9c44a8n, 0x020c96be53f0a892n,
    0x78b28ef9eda6af1en, 0x28592b18d9d0a357n, 0xde2e2b2ed08be72bn, 0xc6faa3504c2d868fn,
    0xe9c51e6b8ff445f8n, 0x3fd8a0cc324b62d8n, 0x3bbaf09191dd3da5n, 0xba64866c2fbadd28n,
  ],
  [
    0xdfc5463df5f29a50n, 0x2ea5a1169835dcadn, 0x646622b1dbee0aaan, 0x801a0a56edaae11bn,
    0xfd7c7ec246298b0an, 0xfb6f0681df39a229n, 0xe4b86a9da903d8c6n, 0xcfb5f71971ba24afn,
    0x327be6dd723fb051n, 0xb184037703381b50n, 0x49c6a37dc38c40a1n, 0x7dee1ad4c7bcbc86n,
    0x0cfd0146ea2fc605n, 0xdbfc976200c396a8n, 0xcd1b8418f6ab271an, 0x13576b7f1a71cca3n,
    0xa3843ce119e27180n, 0xe2a049673b84b721n, 0x37712e218d01c7d2n, 0x4d97a57dc00f0134n,
  ],
  [
    0xb1032f38bd4f5cf7n, 0x22684cb14304a26an, 0x43abbb9509a11da5n, 0xe57e288a0304f750n,
    0xaebaf0fc26e54dfen, 0xfbc1634532aecf70n, 0x24fbe83190f3a7ccn, 0x3df89fe27d708238n,
    0x742753d82f17c323n, 0x4562ad0dcf8acf6bn, 0x5bf9e32b010ce742n, 0x756c3cd3f6c165e6n,
    0xcda1b88297b28ee8n, 0xde3ed1dcea8356b7n, 0x9130ac71f5ad569fn, 0x77aa499b65986336n,
    0x2afc23c8c132e512n, 0xcbb3927a814e9eb0n, 0x6b19feb25eb123f6n, 0x3f14bde9a8a0cb8en,
  ],
  [
    0x6e95c86846014632n, 0x8cf46fd5558a3c14n, 0x9bdffb1a7efd0041n, 0x75708bdd91eeb077n,
    0x4d25cf4a12dbda53n, 0x10ec78f35c022288n, 0xb54875fb5e451ba0n, 0x2a32ae2da68c8256n,
    0x67c93c54c1b58494n, 0x52681bccde9e852cn, 0x16498b8d18ef11dbn, 0x8bd4409b8a3112f5n,
    0x0585a984469a0ab6n, 0x4a47d942d3637216n, 0xa2ded02ac26e84bcn, 0xc482fb4529c3bc1an,
    0x63b08e3a1750a2d9n, 0xf9df25dbfd70dc01n, 0x14ce5673f22780c9n, 0x21b3a368c0f0320fn,
  ],
  [
    0x05a510bd2a59c565n, 0x16ef1c63528d2072n, 0x35d92523bbc9ce7dn, 0x47b1ba11d3e1affdn,
    0x4366a8b7084a9fb3n, 0x9c6ff519bdbd19e9n, 0xdf25df94232b9e9cn, 0xec3dff6f44492fe3n,
    0xf91cac9cb5a7a891n, 0x535e3099f6bacf74n, 0xf6a3241d1421c015n, 0x4bdd465597450db1n,
    0x47b0b10ebf6953d3n, 0x4e671077552678a2n, 0x8b5881c480f3fb39n, 0x92d567c9c9810cacn,
    0x88e93248c64fde04n, 0x032810a2eabdee3an, 0x8fa434af6fbce88an, 0xec80f53ad9723251n,
  ],
  [
    0xc7ec75dd4c6ace7an, 0xd496a0e621abeb09n, 0xb13d50e8488dc954n, 0xd6e5a566d5414b2fn,
    0x9818072a6b79810fn, 0xfa3f795dc0d418a3n, 0xffc4df797407e2d0n, 0x622ab5ef319ef966n,
    0x095475ff0a0007a5n, 0x948c3ffaf65c5bd1n, 0x207b581fb4a2ddc6n, 0x9337670642c95effn,
    0x66dbadafe8373b4dn, 0x6db1c879460828b8n, 0x7303e41c9de945ecn, 0x9bcde9c42008f81cn,
    0x9ab29d5c3cc7ec50n, 0x9fc81f6a247ab607n, 0xf4027f57bc89caafn, 0x9020259e8bf0db93n,
  ],
  [
    0x8a8746d5078b5fbbn, 0x33567b3dcbb47163n, 0x7ff18cec475b7542n, 0x66c014553d8417c4n,
    0xc322a3f3222ace71n, 0x53aaeeec72aed2aen, 0xc72ba4ab8a3f1b19n, 0x3e6f1a40a19e10f1n,
    0x137d6ca65c4879d2n, 0xad4d9c27779b1502n, 0xb1307d238625e56bn, 0x19bfd5b4665fdd23n,
    0xebdae1ea312db1aen, 0x7045bc352eed2065n, 0x8792448b87375461n, 0x1a73806fb70a5640n,
    0xa75084cdd7b8966fn, 0x6219a201e42d7154n, 0xdecb9868245fc235n, 0xce5cff392fbbb7f2n,
  ],
  [
    0x43df13a1e76e82bbn, 0x003841990444c8bdn, 0xc9b7719267e1a084n, 0x91e28ed6f651a58dn,
    0x6017404a19ca0673n, 0xcf6ddeccdc4d8ff5n, 0xebe52050a8b702b5n, 0x3fda078245ed419fn,
    0xd9867199d0ab9422n, 0x6210ef49e94cef1dn, 0xc3ea5837774653ddn, 0xb97604f5fff2d4ffn,
    0x9d409178e4a2c876n, 0xa1b926793394c316n, 0xa039a0db05c9dd4dn, 0xe0b01d18bfe5cb1dn,
    0x44e61f1d02d1f388n, 0x7f02e991f2273af6n, 0x6652059e9b66ee54n, 0x2a55ee635f3e1c29n,
  ],
];
export const RC_INT = [
  0xe97b233dccce171fn, 0xae8a98b6b124bf4fn, 0xade14982f219d963n, 0x6e36b3b98cd6c3fcn,
  0x25671c11168d62cbn, 0x151187cbdae3333fn, 0x8e6568a6dfebaf2bn, 0x6665a31ae573abfdn,
  0x604196323cf8f696n, 0x9e0d81c76acebd7dn, 0xce6717ea9fdf1779n, 0xc34345fdcb40c04bn,
  0x9ed63a5b36bd3e10n, 0x53916864469383ffn, 0x0156cc072b3a0ad0n, 0xfe62ec3feb5512e6n,
  0x2d9bf125fba8e953n, 0x027e6adb18f98861n, 0xa00f65d4861afd4bn, 0x5b5103e6bc0e8e02n,
  0xa1a40a0cea18fdccn, 0xd3aa1f77c3844173n,
];

// Schedule & inner geometry constants
export const IN_LOG_ROWS = 7;
export const IN_LOG_STEPS = 6;
export const IN_N_COLS = 32;
export const IN_N_NEXT = 11;
export const IN_DEG_ZC = 8;
export const M0_IN = 13;
export const K0_IN = 5;
export const K1_IN = 4;
export const M1_IN = 8;
export const M_FINAL_IN = 4;
export const FINAL_LEN_IN = 16;
export const Q0_IN = 23;
export const Q1_IN = 17;
export const PROG_LEN = 32;

export const OP_HALT = 0;
export const OP_ADD = 1;
export const OP_SUB = 2;
export const OP_MUL = 3;
export const OP_ADDI = 4;
export const OP_MOV = 5;
export const OP_MOVI = 6;
export const OP_EQZ = 7;
export const OP_JNZ = 8;
export const OP_WIT = 9;
export const OP_ASSERT_Z = 10;
export const OP_SHR2 = 11;
export const OP_MIX = 12;

export const BLK_T01_START = 0;
export const BLK_T01_COUNT = 17;
export const BLK_T00_START = 17;
export const BLK_T00_COUNT = 3;
export const ROW_TR_BASE = 20 * 256 + 15; // 5,135 (blk 20, h=0, l=15) -> Perm 0 starts at 5,136!

export function hasPostPowOrQchk(prevP) {
  return (prevP >= 36 && prevP <= 40) || prevP === 42 || prevP === 43 ||
    (prevP >= 44 && prevP <= 47) || prevP === 55 || prevP === 56;
}

export const T0_PERM_STARTS = [2, 12, 22, 32, 42, 52, 62, 72, 82, 92, 102, 112];
export const T0_MERKLE_LOAD_OFFS = [31, 41, 51, 61, 71, 81, 91, 101, 111];
export const T1_PERM_STARTS = [125, 135, 145, 155, 165, 175, 185, 195, 205, 215, 225, 235, 245];
export const T1_MERKLE_LOAD_OFFS = [164, 174, 184, 194, 204, 214, 224, 234, 244];

export function computeTrSchedule() {
  const permRow = [];
  const powRow = [];
  const q0ChkRow = [];
  const q1ChkRow = [];
  let cur = ROW_TR_BASE + 1;
  for (let p = 0; p < 57; p++) {
    permRow.push(cur);
    if ((p >= 36 && p <= 40) || (p >= 44 && p <= 47)) {
      powRow.push(cur + 10);
      cur += 16;
    } else if (p === 42) {
      powRow.push(cur + 10);
      cur += 16;
      for (let k = 0; k < 14; k++) q0ChkRow.push(cur + 4 * k);
      cur += 64;
    } else if (p === 43) {
      cur += 16;
      for (let k = 0; k < 9; k++) q0ChkRow.push(cur + 4 * k);
      cur += 48;
    } else if (p === 55) {
      powRow.push(cur + 10);
      cur += 16;
      for (let k = 0; k < 14; k++) q1ChkRow.push(cur + 4 * k);
      cur += 64;
    } else if (p === 56) {
      cur += 16;
      for (let k = 0; k < 3; k++) q1ChkRow.push(cur + 4 * k);
      cur += 16;
    } else {
      cur += 16;
    }
  }
  return {permRow, powRow, q0ChkRow, q1ChkRow, postTr: cur};
}

export const TR_SCHED = computeTrSchedule();
export const TR_PERM_ROW = TR_SCHED.permRow;
export const TR_POW_ROW = TR_SCHED.powRow;
export const TR_Q0_CHK_ROW = TR_SCHED.q0ChkRow;
export const TR_Q1_CHK_ROW = TR_SCHED.q1ChkRow;
export const ROW_POST_TR = TR_SCHED.postTr;
export const ROW_SUM_W0 = ROW_POST_TR;
export const ROW_TERMINAL = ROW_SUM_W0 + 4 * Q0_IN;

// E3 = [EF, EF, EF] over outer ring R = F_{p^3}
const e3Zero = () => [efZero(), efZero(), efZero()];
const e3One = () => [efOne(), efZero(), efZero()];
const e3FromInner = (v) => [efFromBase(v[0]), efFromBase(v[1]), efFromBase(v[2])];
const e3FromOuter = (v) => [v, efZero(), efZero()];
const e3FromF = (v) => [efFromBase(v), efZero(), efZero()];
const e3FromSlice = (arr, off) => [arr[off], arr[off + 1], arr[off + 2]];
const e3Add = (a, b) => [efAdd(a[0], b[0]), efAdd(a[1], b[1]), efAdd(a[2], b[2])];
const e3Sub = (a, b) => [efSub(a[0], b[0]), efSub(a[1], b[1]), efSub(a[2], b[2])];
const e3ScaleF = (a, s) => [efScale(a[0], s), efScale(a[1], s), efScale(a[2], s)];
const e3ScaleEF = (a, s) => [efMul(a[0], s), efMul(a[1], s), efMul(a[2], s)];
const e3Mul = (a, b) => [
  efAdd(efMul(a[0], b[0]), efScale(efAdd(efMul(a[1], b[2]), efMul(a[2], b[1])), W)),
  efAdd(efAdd(efMul(a[0], b[1]), efMul(a[1], b[0])), efScale(efMul(a[2], b[2]), W)),
  efAdd(efAdd(efMul(a[0], b[2]), efMul(a[1], b[1])), efMul(a[2], b[0])),
];
const e3Sq = (a) => e3Mul(a, a);

function sbox7EF(x) {
  const x2 = efSq(x);
  const x4 = efSq(x2);
  const x3 = efMul(x2, x);
  return efMul(x4, x3);
}

function applyM4EF(c) {
  const [x0, x1, x2, x3] = c;
  const t01 = efAdd(x0, x1);
  const t23 = efAdd(x2, x3);
  const t0123 = efAdd(t01, t23);
  const t01123 = efAdd(t0123, x1);
  const t01233 = efAdd(t0123, x3);
  c[3] = efAdd(t01233, efAdd(x0, x0));
  c[1] = efAdd(t01123, efAdd(x2, x2));
  c[0] = efAdd(t01123, t01);
  c[2] = efAdd(t01233, t23);
}

function applyMeEF(st) {
  for (let g = 0; g < 5; g++) {
    const b = 4 * g;
    const c = [st[b], st[b + 1], st[b + 2], st[b + 3]];
    applyM4EF(c);
    st[b] = c[0]; st[b + 1] = c[1]; st[b + 2] = c[2]; st[b + 3] = c[3];
  }
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 5; g++) {
    for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], st[4 * g + j]);
  }
  for (let g = 0; g < 5; g++) {
    for (let j = 0; j < 4; j++) st[4 * g + j] = efAdd(st[4 * g + j], s[j]);
  }
}

const INV_6 = fInv(6n);
const INV_35 = fInv(35n);
const ME_INV_C0 = fMul(fSub(0n, 4n), INV_35);
const ME_INV_C1 = fMul(3n, INV_35);
const ME_INV_C2 = fMul(fSub(0n, 11n), INV_35);
const ME_INV_C3 = fMul(17n, INV_35);
const INV_4 = fInv(4n);

function applyMeInvEF(z) {
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 5; g++) {
    for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], z[4 * g + j]);
  }
  for (let j = 0; j < 4; j++) s[j] = efScale(s[j], INV_6);
  const out = new Array(T);
  for (let g = 0; g < 5; g++) {
    const b = 4 * g;
    const y0 = efSub(z[b], s[0]);
    const y1 = efSub(z[b + 1], s[1]);
    const y2 = efSub(z[b + 2], s[2]);
    const y3 = efSub(z[b + 3], s[3]);
    out[b]     = efAdd(efAdd(efScale(y0, ME_INV_C0), efScale(y1, ME_INV_C1)), efAdd(efScale(y2, ME_INV_C2), efScale(y3, ME_INV_C3)));
    out[b + 1] = efAdd(efAdd(efScale(y0, ME_INV_C3), efScale(y1, ME_INV_C0)), efAdd(efScale(y2, ME_INV_C1), efScale(y3, ME_INV_C2)));
    out[b + 2] = efAdd(efAdd(efScale(y0, ME_INV_C2), efScale(y1, ME_INV_C3)), efAdd(efScale(y2, ME_INV_C0), efScale(y3, ME_INV_C1)));
    out[b + 3] = efAdd(efAdd(efScale(y0, ME_INV_C1), efScale(y1, ME_INV_C2)), efAdd(efScale(y2, ME_INV_C3), efScale(y3, ME_INV_C0)));
  }
  return out;
}

function applyMiEF(st) {
  let sum = st[0];
  for (let i = 1; i < T; i++) sum = efAdd(sum, st[i]);
  for (let i = 0; i < T; i++) st[i] = efAdd(efScale(st[i], DIAG_20[i]), sum);
}

function expandEqBits(bits) {
  const m = bits.length;
  const out = Array.from({length: 1 << m}, () => efZero());
  out[0] = efOne();
  for (let b = 0; b < m; b++) {
    const rb = bits[b];
    const om = efSub(efOne(), rb);
    const half = 1 << b;
    for (let i = half - 1; i >= 0; i--) {
      const v = out[i];
      out[i] = efMul(v, om);
      out[i + half] = efMul(v, rb);
    }
  }
  return out;
}

function mux4Mono(d, d2, d3, v) {
  const c0 = v[0];
  const c1 = fMul(fMod(fAdd(fSub(fAdd(fSub(0n, fMul(v[0], 11n)), fMul(v[1], 18n)), fMul(v[2], 9n)), fMul(v[3], 2n))), INV_6);
  const c2 = fMul(fMod(fSub(fAdd(fSub(fMul(v[0], 6n), fMul(v[1], 15n)), fMul(v[2], 12n)), fMul(v[3], 3n))), INV_6);
  const c3 = fMul(fMod(fAdd(fSub(fAdd(fSub(0n, v[0]), fMul(v[1], 3n)), fMul(v[2], 3n)), v[3])), INV_6);
  return efAdd(efAdd(efFromBase(c0), efScale(d, c1)), efAdd(efScale(d2, c2), efScale(d3, c3)));
}

function limbPowTables(gen) {
  const out = [];
  let g = gen;
  for (let k = 0; k < 9; k++) {
    const g2 = fMul(g, g);
    const g3 = fMul(g2, g);
    out.push([1n, g, g2, g3]);
    g = fMul(g2, g2);
  }
  return out;
}

// Inner MiniVM shift T (6-bit cyclic + eq(x6, y6))
export function evalShiftTInner(x, y) {
  const one = efOne();
  let acc = efZero(), carry = efOne();
  for (let i = 0; i < IN_LOG_STEPS; i++) {
    const xi = x[i], yi = y[i];
    const omx = efSub(one, xi), omy = efSub(one, yi);
    const eqi = efAdd(efMul(xi, yi), efMul(omx, omy));
    acc = efAdd(efMul(acc, eqi), efMul(carry, efMul(omx, yi)));
    carry = efMul(carry, efMul(xi, omy));
  }
  const eq6 = efAdd(efMul(x[6], y[6]), efMul(efSub(one, x[6]), efSub(one, y[6])));
  return efMul(eq6, efAdd(acc, carry));
}

export function evalW0Minivm(z, rZc, rSh, gammaCol, betaSh, eta) {
  const one = efOne();
  const om = (v) => efSub(one, v);
  const zRow = z.slice(1, 8);
  let colWGamma = efOne(), gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    const zb = z[8 + b];
    colWGamma = efMul(colWGamma, efAdd(om(zb), efMul(gp, zb)));
    gp = efSq(gp);
  }
  const b1 = betaSh;
  const b2 = efSq(b1);
  const b3 = efMul(b1, b2);
  const b4 = efSq(b2);
  const b8 = efSq(b4);
  const p01 = efMul(efAdd(om(z[8]), efMul(b1, z[8])), efAdd(om(z[9]), efMul(b2, z[9])));
  const p2 = efAdd(om(z[10]), efMul(b4, z[10]));
  const lo8 = efMul(efMul(om(z[11]), om(z[12])), efMul(p01, p2));
  const hi3 = efMul(efMul(b8, efMul(om(z[10]), efMul(z[11], om(z[12])))), efSub(p01, efMul(b3, efMul(z[8], z[9]))));
  const colWBeta = efAdd(lo8, hi3);
  const witPart = efMul(om(z[0]), efAdd(efMul(evalEqJS(rZc, zRow), colWGamma), efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta))));

  const midZero = efMul(om(z[3]), efMul(om(z[4]), om(z[5])));
  const U = [0n, 1n, 0n], U2 = [0n, 0n, 1n];
  const laneW = efAdd(
    efAdd(efMul(om(z[1]), om(z[2])), efMul(U, efMul(z[1], om(z[2])))),
    efMul(U2, efMul(om(z[1]), z[2])),
  );
  const eq6 = expandEqBits(z.slice(6, 12));
  const eta2 = efSq(eta), eta3 = efMul(eta2, eta), eta4 = efMul(eta3, eta), eta5 = efMul(eta4, eta);
  let zcAcc = efMul(eq6[0], efAdd(efScale(eta2, 128n), eta3));
  let k = 1;
  for (let i = 0; i < IN_LOG_ROWS; i++) {
    let rp = rZc[i];
    for (let d = 1; d <= IN_DEG_ZC; d++) {
      zcAcc = efAdd(zcAcc, efMul(eq6[k], efAdd(efScale(eta2, 64n), efMul(eta3, rp))));
      rp = efMul(rp, rZc[i]);
      k++;
    }
  }
  let shAcc = efMul(eq6[0], efAdd(efScale(eta4, 128n), eta5));
  let ks = 1;
  for (let i = 0; i < IN_LOG_ROWS; i++) {
    const r1 = rSh[i], r2 = efSq(r1);
    shAcc = efAdd(shAcc, efMul(eq6[ks], efAdd(efScale(eta4, 64n), efMul(eta5, r1))));
    shAcc = efAdd(shAcc, efMul(eq6[ks + 1], efAdd(efScale(eta4, 64n), efMul(eta5, r2))));
    ks += 2;
  }
  const maskPart = efMul(efMul(z[0], efMul(midZero, laneW)), efAdd(efMul(om(z[12]), zcAcc), efMul(z[12], shAcc)));
  return efAdd(witPart, maskPart);
}

export function evalMonoMleInner(a, pt) {
  let buf = a.slice();
  for (let b = 0; b < pt.length; b++) {
    const half = buf.length >> 1;
    const p = pt[b];
    const next = new Array(half);
    for (let i = 0; i < half; i++) next[i] = efAdd(buf[2 * i], efMul(p, buf[2 * i + 1]));
    buf = next;
  }
  return buf[0];
}

// Single-EF 62-constraint MiniVM AIR (`prover/src/minivm.rs::eval_minivm_air`)!
export function evalMinivmAirJS(r, col, next, progCtl, progImm, stateIn, stateOut, alpha) {
  const one = efOne();
  const isWit = efSub(one, r[6]);
  let isFirst = one, isLast = one;
  for (let i = 0; i < IN_LOG_STEPS; i++) {
    isFirst = efMul(isFirst, efSub(one, r[i]));
    isLast = efMul(isLast, r[i]);
  }
  const notLast = efSub(one, isLast);

  const isPc = expandEqBits(col.slice(11, 16));
  const isOp = expandEqBits(col.slice(16, 20));
  const isDst = expandEqBits(col.slice(20, 23));
  const isSrc = expandEqBits(col.slice(23, 26));

  let progCtlV = efZero(), progImmV = efZero();
  for (let k = 0; k < PROG_LEN; k++) {
    progCtlV = efAdd(progCtlV, efScale(isPc[k], progCtl[k]));
    progImmV = efAdd(progImmV, efScale(isPc[k], progImm[k]));
  }
  let muxDst = efZero(), muxSrc = efZero();
  for (let k = 0; k < 8; k++) {
    muxDst = efAdd(muxDst, efMul(isDst[k], col[k]));
    muxSrc = efAdd(muxSrc, efMul(isSrc[k], col[k]));
  }

  const pc = col[8], clk = col[9], halted = col[10];
  const imm = col[26], valDst = col[27], valSrc = col[28], res = col[29], aux = col[30], isZero = col[31];

  let acc = efZero();
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };

  // Group A: 17 booleans
  push(efMul(halted, efSub(halted, one)));
  for (let i = 11; i < 26; i++) push(efMul(col[i], efSub(col[i], one)));
  push(efMul(isZero, efSub(isZero, one)));

  // Group B: 7 decode/ROM/read checks
  const op32 = efMul(col[19], col[18]);
  push(efMul(op32, col[16]));
  push(efMul(op32, col[17]));

  const pcBits = efAdd(efAdd(col[11], efScale(col[12], 2n)), efAdd(efAdd(efScale(col[13], 4n), efScale(col[14], 8n)), efScale(col[15], 16n)));
  push(efSub(pc, pcBits));
  const opVal = efAdd(efAdd(col[16], efScale(col[17], 2n)), efAdd(efScale(col[18], 4n), efScale(col[19], 8n)));
  const dstVal = efAdd(efAdd(col[20], efScale(col[21], 2n)), efScale(col[22], 4n));
  const srcVal = efAdd(efAdd(col[23], efScale(col[24], 2n)), efScale(col[25], 4n));
  const ctlWord = efAdd(opVal, efAdd(efScale(dstVal, 16n), efScale(srcVal, 128n)));
  push(efSub(ctlWord, progCtlV));
  push(efSub(imm, progImmV));
  push(efSub(valDst, muxDst));
  push(efSub(valSrc, muxSrc));

  // Group C: 11 opcode checks
  push(efMul(halted, efSub(one, isOp[OP_HALT])));
  const tMix = efAdd(efAdd(valDst, valSrc), imm);
  const isKeep = efAdd(efAdd(isOp[OP_HALT], isOp[OP_JNZ]), isOp[OP_ASSERT_Z]);
  let alu = efMul(isKeep, efSub(res, valDst));
  alu = efAdd(alu, efMul(isOp[OP_ADD], efSub(efSub(res, valDst), valSrc)));
  alu = efAdd(alu, efMul(isOp[OP_SUB], efAdd(efSub(res, valDst), valSrc)));
  alu = efAdd(alu, efMul(isOp[OP_MUL], efSub(res, efMul(valDst, valSrc))));
  alu = efAdd(alu, efMul(isOp[OP_ADDI], efSub(efSub(res, valDst), imm)));
  alu = efAdd(alu, efMul(isOp[OP_MOV], efSub(res, valSrc)));
  alu = efAdd(alu, efMul(isOp[OP_MOVI], efSub(res, imm)));
  alu = efAdd(alu, efMul(isOp[OP_EQZ], efSub(res, isZero)));
  alu = efAdd(alu, efMul(isOp[OP_MIX], efSub(efSub(res, efMul(efSq(aux), tMix)), valDst)));
  push(alu);

  const isZop = efAdd(isOp[OP_EQZ], isOp[OP_JNZ]);
  push(efMul(efMul(isZop, valSrc), isZero));
  push(efMul(isZop, efSub(efMul(valSrc, aux), efSub(one, isZero))));
  push(efMul(isOp[OP_ASSERT_Z], valSrc));

  const dShr = efSub(valSrc, efScale(res, 4n));
  push(efMul(isOp[OP_SHR2], efSub(aux, efMul(dShr, efSub(dShr, one)))));
  push(efMul(efMul(efMul(isOp[OP_SHR2], aux), efSub(dShr, efFromBase(2n))), efSub(dShr, efFromBase(3n))));

  const t3 = efMul(efSq(tMix), tMix);
  push(efMul(isOp[OP_MIX], efSub(aux, t3)));

  const usesAux = efAdd(efAdd(isZop, isOp[OP_SHR2]), isOp[OP_MIX]);
  push(efMul(efSub(one, usesAux), aux));
  push(efMul(efSub(one, isZop), isZero));
  push(efMul(isZero, aux));

  // Group D: 11 state transitions gated by notLast
  for (let k = 0; k < 8; k++) {
    const target = efAdd(col[k], efMul(isDst[k], efSub(res, col[k])));
    push(efMul(notLast, efSub(next[k], target)));
  }
  const pcPlus1 = efAdd(pc, one);
  const pcTarget = efAdd(efSub(pcPlus1, isOp[OP_HALT]), efMul(efMul(isOp[OP_JNZ], efSub(one, isZero)), efSub(imm, pcPlus1)));
  push(efMul(notLast, efSub(next[8], pcTarget)));
  push(efMul(notLast, efSub(next[9], efAdd(clk, one))));
  push(efMul(notLast, efSub(next[10], isOp[OP_HALT])));

  // Group E: 16 boundary constraints
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSub(col[k], efFromBase(stateIn[k]))));
  for (let k = 4; k < 8; k++) push(efMul(isFirst, col[k]));
  push(efMul(isFirst, pc));
  push(efMul(isFirst, clk));
  push(efMul(isFirst, halted));
  for (let k = 0; k < 4; k++) push(efMul(isLast, efSub(col[k], efFromBase(stateOut[k]))));
  push(efMul(isLast, efSub(one, isOp[OP_HALT])));

  return efMul(isWit, acc);
}

export function parseInnerChal(buf) {
  let off = 0;
  const takeF = () => { const v = readU64le(buf, off); off += 8; return v; };
  const takeEF = () => { const v = readEF(buf, off); off += 24; return v; };
  const rt0_in = Array.from({length: 5}, takeF);
  const rt1_in = Array.from({length: 5}, takeF);
  const a_final_in = Array.from({length: FINAL_LEN_IN}, takeEF);
  const alphas_0 = Array.from({length: K0_IN}, takeEF);
  const alphas_1 = Array.from({length: K1_IN}, takeEF);
  const alphas_fin = Array.from({length: M_FINAL_IN}, takeEF);
  const ood_z1 = takeEF();
  const ood_y1 = takeEF();
  const gamma_0 = takeEF();
  const sum_s0 = takeEF();
  const sum_w0 = takeEF();
  const sum_s1 = takeEF();
  const sum_w1 = takeEF();
  const r_zc = Array.from({length: IN_LOG_ROWS}, takeEF);
  const r_sh = Array.from({length: IN_LOG_ROWS}, takeEF);
  const alpha_air = takeEF();
  const gamma_col = takeEF();
  const beta_sh = takeEF();
  const eta = takeEF();
  const rho_zc = takeEF();
  const rho_sh = takeEF();
  const pad = Array.from({length: 4}, takeF);
  const q0_idx = Array.from({length: Q0_IN}, () => Number(takeF()));
  const q1_idx = Array.from({length: Q1_IN}, () => Number(takeF()));
  const col_eval = Array.from({length: IN_N_COLS}, takeEF);
  const next_eval = Array.from({length: IN_N_NEXT}, takeEF);
  if (off !== buf.length) throw new Error(`parseInnerChal: read ${off} != ${buf.length}`);
  return {
    rt0_in, rt1_in, a_final_in, alphas_0, alphas_1, alphas_fin,
    ood_z1, ood_y1, gamma_0, sum_s0, sum_w0, sum_s1, sum_w1,
    r_zc, r_sh, alpha_air, gamma_col, beta_sh, eta, rho_zc, rho_sh, pad,
    q0_idx, q1_idx, col_eval, next_eval,
  };
}

// Compute the 7 inner-public EF scalars (168 B AUX_INPUB):
//   [airEvalPub, tShiftPub, w0Pub, wOodPub, fFinPub, sigColPub, sigNextPub]
export function computeInPub7JS(prog320, pub96, innerChalBytes) {
  const ch = parseInnerChal(innerChalBytes);
  const progCtl = Array.from({length: PROG_LEN}, (_, k) => BigInt(readU16le(prog320, 2 * k)));
  const progImm = Array.from({length: PROG_LEN}, (_, k) => readU64le(prog320, 64 + 8 * k));
  const stateIn = Array.from({length: 4}, (_, k) => readU64le(pub96, 32 + 8 * k));
  const stateOut = Array.from({length: 4}, (_, k) => readU64le(pub96, 64 + 8 * k));

  const airEvalPub = evalMinivmAirJS(ch.r_zc, ch.col_eval, ch.next_eval, progCtl, progImm, stateIn, stateOut, ch.alpha_air);
  const tShiftPub = evalShiftTInner(ch.r_zc, ch.r_sh);
  const zFullIn = [...ch.alphas_0, ...ch.alphas_1, ...ch.alphas_fin];
  const w0Pub = evalW0Minivm(zFullIn, ch.r_zc, ch.r_sh, ch.gamma_col, ch.beta_sh, ch.eta);
  const wOodPub = efMul(ch.gamma_0, evalEqJS(powVecEF(ch.ood_z1, M1_IN), zFullIn.slice(K0_IN)));
  const fFinPub = evalMonoMleInner(ch.a_final_in, ch.alphas_fin);

  // Reverse Horner matches sum_{c=0}^{n-1} gamma^c * v[c]
  let sigColPub = efZero();
  for (let c = IN_N_COLS - 1; c >= 0; c--) sigColPub = efAdd(efMul(sigColPub, ch.gamma_col), ch.col_eval[c]);
  let sigNextPub = efZero();
  for (let j = IN_N_NEXT - 1; j >= 0; j--) sigNextPub = efAdd(efMul(sigNextPub, ch.beta_sh), ch.next_eval[j]);

  const sumW0Pub = ch.sum_w0;
  const clExpectedPub = efMul(fFinPub, efAdd(efAdd(w0Pub, wOodPub), ch.sum_w0));

  return {airEvalPub, tShiftPub, w0Pub, wOodPub, fFinPub, sigColPub, sigNextPub, sumW0Pub, clExpectedPub};
}

function foldHalfE3(vals, y, alphas, kTop, halfIdx) {
  let cur = vals.slice();
  for (let s = 0; s < 4; s++) {
    const pairs = 1 << (3 - s);
    const wInv = fInv(twoAdicGen(kTop - s));
    const halfAs = e3ScaleEF(e3ScaleF(alphas[s], INV_2), y[s]);
    const next = Array.from({length: 16}, e3Zero);
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = e3ScaleF(e3Add(v0, v1), INV_2);
      const diff = e3Sub(v0, v1);
      const mGlob = halfIdx * pairs + m;
      const rot = fPow(wInv, bitrev(mGlob, kTop - 1 - s));
      next[m] = e3Add(sumH, e3Mul(halfAs, e3ScaleF(diff, rot)));
    }
    cur = next;
  }
  return cur[0];
}

function foldT0MergedE3(s0, s1, s2, d0, d1, y, alphas0) {
  const a4 = alphas0.slice(0, 4);
  const y4 = y.slice(0, 4);
  const halfA4 = e3ScaleEF(e3ScaleF(alphas0[4], INV_2), y[4]);
  const c4_0 = e3Add(e3FromF(INV_2), halfA4);
  const c4_1 = e3Sub(e3FromF(INV_2), halfA4);
  const v0 = Array.from({length: 16}, e3Zero);
  for (let i = 0; i < 15; i++) v0[i] = e3FromOuter(efMul(s0, d0[i]));
  v0[15] = e3FromOuter(efMul(s1, d1[0]));
  const v1 = Array.from({length: 16}, e3Zero);
  for (let i = 0; i < 14; i++) v1[i] = e3FromOuter(efMul(s1, d1[1 + i]));
  v1[14] = e3FromOuter(efMul(s2, d1[0]));
  v1[15] = e3FromOuter(efMul(s2, d1[1]));
  return e3Add(
    e3Mul(c4_0, foldHalfE3(v0, y4, a4, K0_IN, 0)),
    e3Mul(c4_1, foldHalfE3(v1, y4, a4, K0_IN, 1)),
  );
}

function foldT1MergedE3(s0, s1, s2, s3, dCur, dMe, y4, alphas1) {
  const v = Array.from({length: 16}, e3Zero);
  for (let k = 0; k < 5; k++) {
    v[k] = e3ScaleEF(e3FromSlice(dCur, 3 * k), s0);
    v[5 + k] = e3ScaleEF(e3FromSlice(dMe, 3 * k), s1);
    v[10 + k] = e3ScaleEF(e3FromSlice(dMe, 3 * k), s2);
  }
  v[15] = e3ScaleEF(e3FromSlice(dMe, 0), efNeg(s3));
  return foldHalfE3(v, y4, alphas1, K1_IN, 0);
}

function evalEqE3(a, b) {
  let acc = e3One();
  for (let i = 0; i < a.length; i++) {
    const term = e3Add(e3Mul(a[i], b[i]), e3Mul(e3Sub(e3One(), a[i]), e3Sub(e3One(), b[i])));
    acc = e3Mul(acc, term);
  }
  return acc;
}

function evalPermSelectors(eq5, eq8) {
  const full = Array.from({length: 8}, efZero);
  const part = [efZero(), efZero()];
  let bT01 = efZero();
  for (let b = BLK_T01_START; b < BLK_T01_START + BLK_T01_COUNT; b++) bT01 = efAdd(bT01, eq5[b]);
  const loFull01 = Array.from({length: 8}, efZero);
  const loPart01 = [efZero(), efZero()];
  for (const st of [...T0_PERM_STARTS, ...T1_PERM_STARTS]) {
    for (let r = 0; r < 4; r++) {
      loFull01[r] = efAdd(loFull01[r], eq8[st + r]);
      loFull01[4 + r] = efAdd(loFull01[4 + r], eq8[st + 6 + r]);
    }
    loPart01[0] = efAdd(loPart01[0], eq8[st + 4]);
    loPart01[1] = efAdd(loPart01[1], eq8[st + 5]);
  }
  for (let r = 0; r < 8; r++) full[r] = efAdd(full[r], efMul(bT01, loFull01[r]));
  part[0] = efAdd(part[0], efMul(bT01, loPart01[0]));
  part[1] = efAdd(part[1], efMul(bT01, loPart01[1]));

  let bT00 = efZero();
  for (let b = BLK_T00_START; b < BLK_T00_START + BLK_T00_COUNT; b++) bT00 = efAdd(bT00, eq5[b]);
  const loFull00 = Array.from({length: 8}, efZero);
  const loPart00 = [efZero(), efZero()];
  for (const base of [0, 128]) {
    for (const st0 of T0_PERM_STARTS) {
      const st = base + st0;
      for (let r = 0; r < 4; r++) {
        loFull00[r] = efAdd(loFull00[r], eq8[st + r]);
        loFull00[4 + r] = efAdd(loFull00[4 + r], eq8[st + 6 + r]);
      }
      loPart00[0] = efAdd(loPart00[0], eq8[st + 4]);
      loPart00[1] = efAdd(loPart00[1], eq8[st + 5]);
    }
  }
  for (let r = 0; r < 8; r++) full[r] = efAdd(full[r], efMul(bT00, loFull00[r]));
  part[0] = efAdd(part[0], efMul(bT00, loPart00[0]));
  part[1] = efAdd(part[1], efMul(bT00, loPart00[1]));

  const trLoFull = Array.from({length: 5}, () => Array.from({length: 8}, efZero));
  const trLoPart = Array.from({length: 5}, () => [efZero(), efZero()]);
  for (const st of TR_PERM_ROW) {
    const bOff = (st >> 8) - 20, off = st & 255;
    for (let r = 0; r < 4; r++) {
      trLoFull[bOff][r] = efAdd(trLoFull[bOff][r], eq8[off + r]);
      trLoFull[bOff][4 + r] = efAdd(trLoFull[bOff][4 + r], eq8[off + 6 + r]);
    }
    trLoPart[bOff][0] = efAdd(trLoPart[bOff][0], eq8[off + 4]);
    trLoPart[bOff][1] = efAdd(trLoPart[bOff][1], eq8[off + 5]);
  }
  for (let bOff = 0; bOff < 5; bOff++) {
    const bv = eq5[20 + bOff];
    for (let r = 0; r < 8; r++) full[r] = efAdd(full[r], efMul(bv, trLoFull[bOff][r]));
    part[0] = efAdd(part[0], efMul(bv, trLoPart[bOff][0]));
    part[1] = efAdd(part[1], efMul(bv, trLoPart[bOff][1]));
  }
  return {full, part};
}

export function evalOuterAirPartsJS(rRow, cur, next, prog320, pub96, ctxBytes32, innerChalBytes, alpha, innerCfg = INNER_PROD_CFG) {
  const ch = parseInnerChal(innerChalBytes);
  const inpub = computeInPub7JS(prog320, pub96, innerChalBytes);
  const stateIn = Array.from({length: 4}, (_, k) => readU64le(pub96, 32 + 8 * k));
  const stateOut = Array.from({length: 4}, (_, k) => readU64le(pub96, 64 + 8 * k));
  const ctxLanes = Array.from({length: 4}, (_, k) => readU64le(ctxBytes32, 8 * k));
  const stmt = [
    ...Array.from({length: 8}, (_, k) => BigInt(readU32le(pub96, 4 * k))),
    ...stateIn, ...stateOut, ...ctxLanes,
  ];
  const header = [
    13n, 10n, 5n, 4n, 23n, 17n,
    BigInt(innerCfg.foldPow[0]), BigInt(innerCfg.foldPow[1]),
    BigInt(innerCfg.queryPow[0]), BigInt(innerCfg.queryPow[1]),
  ];

  const tabY0 = limbPowTables(fInv(twoAdicGen(23)));
  const tabU18 = limbPowTables(twoAdicGen(18));
  const tabY1 = limbPowTables(fInv(twoAdicGen(22)));

  const gamma0 = e3FromInner(ch.gamma_0);
  const gamma0Sq = e3Sq(gamma0);
  const sumS0 = e3FromInner(ch.sum_s0);
  const sumW0 = e3FromInner(ch.sum_w0);
  const alphas0 = ch.alphas_0.map(e3FromInner);
  const alphas1 = ch.alphas_1.map(e3FromInner);
  const alphasFin = ch.alphas_fin.map(e3FromInner);

  const airEvalPub = e3FromInner(inpub.airEvalPub);
  const tShiftPub = e3FromInner(inpub.tShiftPub);
  const w0Pub = e3FromInner(inpub.w0Pub);
  const wOodPub = e3FromInner(inpub.wOodPub);
  const fFinPub = e3FromInner(inpub.fFinPub);
  const sigColPub = e3FromInner(inpub.sigColPub);
  const sigNextPub = e3FromInner(inpub.sigNextPub);
  const sumW0Pub = e3FromInner(inpub.sumW0Pub);
  const clExpectedPub = e3FromInner(inpub.clExpectedPub);

  const eq8 = expandEqBits(rRow.slice(0, 8));
  const eq5 = expandEqBits(rRow.slice(8, 13));
  const at = (r) => efMul(eq5[r >> 8], eq8[r & 255]);
  let bT01 = efZero();
  for (let b = BLK_T01_START; b < BLK_T01_START + BLK_T01_COUNT; b++) bT01 = efAdd(bT01, eq5[b]);
  let bT00 = efZero();
  for (let b = BLK_T00_START; b < BLK_T00_START + BLK_T00_COUNT; b++) bT00 = efAdd(bT00, eq5[b]);
  const selT0Off = (o) => efAdd(efMul(bT01, eq8[o]), efMul(bT00, efAdd(eq8[o], eq8[128 + o])));

  const meFull = cur.slice(32, 52);
  applyMeEF(meFull);
  const rawIn = applyMeInvEF(next.slice(0, T));
  const dMe = Array.from({length: 15}, (_, i) => efSub(rawIn[i], meFull[i]));
  const dCur = Array.from({length: 15}, (_, i) => efSub(rawIn[i], cur[i]));

  const makeAcc = () => {
    const a = {val: efZero(), count: 0};
    a.push = (c) => { a.val = efAdd(efMul(a.val, alpha), c); a.count++; };
    a.pushE3 = (sel, diff) => { a.push(efMul(sel, diff[0])); a.push(efMul(sel, diff[1])); a.push(efMul(sel, diff[2])); };
    return a;
  };

  // ========================================================================= PART A0 (63 pushes)
  const ca0 = makeAcc();
  {
    const ps = evalPermSelectors(eq5, eq8);
    for (let i = 0; i < T; i++) {
      let rcI = efZero();
      for (let r = 0; r < 8; r++) rcI = efAdd(rcI, efScale(ps.full[r], RC_FULL[r][i]));
      ca0.push(efSub(cur[32 + i], sbox7EF(efAdd(cur[i], rcI))));
    }
    const stPart = cur.slice(0, T);
    for (let k = 0; k < 11; k++) {
      const rcP = efAdd(efScale(ps.part[0], RC_INT[k]), efScale(ps.part[1], RC_INT[11 + k]));
      ca0.push(efSub(cur[52 + k], sbox7EF(efAdd(stPart[0], rcP))));
      stPart[0] = cur[52 + k];
      applyMiEF(stPart);
    }
    let isFullMid = efZero();
    for (let r = 0; r < 7; r++) isFullMid = efAdd(isFullMid, ps.full[r]);
    const isPartAny = efAdd(ps.part[0], ps.part[1]);
    const isPermMid = efAdd(isFullMid, isPartAny);
    for (let i = 0; i < T; i++) {
      ca0.push(efSub(efSub(efMul(isPermMid, next[i]), efMul(isFullMid, meFull[i])), efMul(isPartAny, stPart[i])));
    }
    for (let c = 20; c < 29; c++) {
      ca0.push(efMul(isPermMid, efSub(next[c], cur[c])));
    }
    let loPreMk01 = efZero();
    for (const o of [...T0_MERKLE_LOAD_OFFS, ...T1_MERKLE_LOAD_OFFS]) loPreMk01 = efAdd(loPreMk01, eq8[o - 1]);
    let loPreMk00 = efZero();
    for (const base of [0, 128]) for (const o of T0_MERKLE_LOAD_OFFS) loPreMk00 = efAdd(loPreMk00, eq8[base + o - 1]);
    const pres2932 = efSub(isPermMid, efAdd(efMul(bT01, loPreMk01), efMul(bT00, loPreMk00)));
    for (let c = 29; c < 32; c++) {
      ca0.push(efMul(pres2932, efSub(next[c], cur[c])));
    }
  }

  // ========================================================================= PART A1a (46) & A1b (58)
  const ca1a = makeAcc();
  const ca1b = makeAcc();
  {
    const nSel = Array.from({length: 32}, efZero);
    const nRhs = Array.from({length: 32}, efZero);
    let capCurSel = efZero(), capMeSel = efZero();
    const dmeZeroSel = Array.from({length: 15}, efZero);

    const sT00 = selT0Off(0);
    const sT10 = efMul(bT01, eq8[122]);
    let sSw0 = efZero(), sSw1 = efZero(), sSw2 = efZero(), sSw3 = efZero();
    let selT01IdxVal = efZero();
    for (let b = 0; b < BLK_T01_COUNT; b++) {
      const eb = eq5[BLK_T01_START + b];
      selT01IdxVal = efAdd(selT01IdxVal, efScale(efMul(eb, eq8[0]), BigInt(ch.q0_idx[Q0_IN - 1 - b])));
      selT01IdxVal = efAdd(selT01IdxVal, efScale(efMul(eb, eq8[122]), BigInt(ch.q1_idx[b])));
    }
    for (let k = 0; k < BLK_T00_COUNT; k++) {
      const bk = eq5[BLK_T00_START + k];
      selT01IdxVal = efAdd(selT01IdxVal, efScale(efMul(bk, eq8[0]), BigInt(ch.q0_idx[5 - 2 * k])));
      selT01IdxVal = efAdd(selT01IdxVal, efScale(efMul(bk, eq8[128]), BigInt(ch.q0_idx[4 - 2 * k])));
    }
    for (let step = 0; step < Q0_IN; step++) {
      const r0 = ROW_SUM_W0 + 4 * step;
      const sr0 = at(r0);
      sSw0 = efAdd(sSw0, sr0);
      sSw1 = efAdd(sSw1, at(r0 + 1));
      sSw2 = efAdd(sSw2, at(r0 + 2));
      sSw3 = efAdd(sSw3, at(r0 + 3));
      selT01IdxVal = efAdd(selT01IdxVal, efScale(sr0, BigInt(ch.q0_idx[Q0_IN - 1 - step])));
    }
    const sU18 = efAdd(sT10, sSw0);
    const sSt01 = efAdd(sT00, sU18);
    const sSt01Orig = efAdd(sT00, sT10);
    const d2Arr = new Array(9), d3Arr = new Array(9);
    let idxRecomp = efZero(), p4 = 1n;
    for (let k = 0; k < 9; k++) {
      const dk = cur[k], d2 = efSq(dk), d3 = efMul(d2, dk), d4 = efSq(d2);
      d2Arr[k] = d2; d3Arr[k] = d3;
      const q4 = efSub(efAdd(efSub(d4, efScale(d3, 6n)), efScale(d2, 11n)), efScale(dk, 6n));
      ca1a.push(efMul(sSt01, q4));
      idxRecomp = efAdd(idxRecomp, efScale(dk, p4));
      p4 = fMul(p4, 4n);
    }
    ca1a.push(efSub(efMul(sSt01, idxRecomp), selT01IdxVal));
    nSel[28] = efAdd(nSel[28], sSt01Orig);
    nRhs[28] = efAdd(nRhs[28], efMul(sSt01Orig, idxRecomp));

    let prevY0 = mux4Mono(cur[0], d2Arr[0], d3Arr[0], tabY0[0]);
    let prevU18 = mux4Mono(cur[0], d2Arr[0], d3Arr[0], tabU18[0]);
    let prevY1 = mux4Mono(cur[0], d2Arr[0], d3Arr[0], tabY1[0]);
    for (let k = 1; k < 9; k++) {
      const fy0 = mux4Mono(cur[k], d2Arr[k], d3Arr[k], tabY0[k]);
      const fu18 = mux4Mono(cur[k], d2Arr[k], d3Arr[k], tabU18[k]);
      const fy1 = mux4Mono(cur[k], d2Arr[k], d3Arr[k], tabY1[k]);
      const cMid = cur[8 + k], cY1 = cur[16 + k];
      ca1a.push(efSub(efSub(efMul(sSt01, cMid), efMul(sT00, efMul(prevY0, fy0))), efMul(sU18, efMul(prevU18, fu18))));
      ca1a.push(efMul(sT10, efSub(cY1, efMul(prevY1, fy1))));
      prevY0 = cMid; prevU18 = cMid; prevY1 = cY1;
    }

    for (let j = 0; j < 5; j++) {
      nSel[20 + j] = efAdd(nSel[20 + j], sT00);
      nRhs[20 + j] = efAdd(nRhs[20 + j], efMul(sT00, cur[16 + j]));
    }
    const accMulG0 = e3Mul(e3FromSlice(cur, 25), gamma0);
    for (let c = 0; c < 3; c++) {
      nSel[25 + c] = efAdd(nSel[25 + c], sT00);
      nRhs[25 + c] = efAdd(nRhs[25 + c], efMul(sT00, accMulG0[c]));
    }
    for (let i = 0; i < T; i++) nSel[i] = efAdd(nSel[i], sT00);
    nRhs[15] = efAdd(nRhs[15], efScale(sT00, DOMAIN_LEAF));
    nRhs[16] = efAdd(nRhs[16], efScale(sT00, 34n));

    nSel[0] = efAdd(nSel[0], sT10); nRhs[0] = efAdd(nRhs[0], efMul(sT10, cur[16]));
    nSel[1] = efAdd(nSel[1], sT10); nRhs[1] = efAdd(nRhs[1], efMul(sT10, cur[24]));
    for (let c = 25; c < 28; c++) { nSel[c] = efAdd(nSel[c], sT10); nRhs[c] = efAdd(nRhs[c], efMul(sT10, cur[c])); }

    const sT11 = efMul(bT01, eq8[123]);
    const u = cur[0];
    ca1a.push(efMul(sT11, efSub(cur[2], efSq(u))));
    for (let k = 3; k < 16; k++) ca1a.push(efMul(sT11, efSub(cur[k], efMul(cur[k - 1], u))));
    const sY12 = efAdd(sT00, sT11);
    ca1a.push(efMul(sT11, efSub(cur[16], efSq(cur[1]))));
    ca1a.push(efMul(sY12, efSub(cur[17], efSq(cur[16]))));
    ca1a.push(efMul(sY12, efSub(cur[18], efSq(cur[17]))));
    ca1a.push(efMul(sT00, efSub(cur[19], efSq(cur[18]))));
    ca1a.push(efMul(sT00, efSub(cur[20], efSq(cur[19]))));

    let afEval = e3Add(e3FromInner(ch.a_final_in[0]), e3ScaleEF(e3FromInner(ch.a_final_in[1]), u));
    for (let k = 2; k < FINAL_LEN_IN; k++) afEval = e3Add(afEval, e3ScaleEF(e3FromInner(ch.a_final_in[k]), cur[k]));
    for (let c = 0; c < 3; c++) {
      nSel[29 + c] = efAdd(nSel[29 + c], sT11);
      nRhs[29 + c] = efSub(nRhs[29 + c], efMul(sT11, afEval[c]));
    }
    nSel[20] = efAdd(nSel[20], sT11); nRhs[20] = efAdd(nRhs[20], efMul(sT11, cur[1]));
    for (let j = 0; j < 3; j++) {
      nSel[21 + j] = efAdd(nSel[21 + j], sT11);
      nRhs[21 + j] = efAdd(nRhs[21 + j], efMul(sT11, cur[16 + j]));
    }
    for (let i = 0; i < T; i++) nSel[i] = efAdd(nSel[i], sT11);
    nRhs[15] = efAdd(nRhs[15], efScale(sT11, DOMAIN_LEAF));
    nRhs[16] = efAdd(nRhs[16], efScale(sT11, 50n));
    for (let c = 25; c < 29; c++) { nSel[c] = efAdd(nSel[c], sT11); nRhs[c] = efAdd(nRhs[c], efMul(sT11, cur[c])); }

    // T0_LEAF_0/1/2
    {
      const y5 = cur.slice(20, 25);
      const s0 = selT0Off(1), s1 = selT0Off(11), s2 = selT0Off(21);
      const s01 = efAdd(s0, s1), s012 = efAdd(s01, s2);
      capCurSel = efAdd(capCurSel, s0);
      capMeSel = efAdd(capMeSel, efAdd(s1, s2));
      for (let i = 4; i < 15; i++) dmeZeroSel[i] = efAdd(dmeZeroSel[i], s2);
      const foldT0 = foldT0MergedE3(s0, s1, s2, dCur, dMe, y5, alphas0);
      for (let c = 0; c < 3; c++) {
        nSel[25 + c] = efAdd(nSel[25 + c], s012);
        nRhs[25 + c] = efAdd(nRhs[25 + c], efAdd(efMul(s012, cur[25 + c]), foldT0[c]));
      }
      for (let c = 20; c < 25; c++) {
        nSel[c] = efAdd(nSel[c], s012);
        nRhs[c] = efAdd(nRhs[c], efMul(s01, cur[c]));
      }
      nSel[28] = efAdd(nSel[28], s012);
      nRhs[28] = efAdd(nRhs[28], efMul(s012, cur[28]));
    }

    // T1_LEAF_0/1/2/3
    {
      const y4 = cur.slice(20, 24);
      const s0 = efMul(bT01, eq8[124]), s1 = efMul(bT01, eq8[134]), s2 = efMul(bT01, eq8[144]), s3 = efMul(bT01, eq8[154]);
      const s012 = efAdd(efAdd(s0, s1), s2), s0123 = efAdd(s012, s3);
      capCurSel = efAdd(capCurSel, s0);
      capMeSel = efAdd(capMeSel, efAdd(efAdd(s1, s2), s3));
      for (let i = 5; i < 15; i++) dmeZeroSel[i] = efAdd(dmeZeroSel[i], s3);
      const foldT1 = foldT1MergedE3(s0, s1, s2, s3, dCur, dMe, y4, alphas1);
      const curW = efSub(s012, s3);
      for (let c = 0; c < 3; c++) {
        nSel[29 + c] = efAdd(nSel[29 + c], s012);
        nRhs[29 + c] = efAdd(nRhs[29 + c], efAdd(efMul(curW, cur[29 + c]), foldT1[c]));
      }
      for (let c = 20; c < 24; c++) {
        nSel[c] = efAdd(nSel[c], s0123);
        nRhs[c] = efAdd(nRhs[c], efMul(s012, cur[c]));
      }
      nSel[24] = efAdd(nSel[24], s3);
      for (let c = 25; c < 29; c++) {
        nSel[c] = efAdd(nSel[c], s0123);
        nRhs[c] = efAdd(nRhs[c], efMul(s0123, cur[c]));
      }
    }

    // T0_ROOT, T0_DONE, s_pad, T1_ROOT, Merkle
    {
      const sRt0 = selT0Off(121);
      const sRt1 = efMul(bT01, eq8[254]);
      let loMk01 = efZero();
      for (const o of [...T0_MERKLE_LOAD_OFFS, ...T1_MERKLE_LOAD_OFFS]) loMk01 = efAdd(loMk01, eq8[o]);
      let loMk00 = efZero();
      for (const base of [0, 128]) for (const o of T0_MERKLE_LOAD_OFFS) loMk00 = efAdd(loMk00, eq8[base + o]);
      const sMk = efAdd(efMul(bT01, loMk01), efMul(bT00, loMk00));

      ca1a.push(efSub(efMul(efAdd(efAdd(sT10, sRt0), sRt1), cur[28]), efMul(sT10, idxRecomp)));

      // ROW_SUM_W0 (33 pushes in Part A1a!)
      const sSwFirst = at(ROW_SUM_W0), sSwTerm = at(ROW_TERMINAL);
      const swFinDiff = e3Sub(e3Mul(e3FromSlice(cur, 25), gamma0Sq), sumW0);
      for (let c = 0; c < 3; c++) ca1a.push(efAdd(efMul(sSwFirst, cur[25 + c]), efMul(sSwTerm, swFinDiff[c])));
      for (let k = 1; k < 8; k++) ca1a.push(efMul(sSw1, efSub(cur[k], efSq(cur[k - 1]))));
      const z1 = [...alphas1, ...alphasFin];
      const eqF = (uEf, z) => {
        const ue = e3FromOuter(uEf);
        return e3Add(e3Mul(ue, z), e3Mul(e3Sub(e3One(), ue), e3Sub(e3One(), z)));
      };
      const p01R = e3Mul(eqF(cur[0], z1[0]), eqF(cur[1], z1[1]));
      const p23R = e3Mul(eqF(cur[2], z1[2]), eqF(cur[3], z1[3]));
      const p45R = e3Mul(eqF(cur[4], z1[4]), eqF(cur[5], z1[5]));
      const p67R = e3Mul(eqF(cur[6], z1[6]), eqF(cur[7], z1[7]));
      const c8 = e3FromSlice(cur, 8), c11 = e3FromSlice(cur, 11), c14 = e3FromSlice(cur, 14), c17 = e3FromSlice(cur, 17);
      const dP01 = e3Sub(c8, p01R), dP45 = e3Sub(c8, p45R);
      const dP23 = e3Sub(c11, p23R), dP67 = e3Sub(c11, p67R);
      const c8c11 = e3Mul(c8, c11);
      const dP0123 = e3Sub(c14, c8c11), dEq = e3Sub(c17, e3Mul(c14, c8c11));
      for (let c = 0; c < 3; c++) ca1a.push(efAdd(efMul(sSw1, dP01[c]), efMul(sSw2, dP45[c])));
      for (let c = 0; c < 3; c++) ca1a.push(efAdd(efMul(sSw1, dP23[c]), efMul(sSw2, dP67[c])));
      for (let c = 0; c < 3; c++) ca1a.push(efAdd(efMul(sSw1, dP0123[c]), efMul(sSw2, dEq[c])));
      ca1a.push(efSub(efSub(efMul(efAdd(sSw0, sSw1), next[0]), efMul(sSw0, cur[16])), efMul(sSw1, cur[0])));
      for (let k = 1; k < 8; k++) ca1a.push(efMul(sSw1, efSub(next[k], cur[k])));
      for (let c = 0; c < 3; c++) ca1a.push(efMul(sSw1, efSub(next[14 + c], cur[14 + c])));
      const accSwNext = e3Add(e3Mul(e3FromSlice(cur, 25), gamma0), c17);
      const sSwPres = efAdd(efAdd(sSw0, sSw1), sSw3);
      const sSwAll = efAdd(sSwPres, sSw2);
      for (let c = 0; c < 3; c++) {
        ca1a.push(efSub(efSub(efMul(sSwAll, next[25 + c]), efMul(sSwPres, cur[25 + c])), efMul(sSw2, accSwNext[c])));
      }

      const sRow0 = at(0), sT0Done = at((BLK_T00_START + 2) * 256 + 249);
      const accFinDiff = e3Sub(e3Mul(e3FromSlice(cur, 25), gamma0Sq), sumS0);
      for (let c = 0; c < 3; c++) ca1b.push(efAdd(efMul(sRow0, cur[25 + c]), efMul(sT0Done, accFinDiff[c])));

      const b0 = cur[29], b1 = cur[30];
      ca1b.push(efMul(sMk, efMul(b0, efSub(b0, efOne()))));
      ca1b.push(efMul(sMk, efMul(b1, efSub(b1, efOne()))));
      nSel[28] = efAdd(nSel[28], sMk);
      nRhs[28] = efAdd(nRhs[28], efMul(sMk, efScale(efSub(efSub(cur[28], b0), efAdd(b1, b1)), INV_4)));

      const m11 = efMul(b0, b1), m10 = efSub(b0, m11), m01 = efSub(b1, m11), m00 = efSub(efSub(efOne(), b0), m01);
      const sRtAll = efAdd(efAdd(sRt0, sRt1), sMk);
      for (let i = 0; i < 5; i++) {
        const chosenI = efAdd(
          efAdd(efMul(m00, rawIn[i]), efMul(m10, rawIn[5 + i])),
          efAdd(efMul(m01, rawIn[10 + i]), efMul(m11, rawIn[15 + i])),
        );
        const parentI = efAdd(meFull[i], cur[20 + i]);
        ca1b.push(efSub(efSub(efSub(efMul(sRtAll, parentI), efScale(sRt0, ch.rt0_in[i])), efScale(sRt1, ch.rt1_in[i])), efMul(sMk, chosenI)));
        nSel[20 + i] = efAdd(nSel[20 + i], sMk);
        nRhs[20 + i] = efAdd(nRhs[20 + i], efMul(sMk, rawIn[i]));
      }

      let loPad00 = efZero();
      for (let o = 122; o < 128; o++) loPad00 = efAdd(loPad00, eq8[o]);
      for (let o = 250; o < 256; o++) loPad00 = efAdd(loPad00, eq8[o]);
      const sPad = efSub(efAdd(efMul(bT01, eq8[255]), efMul(bT00, loPad00)), at((BLK_T00_START + 2) * 256 + 255));
      const sAccPres = efAdd(efAdd(sRt0, sPad), efAdd(sRt1, sMk));
      for (let c = 25; c < 28; c++) {
        nSel[c] = efAdd(nSel[c], sAccPres);
        nRhs[c] = efAdd(nRhs[c], efMul(sAccPres, cur[c]));
      }
    }

    for (let i = 0; i < 32; i++) ca1b.push(efSub(efMul(nSel[i], next[i]), nRhs[i]));
    const capAll = efAdd(capCurSel, capMeSel);
    for (let i = 15; i < T; i++) ca1b.push(efSub(efSub(efMul(capAll, rawIn[i]), efMul(capCurSel, cur[i])), efMul(capMeSel, meFull[i])));
    for (let i = 4; i < 15; i++) ca1b.push(efMul(dmeZeroSel[i], dMe[i]));
  }

  // ========================================================================= PART B0a (67) & B0b (35)
  const cb0a = makeAcc();
  const cb0b = makeAcc();
  {
    const sTrP0 = at(ROW_TR_BASE);
    const permExit = (prevP) => at(TR_PERM_ROW[prevP] + 9);
    const trAbsorbRowP1 = (p) => {
      if (p === 0) return ROW_TR_BASE;
      return hasPostPowOrQchk(p - 1) ? TR_PERM_ROW[p] - 1 : TR_PERM_ROW[p - 1] + 9;
    };

    const nSel = Array.from({length: 32}, efZero);
    const nRhs = Array.from({length: 32}, efZero);
    const dmeSel = Array.from({length: 15}, efZero);
    const dmeRhs = Array.from({length: 15}, efZero);
    const dcurSel = Array.from({length: 15}, efZero);
    const dcurRhs = Array.from({length: 15}, efZero);
    const meSel = Array.from({length: 12}, efZero);
    const meRhs = Array.from({length: 12}, efZero);

    for (let i = 0; i < T; i++) {
      const rhsP0 = i < 4 ? efScale(sTrP0, DOMAIN_FS_IN[i]) : efZero();
      cb0a.push(efSub(efMul(sTrP0, cur[i]), rhsP0));
    }
    for (let i = 0; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], sTrP0);
    let sCapMe = efZero(), sCapCur = efZero();
    for (let p = 1; p < 57; p++) {
      if (hasPostPowOrQchk(p - 1)) sCapCur = efAdd(sCapCur, at(TR_PERM_ROW[p] - 1));
      else sCapMe = efAdd(sCapMe, at(TR_PERM_ROW[p - 1] + 9));
    }
    const capAll = efAdd(efAdd(sCapMe, sCapCur), sTrP0);
    for (let i = 15; i < T; i++) cb0a.push(efSub(efSub(efMul(capAll, rawIn[i]), efMul(sCapCur, cur[i])), efMul(sCapMe, meFull[i])));

    const sP1 = permExit(0);
    for (let i = 0; i < 10; i++) { dmeSel[i] = efAdd(dmeSel[i], sP1); dmeRhs[i] = efAdd(dmeRhs[i], efScale(sP1, header[i])); }
    for (let i = 0; i < 5; i++) { dmeSel[10 + i] = efAdd(dmeSel[10 + i], sP1); dmeRhs[10 + i] = efAdd(dmeRhs[10 + i], efScale(sP1, stmt[i])); }
    const sP2 = permExit(1);
    for (let i = 0; i < 15; i++) { dmeSel[i] = efAdd(dmeSel[i], sP2); dmeRhs[i] = efAdd(dmeRhs[i], efScale(sP2, stmt[5 + i])); }
    const sP3 = permExit(2);
    for (let i = 0; i < 5; i++) { dmeSel[i] = efAdd(dmeSel[i], sP3); dmeRhs[i] = efAdd(dmeRhs[i], efScale(sP3, ch.rt0_in[i])); }
    for (let i = 8; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sP3);
    const sP4 = permExit(3);
    for (let c = 0; c < 3; c++) { meSel[c] = efAdd(meSel[c], sP4); meRhs[c] = efAdd(meRhs[c], efScale(sP4, ch.alpha_air[c])); }
    for (let i = 0; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sP4);
    const sP5 = permExit(4);
    for (let c = 0; c < 3; c++) { meSel[6 + c] = efAdd(meSel[6 + c], sP5); meRhs[6 + c] = efAdd(meRhs[6 + c], efScale(sP5, ch.rho_zc[c])); }
    let sZcbPad = efZero();
    for (let round = 0; round < IN_LOG_ROWS; round++) {
      sZcbPad = efAdd(sZcbPad, permExit(5 + 2 * round));
      const sEx = permExit(6 + 2 * round);
      for (let c = 0; c < 3; c++) { meSel[c] = efAdd(meSel[c], sEx); meRhs[c] = efAdd(meRhs[c], efScale(sEx, ch.r_zc[round][c])); }
    }
    for (let i = 9; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sZcbPad);
    const sP27Ex = permExit(27);
    for (let c = 0; c < 3; c++) {
      meSel[c] = efAdd(meSel[c], sP27Ex); meRhs[c] = efAdd(meRhs[c], efScale(sP27Ex, ch.beta_sh[c]));
      meSel[3 + c] = efAdd(meSel[3 + c], sP27Ex); meRhs[3 + c] = efAdd(meRhs[3 + c], efScale(sP27Ex, ch.rho_sh[c]));
    }

    // Sec 7a
    {
      const rhoZc = e3FromInner(ch.rho_zc), rhoSh = e3FromInner(ch.rho_sh);
      const eta = e3FromInner(ch.eta);
      const eta2 = e3Sq(eta), eta3 = e3Mul(eta2, eta), eta4 = e3Mul(eta3, eta), eta5 = e3Mul(eta4, eta);

      let sCopyC20_29 = efZero();
      for (let p = 0; p < 34; p++) {
        for (let off = 10; off < 16; off++) sCopyC20_29 = efAdd(sCopyC20_29, at(TR_PERM_ROW[p] + off));
      }
      let sPresEq = sCopyC20_29;
      for (let p = 6; p < 25; p++) sPresEq = efAdd(sPresEq, at(TR_PERM_ROW[p - 1] + 9));
      for (let c = 20; c < 23; c++) { nSel[c] = efAdd(nSel[c], sPresEq); nRhs[c] = efAdd(nRhs[c], efMul(sPresEq, cur[c])); }
      let sPresZc = efAdd(sCopyC20_29, efAdd(at(TR_PERM_ROW[3] + 9), at(TR_PERM_ROW[25] + 9)));
      for (let p = 19; p < 25; p++) sPresZc = efAdd(sPresZc, at(TR_PERM_ROW[p - 1] + 9));
      for (let c = 23; c < 26; c++) { nSel[c] = efAdd(nSel[c], sPresZc); nRhs[c] = efAdd(nRhs[c], efMul(sPresZc, cur[c])); }
      let sPresWa = efAdd(sCopyC20_29, at(TR_PERM_ROW[25] + 9));
      for (let p = 4; p < 25; p++) sPresWa = efAdd(sPresWa, at(TR_PERM_ROW[p - 1] + 9));
      for (let p = 28; p < 35; p++) sPresWa = efAdd(sPresWa, at(TR_PERM_ROW[p - 1] + 9));
      for (let c = 26; c < 29; c++) { nSel[c] = efAdd(nSel[c], sPresWa); nRhs[c] = efAdd(nRhs[c], efMul(sPresWa, cur[c])); }

      const s3 = at(TR_PERM_ROW[2] + 9);
      const hZc = e3FromSlice(dMe, 5);
      const r3Zc = e3Mul(rhoZc, hZc), r3Wa = e3Mul(eta2, hZc);
      for (let c = 0; c < 3; c++) {
        nSel[23 + c] = efAdd(nSel[23 + c], s3); nRhs[23 + c] = efAdd(nRhs[23 + c], efMul(s3, r3Zc[c]));
        nSel[26 + c] = efAdd(nSel[26 + c], s3); nRhs[26 + c] = efAdd(nRhs[26 + c], efMul(s3, r3Wa[c]));
      }
      const s4 = at(TR_PERM_ROW[3] + 9);
      const eq04 = evalEqE3(
        [e3FromSlice(meFull, 3), e3FromSlice(meFull, 6), e3FromSlice(meFull, 9), e3FromSlice(meFull, 12)],
        [0, 1, 2, 3].map((i) => e3FromInner(ch.r_zc[i])),
      );
      for (let c = 0; c < 3; c++) { nSel[20 + c] = efAdd(nSel[20 + c], s4); nRhs[20 + c] = efAdd(nRhs[20 + c], efMul(s4, eq04[c])); }
      const s5 = at(TR_PERM_ROW[4] + 9);
      const eqFull = e3Mul(e3FromSlice(cur, 20), evalEqE3(
        [e3FromSlice(meFull, 0), e3FromSlice(meFull, 3)],
        [e3FromInner(ch.r_zc[4]), e3FromInner(ch.r_zc[5])],
      ));
      for (let c = 0; c < 3; c++) { nSel[20 + c] = efAdd(nSel[20 + c], s5); nRhs[20 + c] = efAdd(nRhs[20 + c], efMul(s5, eqFull[c])); }

      const zcC = e3FromSlice(cur, 23), shC = e3FromSlice(cur, 20), waC = e3FromSlice(cur, 26), clC = e3FromSlice(cur, 29);

      for (let round = 0; round < IN_LOG_ROWS; round++) {
        const r = e3FromInner(ch.r_zc[round]);
        const rp = [e3One()]; for (let d = 1; d < 9; d++) rp.push(e3Mul(rp[d - 1], r));
        const sa = at(TR_PERM_ROW[4 + 2 * round] + 9), sb = at(TR_PERM_ROW[5 + 2 * round] + 9);
        let updA = e3Add(e3Mul(r, zcC), e3Mul(e3Sub(e3One(), e3Add(r, r)), e3FromSlice(dMe, 0)));
        updA = e3Add(updA, e3Mul(e3Sub(rp[2], r), e3FromSlice(dMe, 3)));
        updA = e3Add(updA, e3Mul(e3Sub(rp[3], r), e3FromSlice(dMe, 6)));
        updA = e3Add(updA, e3Mul(e3Sub(rp[4], r), e3FromSlice(dMe, 9)));
        updA = e3Add(updA, e3Mul(e3Sub(rp[5], r), e3FromSlice(dMe, 12)));
        let updB = e3Add(zcC, e3Mul(e3Sub(rp[6], r), e3FromSlice(dMe, 0)));
        updB = e3Add(updB, e3Mul(e3Sub(rp[7], r), e3FromSlice(dMe, 3)));
        updB = e3Add(updB, e3Mul(e3Sub(rp[8], r), e3FromSlice(dMe, 6)));
        const sab = efAdd(sa, sb);
        for (let c = 0; c < 3; c++) {
          nSel[23 + c] = efAdd(nSel[23 + c], sab);
          nRhs[23 + c] = efAdd(nRhs[23 + c], efAdd(efMul(sa, updA[c]), efMul(sb, updB[c])));
        }
      }

      for (let p = 19; p <= 24; p++) {
        const sp = at(TR_PERM_ROW[p - 1] + 9);
        const baseC = (p - 19) * 5;
        for (let k = 0; k < 5; k++) {
          const v = ch.col_eval[baseC + k];
          for (let c = 0; c < 3; c++) {
            dmeSel[3 * k + c] = efAdd(dmeSel[3 * k + c], sp);
            dmeRhs[3 * k + c] = efAdd(dmeRhs[3 * k + c], efScale(sp, v[c]));
          }
        }
      }

      {
        const s25 = at(TR_PERM_ROW[24] + 9);
        const vals25 = [ch.col_eval[30], ch.col_eval[31], ch.next_eval[0], ch.next_eval[1], ch.next_eval[2]];
        for (let k = 0; k < 5; k++) {
          for (let c = 0; c < 3; c++) {
            dmeSel[3 * k + c] = efAdd(dmeSel[3 * k + c], s25);
            dmeRhs[3 * k + c] = efAdd(dmeRhs[3 * k + c], efScale(s25, vals25[k][c]));
          }
        }
        const waNew = e3Add(waC, sigColPub);
        const zcRem = e3Sub(zcC, e3Mul(shC, airEvalPub));
        for (let c = 0; c < 3; c++) {
          nSel[26 + c] = efAdd(nSel[26 + c], s25); nRhs[26 + c] = efAdd(nRhs[26 + c], efMul(s25, waNew[c]));
          nSel[23 + c] = efAdd(nSel[23 + c], s25); nRhs[23 + c] = efAdd(nRhs[23 + c], efMul(s25, zcRem[c]));
        }
      }

      {
        const s26 = at(TR_PERM_ROW[25] + 9);
        for (let k = 0; k < 5; k++) {
          const v = ch.next_eval[3 + k];
          for (let c = 0; c < 3; c++) {
            dmeSel[3 * k + c] = efAdd(dmeSel[3 * k + c], s26);
            dmeRhs[3 * k + c] = efAdd(dmeRhs[3 * k + c], efScale(s26, v[c]));
          }
        }
      }

      const s27 = at(TR_PERM_ROW[26] + 9);
      let zcTermDiff;
      {
        for (let k = 0; k < 3; k++) {
          const v = ch.next_eval[8 + k];
          for (let c = 0; c < 3; c++) {
            dmeSel[3 * k + c] = efAdd(dmeSel[3 * k + c], s27);
            dmeRhs[3 * k + c] = efAdd(dmeRhs[3 * k + c], efScale(s27, v[c]));
          }
        }
        const vGZc = e3FromSlice(dMe, 9), hSh = e3FromSlice(dMe, 12);
        const shNew = e3Add(sigNextPub, e3Mul(rhoSh, hSh));
        const waNew = e3Add(waC, e3Add(e3Mul(eta3, vGZc), e3Mul(eta4, hSh)));
        for (let c = 0; c < 3; c++) {
          nSel[20 + c] = efAdd(nSel[20 + c], s27); nRhs[20 + c] = efAdd(nRhs[20 + c], efMul(s27, shNew[c]));
          nSel[26 + c] = efAdd(nSel[26 + c], s27); nRhs[26 + c] = efAdd(nRhs[26 + c], efMul(s27, waNew[c]));
        }
        zcTermDiff = e3Sub(zcC, e3Mul(rhoZc, vGZc));
      }

      {
        const c0 = e3FromSlice(dMe, 0), c2 = e3FromSlice(dMe, 3);
        const c1 = e3Sub(e3Sub(shC, e3Add(c0, c0)), c2);
        for (let round = 0; round < IN_LOG_ROWS; round++) {
          const sp = at(TR_PERM_ROW[27 + round] + 9);
          for (let i = 6; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sp);
          const r = e3FromInner(ch.r_sh[round]);
          const shN = e3Add(c0, e3Mul(r, e3Add(c1, e3Mul(r, c2))));
          for (let c = 0; c < 3; c++) { nSel[20 + c] = efAdd(nSel[20 + c], sp); nRhs[20 + c] = efAdd(nRhs[20 + c], efMul(sp, shN[c])); }
          const sEx = at(TR_PERM_ROW[28 + round] + 9);
          for (let c = 0; c < 3; c++) { meSel[c] = efAdd(meSel[c], sEx); meRhs[c] = efAdd(meRhs[c], efScale(sEx, ch.r_sh[round][c])); }
        }
      }

      {
        const s35 = at(TR_PERM_ROW[34] + 9);
        for (let i = 6; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], s35);
        const sigSh = e3FromSlice(dMe, 0), vGSh = e3FromSlice(dMe, 3);
        const shTermDiff = e3Sub(shC, e3Add(e3Mul(tShiftPub, sigSh), e3Mul(rhoSh, vGSh)));
        for (let c = 0; c < 3; c++) cb0b.push(efAdd(efMul(s27, zcTermDiff[c]), efMul(s35, shTermDiff[c])));
        const wInit = e3Add(e3Add(waC, e3Mul(eta, sigSh)), e3Mul(eta5, vGSh));
        for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], s35); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(s35, wInit[c])); }
        const s35Ex = at(TR_PERM_ROW[35] + 9);
        for (let c = 0; c < 3; c++) {
          meSel[c] = efAdd(meSel[c], s35Ex); meRhs[c] = efAdd(meRhs[c], efScale(s35Ex, ch.gamma_col[c]));
          meSel[3 + c] = efAdd(meSel[3 + c], s35Ex); meRhs[3 + c] = efAdd(meRhs[3 + c], efScale(s35Ex, ch.eta[c]));
        }
      }

      const dmeC0 = e3FromSlice(dMe, 0), dmeC2 = e3FromSlice(dMe, 3);
      const dmeC1 = e3Sub(e3Sub(clC, e3Add(dmeC0, dmeC0)), dmeC2);
      const dcurC0 = e3FromSlice(dCur, 0), dcurC2 = e3FromSlice(dCur, 3);
      const dcurC1 = e3Sub(e3Sub(clC, e3Add(dcurC0, dcurC0)), dcurC2);
      let sExCopyMe = efZero(), sPresCl = efZero();

      for (let s = 0; s < K0_IN; s++) {
        const sp = at(trAbsorbRowP1(36 + s));
        let c0, c1, c2;
        if (s === 0) {
          dmeSel[6] = efAdd(dmeSel[6], sp); dmeRhs[6] = efAdd(dmeRhs[6], efScale(sp, TAG_POW));
          for (let i = 8; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sp);
          [c0, c1, c2] = [dmeC0, dmeC1, dmeC2];
        } else {
          dcurSel[6] = efAdd(dcurSel[6], sp); dcurRhs[6] = efAdd(dcurRhs[6], efScale(sp, TAG_POW));
          for (let i = 8; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], sp);
          [c0, c1, c2] = [dcurC0, dcurC1, dcurC2];
        }
        const clN = e3Add(c0, e3Mul(alphas0[s], e3Add(c1, e3Mul(alphas0[s], c2))));
        for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], sp); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(sp, clN[c])); }
        const sEx = at(TR_PERM_ROW[36 + s] + 9);
        for (let c = 0; c < 3; c++) { meSel[1 + c] = efAdd(meSel[1 + c], sEx); meRhs[1 + c] = efAdd(meRhs[1 + c], efScale(sEx, ch.alphas_0[s][c])); }
        sExCopyMe = efAdd(sExCopyMe, sEx); sPresCl = efAdd(sPresCl, sEx);
      }

      {
        const s41 = at(trAbsorbRowP1(41));
        for (let i = 0; i < 5; i++) { dcurSel[i] = efAdd(dcurSel[i], s41); dcurRhs[i] = efAdd(dcurRhs[i], efScale(s41, ch.rt1_in[i])); }
        for (let i = 5; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], s41);
        const comb = e3Add(e3Add(clC, e3Mul(gamma0, e3FromInner(ch.ood_y1))), sumS0);
        for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], s41); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(s41, comb[c])); }

        const s42 = at(TR_PERM_ROW[41] + 9);
        for (let c = 0; c < 3; c++) {
          meSel[c] = efAdd(meSel[c], s42); meRhs[c] = efAdd(meRhs[c], efScale(s42, ch.ood_z1[c]));
          dmeSel[c] = efAdd(dmeSel[c], s42); dmeRhs[c] = efAdd(dmeRhs[c], efScale(s42, ch.ood_y1[c]));
        }
        dmeSel[3] = efAdd(dmeSel[3], s42); dmeRhs[3] = efAdd(dmeRhs[3], efScale(s42, TAG_POW));
        for (let i = 5; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], s42);
        sPresCl = efAdd(sPresCl, s42);

        const s42Ex = at(TR_PERM_ROW[42] + 9);
        sExCopyMe = efAdd(sExCopyMe, s42Ex); sPresCl = efAdd(sPresCl, s42Ex);

        const s43 = at(trAbsorbRowP1(43));
        for (let i = 0; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], s43);
        sPresCl = efAdd(sPresCl, s43);

        const s43Ex = at(TR_PERM_ROW[43] + 9);
        for (let c = 0; c < 3; c++) { meSel[9 + c] = efAdd(meSel[9 + c], s43Ex); meRhs[9 + c] = efAdd(meRhs[9 + c], efScale(s43Ex, ch.gamma_0[c])); }
        sExCopyMe = efAdd(sExCopyMe, s43Ex); sPresCl = efAdd(sPresCl, s43Ex);
      }

      for (let s = 0; s < K1_IN; s++) {
        const sp = at(trAbsorbRowP1(44 + s));
        dcurSel[6] = efAdd(dcurSel[6], sp); dcurRhs[6] = efAdd(dcurRhs[6], efScale(sp, TAG_POW));
        for (let i = 8; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], sp);
        const clN = e3Add(dcurC0, e3Mul(alphas1[s], e3Add(dcurC1, e3Mul(alphas1[s], dcurC2))));
        for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], sp); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(sp, clN[c])); }
        const sEx = at(TR_PERM_ROW[44 + s] + 9);
        for (let c = 0; c < 3; c++) { meSel[1 + c] = efAdd(meSel[1 + c], sEx); meRhs[1 + c] = efAdd(meRhs[1 + c], efScale(sEx, ch.alphas_1[s][c])); }
        sExCopyMe = efAdd(sExCopyMe, sEx); sPresCl = efAdd(sPresCl, sEx);
      }

      {
        for (let chunk = 0; chunk < 3; chunk++) {
          const sp = at(trAbsorbRowP1(48 + chunk));
          for (let k = 0; k < 5; k++) {
            const v = ch.a_final_in[5 * chunk + k];
            for (let c = 0; c < 3; c++) {
              if (chunk === 0) {
                dcurSel[3 * k + c] = efAdd(dcurSel[3 * k + c], sp);
                dcurRhs[3 * k + c] = efAdd(dcurRhs[3 * k + c], efScale(sp, v[c]));
              } else {
                dmeSel[3 * k + c] = efAdd(dmeSel[3 * k + c], sp);
                dmeRhs[3 * k + c] = efAdd(dmeRhs[3 * k + c], efScale(sp, v[c]));
              }
            }
          }
          sPresCl = efAdd(sPresCl, sp);
        }
        const s51 = at(TR_PERM_ROW[50] + 9);
        for (let c = 0; c < 3; c++) { dmeSel[c] = efAdd(dmeSel[c], s51); dmeRhs[c] = efAdd(dmeRhs[c], efScale(s51, ch.a_final_in[15][c])); }
        for (let i = 9; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], s51);
        const c0_51 = e3FromSlice(dMe, 3), c2_51 = e3FromSlice(dMe, 6);
        const c1_51 = e3Sub(e3Sub(clC, e3Add(c0_51, c0_51)), c2_51);
        const cl51 = e3Add(c0_51, e3Mul(alphasFin[0], e3Add(c1_51, e3Mul(alphasFin[0], c2_51))));
        for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], s51); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(s51, cl51[c])); }
        const s51Ex = at(TR_PERM_ROW[51] + 9);
        for (let c = 0; c < 3; c++) { meSel[c] = efAdd(meSel[c], s51Ex); meRhs[c] = efAdd(meRhs[c], efScale(s51Ex, ch.alphas_fin[0][c])); }
        for (let s = 1; s < M_FINAL_IN; s++) {
          const sp = at(TR_PERM_ROW[50 + s] + 9);
          for (let i = 6; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], sp);
          const clN = e3Add(dmeC0, e3Mul(alphasFin[s], e3Add(dmeC1, e3Mul(alphasFin[s], dmeC2))));
          for (let c = 0; c < 3; c++) { nSel[29 + c] = efAdd(nSel[29 + c], sp); nRhs[29 + c] = efAdd(nRhs[29 + c], efMul(sp, clN[c])); }
          const sEx = at(TR_PERM_ROW[51 + s] + 9);
          for (let c = 0; c < 3; c++) { meSel[c] = efAdd(meSel[c], sEx); meRhs[c] = efAdd(meRhs[c], efScale(sEx, ch.alphas_fin[s][c])); }
        }
      }

      {
        const s55 = at(TR_PERM_ROW[54] + 9);
        dmeSel[0] = efAdd(dmeSel[0], s55); dmeRhs[0] = efAdd(dmeRhs[0], efScale(s55, TAG_POW));
        for (let i = 2; i < 15; i++) dmeSel[i] = efAdd(dmeSel[i], s55);
        sPresCl = efAdd(sPresCl, s55);
        const s55Ex = at(TR_PERM_ROW[55] + 9);
        sExCopyMe = efAdd(sExCopyMe, s55Ex); sPresCl = efAdd(sPresCl, s55Ex);
        const s56 = at(trAbsorbRowP1(56));
        for (let i = 0; i < 15; i++) dcurSel[i] = efAdd(dcurSel[i], s56);
        sPresCl = efAdd(sPresCl, s56);
        const s56Ex = at(TR_PERM_ROW[56] + 9);
        sExCopyMe = efAdd(sExCopyMe, s56Ex); sPresCl = efAdd(sPresCl, s56Ex);
      }

      for (let i = 0; i < T; i++) { nSel[i] = efAdd(nSel[i], sExCopyMe); nRhs[i] = efAdd(nRhs[i], efMul(sExCopyMe, meFull[i])); }
      for (let c = 29; c < 32; c++) { nSel[c] = efAdd(nSel[c], sPresCl); nRhs[c] = efAdd(nRhs[c], efMul(sPresCl, cur[c])); }
    }

    for (let i = 0; i < 15; i++) {
      cb0a.push(efSub(efMul(dmeSel[i], dMe[i]), dmeRhs[i]));
      cb0a.push(efSub(efMul(dcurSel[i], dCur[i]), dcurRhs[i]));
    }
    for (let i = 0; i < 12; i++) cb0a.push(efSub(efMul(meSel[i], meFull[i]), meRhs[i]));
    for (let i = 0; i < 32; i++) cb0b.push(efSub(efMul(nSel[i], next[i]), nRhs[i]));
  }

  // ========================================================================= PART B1 (54 pushes)
  const cb1 = makeAcc();
  {
    const nSel = Array.from({length: 32}, efZero);
    const nRhs = Array.from({length: 32}, efZero);

    // Sec 7b: 11 PoW + 40 qidx
    {
      const powBitsList = [
        innerCfg.foldPow[0], innerCfg.foldPow[0], innerCfg.foldPow[0], innerCfg.foldPow[0], innerCfg.foldPow[0],
        innerCfg.queryPow[0],
        innerCfg.foldPow[1], innerCfg.foldPow[1], innerCfg.foldPow[1], innerCfg.foldPow[1],
        innerCfg.queryPow[1],
      ];
      let sR0 = efZero(), sR1 = efZero(), sR2 = efZero(), sR3 = efZero(), sPowScale = efZero();
      const sLimbZero = Array.from({length: 8}, efZero);
      const sLimbBool = Array.from({length: 8}, efZero);
      for (let idxP = 0; idxP < 11; idxP++) {
        const rb = TR_POW_ROW[idxP];
        sR0 = efAdd(sR0, at(rb));
        sR1 = efAdd(sR1, at(rb + 1));
        const sr2 = at(rb + 2), sr3 = at(rb + 3);
        sR2 = efAdd(sR2, sr2); sR3 = efAdd(sR3, sr3);
        sPowScale = efAdd(sPowScale, efScale(sr3, 1n << BigInt(powBitsList[idxP])));
        const remBits = 32 - powBitsList[idxP];
        for (let l = 0; l < 12; l++) {
          const loBit = 2 * l;
          const colOff = l < 8 ? l : l - 8;
          const rowL = l < 8 ? sr2 : sr3;
          if (loBit >= remBits) sLimbZero[colOff] = efAdd(sLimbZero[colOff], rowL);
          else if (loBit + 1 === remBits) sLimbBool[colOff] = efAdd(sLimbBool[colOff], rowL);
        }
      }
      for (let k = 0; k < 8; k++) {
        const ck = cur[20 + k];
        cb1.push(efAdd(efMul(sLimbZero[k], ck), efMul(sLimbBool[k], efMul(ck, efSub(ck, efOne())))));
      }

      let sQ0 = efZero(), sQ1 = efZero(), sQ2 = efZero();
      let sPresSt = efAdd(efAdd(sR0, sR1), efAdd(sR2, sR3));
      let sPresCl = sPresSt;
      for (let p = 0; p < 57; p++) {
        const st = TR_PERM_ROW[p];
        if ((p >= 36 && p <= 40) || (p >= 44 && p <= 47)) {
          const s14 = at(st + 14);
          sPresSt = efAdd(sPresSt, s14); sPresCl = efAdd(sPresCl, s14);
        } else if (p === 42 || p === 55) {
          for (let off = 14; off < 16; off++) { const sr = at(st + off); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
          const qb = st + 16;
          for (let k = 0; k < 14; k++) { const s3 = at(qb + 4 * k + 3); sPresSt = efAdd(sPresSt, s3); sPresCl = efAdd(sPresCl, s3); }
          for (let r = qb + 56; r < qb + 63; r++) { const sr = at(r); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
        } else if (p === 43) {
          for (let off = 10; off < 16; off++) { const sr = at(st + off); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
          const qb = st + 16;
          for (let i = 0; i < 9; i++) { const s3 = at(qb + 4 * i + 3); sPresSt = efAdd(sPresSt, s3); sPresCl = efAdd(sPresCl, s3); }
          for (let r = qb + 36; r < qb + 47; r++) { const sr = at(r); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
        } else if (p === 56) {
          for (let off = 10; off < 16; off++) { const sr = at(st + off); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
          const qb = st + 16;
          for (let i = 0; i < 3; i++) { const s3 = at(qb + 4 * i + 3); sPresSt = efAdd(sPresSt, s3); sPresCl = efAdd(sPresCl, s3); }
          for (let r = qb + 12; r < qb + 15; r++) { const sr = at(r); sPresSt = efAdd(sPresSt, sr); sPresCl = efAdd(sPresCl, sr); }
          sPresCl = efAdd(sPresCl, at(qb + 15));
        } else {
          for (let off = 10; off < 16; off++) {
            const sr = at(st + off);
            sPresSt = efAdd(sPresSt, sr);
            if (p >= 34) sPresCl = efAdd(sPresCl, sr);
          }
        }
      }
      for (let r = ROW_SUM_W0; r < ROW_TERMINAL; r++) sPresCl = efAdd(sPresCl, at(r));
      let laneValSum = efZero(), idxValSum = efZero();
      for (let k = 0; k < Q0_IN; k++) {
        const rb = TR_Q0_CHK_ROW[k];
        const lane = k < 14 ? 1 + k : k - 14;
        const sr0 = at(rb), sr1 = at(rb + 1), sr2 = at(rb + 2);
        sQ0 = efAdd(sQ0, sr0); sQ1 = efAdd(sQ1, sr1); sQ2 = efAdd(sQ2, sr2);
        laneValSum = efAdd(laneValSum, efMul(sr2, cur[lane]));
        idxValSum = efAdd(idxValSum, efScale(sr2, BigInt(ch.q0_idx[k])));
        const s012 = efAdd(efAdd(sr0, sr1), sr2);
        sPresSt = efAdd(sPresSt, s012); sPresCl = efAdd(sPresCl, s012);
      }
      for (let k = 0; k < Q1_IN; k++) {
        const rb = TR_Q1_CHK_ROW[k];
        const lane = k < 14 ? 1 + k : k - 14;
        const sr0 = at(rb), sr1 = at(rb + 1), sr2 = at(rb + 2);
        sQ0 = efAdd(sQ0, sr0); sQ1 = efAdd(sQ1, sr1); sQ2 = efAdd(sQ2, sr2);
        laneValSum = efAdd(laneValSum, efMul(sr2, cur[lane]));
        idxValSum = efAdd(idxValSum, efScale(sr2, BigInt(ch.q1_idx[k])));
        const s012 = efAdd(efAdd(sr0, sr1), sr2);
        sPresSt = efAdd(sPresSt, s012); sPresCl = efAdd(sPresCl, s012);
      }
      for (let i = 0; i < T; i++) { nSel[i] = efAdd(nSel[i], sPresSt); nRhs[i] = efAdd(nRhs[i], efMul(sPresSt, cur[i])); }
      for (let c = 29; c < 32; c++) { nSel[c] = efAdd(nSel[c], sPresCl); nRhs[c] = efAdd(nRhs[c], efMul(sPresCl, cur[c])); }

      const s8Limbs = efAdd(efAdd(efAdd(sR0, sR1), sR2), efAdd(sQ0, sQ1));
      let sum8 = efZero(), sum7 = efZero(), p4 = 1n;
      for (let k = 0; k < 8; k++) {
        const dk = cur[20 + k], d2 = efSq(dk), d3 = efMul(d2, dk), d4 = efSq(d2);
        const q4 = efSub(efAdd(efSub(d4, efScale(d3, 6n)), efScale(d2, 11n)), efScale(dk, 6n));
        let sk = s8Limbs;
        if (k < 4) sk = efAdd(sk, sR3);
        if (k < 7) { sk = efAdd(sk, sQ2); sum7 = efAdd(sum7, efScale(dk, p4)); }
        cb1.push(efMul(sk, q4));
        sum8 = efAdd(sum8, efScale(dk, p4));
        p4 = fMul(p4, 4n);
      }
      const sum4 = efAdd(efAdd(cur[20], efScale(cur[21], 4n)), efAdd(efScale(cur[22], 16n), efScale(cur[23], 64n)));
      const sHi0 = efAdd(sR0, sQ0), sHi1 = efAdd(sR1, sQ1);
      nSel[28] = efAdd(nSel[28], efAdd(sHi0, sHi1));
      nRhs[28] = efAdd(nRhs[28], efAdd(efMul(sHi0, sum8), efMul(sHi1, efAdd(cur[28], efScale(sum8, 65536n)))));
      nSel[26] = efAdd(nSel[26], sR2); nRhs[26] = efAdd(nRhs[26], efMul(sR2, sum8));
      nSel[27] = efAdd(nSel[27], sR2); nRhs[27] = efAdd(nRhs[27], efMul(sR2, cur[28]));

      const qLo = efAdd(cur[26], efScale(sum4, 65536n));
      const isMaxP = cur[24], invHiP = cur[25], diffMaxP = efSub(cur[27], efFromBase(0xffffffffn));
      const isMaxQ = cur[27], invHiQ = cur[63], diffMaxQ = efSub(cur[28], efFromBase(0xffffffffn));
      const lhsRecomp = efAdd(efScale(cur[28], 1n << 32n), efScale(sum7, 1n << 18n));

      cb1.push(efAdd(efMul(sR3, efSub(cur[28], qLo)), efMul(idxValSum, isMaxQ)));
      cb1.push(efAdd(efMul(sR3, efMul(isMaxP, efSub(isMaxP, efOne()))), efMul(sQ2, efMul(isMaxQ, efSub(isMaxQ, efOne())))));
      cb1.push(efAdd(efMul(sR3, efMul(diffMaxP, isMaxP)), efMul(sQ2, efMul(diffMaxQ, isMaxQ))));
      cb1.push(efAdd(
        efMul(sR3, efSub(efMul(diffMaxP, invHiP), efSub(efOne(), isMaxP))),
        efMul(sQ2, efSub(efMul(diffMaxQ, invHiQ), efSub(efOne(), isMaxQ))),
      ));
      cb1.push(efAdd(efMul(sR3, efMul(isMaxP, qLo)), efMul(sQ2, efMul(isMaxQ, sum7))));
      cb1.push(efAdd(
        efSub(efMul(sR3, efSub(cur[0], efScale(cur[27], 1n << 32n))), efMul(sPowScale, qLo)),
        efSub(efSub(laneValSum, efMul(sQ2, lhsRecomp)), idxValSum),
      ));
    }

    // Sec 8: ROW_TERMINAL claim check (3 pushes: cur[29..32] == clExpectedPub; sumW0 verified in Part A1a!)
    {
      const sTerm = at(ROW_TERMINAL);
      const clFin = e3FromSlice(cur, 29);
      cb1.pushE3(sTerm, e3Sub(clFin, clExpectedPub));
    }

    for (let i = 0; i < 20; i++) cb1.push(efSub(efMul(nSel[i], next[i]), nRhs[i]));
    for (let i = 26; i < 32; i++) cb1.push(efSub(efMul(nSel[i], next[i]), nRhs[i]));
  }

  const parts = [ca0.val, ca1a.val, ca1b.val, cb0a.val, cb0b.val, cb1.val];
  const counts = [ca0.count, ca1a.count, ca1b.count, cb0a.count, cb0b.count, cb1.count];
  const expCounts = [
    OUTER_AIR_PART_A0_COUNT, OUTER_AIR_PART_A1A_COUNT, OUTER_AIR_PART_A1B_COUNT,
    OUTER_AIR_PART_B0A_COUNT, OUTER_AIR_PART_B0B_COUNT, OUTER_AIR_PART_B1_COUNT,
  ];
  for (let i = 0; i < 6; i++) {
    if (counts[i] !== expCounts[i]) throw new Error(`Part count mismatch: ${counts.join('/')}`);
  }
  const efPow = (base, exp) => {
    let r = efOne(), b = base, e = exp;
    while (e > 0) {
      if (e & 1) r = efMul(r, b);
      b = efSq(b);
      e >>= 1;
    }
    return r;
  };
  let airV = parts[0];
  for (let i = 1; i < 6; i++) airV = efAdd(efMul(airV, efPow(alpha, counts[i])), parts[i]);

  return {
    partA0: ca0.val,
    partA1a: ca1a.val,
    partA1b: ca1b.val,
    partB0a: cb0a.val,
    partB0b: cb0b.val,
    partB1: cb1.val,
    parts,
    inpub,
    airV,
    counts,
  };
}

export function evalOuterAirJS(rRow, cur, next, prog320, pub96, ctxBytes32, innerChalBytes, alpha, innerCfg = INNER_PROD_CFG) {
  return evalOuterAirPartsJS(rRow, cur, next, prog320, pub96, ctxBytes32, innerChalBytes, alpha, innerCfg).airV;
}
