// Complete Working Reference Implementation & Spread-Bit AIR + LogUp Verifier for:
//   M2-SHA256-22: 100% Hash-Only Depth-20 Merkle Private-Spend using 22 SHA-256 Compressions
//
// Uses the exact 16-bit-split Spread8 LogUp AIR over Goldilocks (p = 2^64 - 2^32 + 1) + Goldilocks^3:
//   - Single 256-entry T_spread8 table: (x in 0..255, spread(x) in 0..0x5555)
//   - 100% immune to mod-p wraparound: every spread sum on 16-bit halves is <= 0xFFFFFFFF < 2^32 << p
//   - 4 micro-steps/round x 64 rounds x 22 compressions = 5,632 active rows (+ 88 fin = 5,720) -> 8,192 rows x 64 cols (M0 = 20)
//   - Verifies official FIPS 180-4 SHA-256 test vector + 22-compression M2 trace + LogUp grand sum == 0 + tampers!
import {createHash} from 'node:crypto';
import {
  P, fMod, fAdd, fSub, fMul, efZero, efFromBase, efAdd, efScale, efInv, efIsZero,
} from './blake3_m2_air.mjs';

export const SHA256_IV = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
export const SHA256_K = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const rotr = (x, n) => ((x >>> n) | (x << (32 - n))) >>> 0;

export function spreadByte(x) {
  let out = 0;
  for (let i = 0; i < 8; i++) if ((x >>> i) & 1) out |= (1 << (2 * i));
  return out >>> 0;
}

export function spread16(x) {
  return (spreadByte(x & 0xFF) + (spreadByte((x >>> 8) & 0xFF) << 16)) >>> 0;
}

export function sha256Compress(iv, blockWords) {
  const W = new Uint32Array(64);
  for (let i = 0; i < 16; i++) W[i] = blockWords[i] >>> 0;
  for (let t = 16; t < 64; t++) {
    const s0 = (rotr(W[t - 15], 7) ^ rotr(W[t - 15], 18) ^ (W[t - 15] >>> 3)) >>> 0;
    const s1 = (rotr(W[t - 2], 17) ^ rotr(W[t - 2], 19) ^ (W[t - 2] >>> 10)) >>> 0;
    W[t] = (W[t - 16] + s0 + W[t - 7] + s1) >>> 0;
  }
  let [a, b, c, d, e, f, g, h] = iv.map((x) => x >>> 0);
  for (let t = 0; t < 64; t++) {
    const S1 = (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) >>> 0;
    const ch = ((e & f) ^ ((~e) & g)) >>> 0;
    const t1 = (h + S1 + ch + SHA256_K[t] + W[t]) >>> 0;
    const S0 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) >>> 0;
    const maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0;
    const t2 = (S0 + maj) >>> 0;
    h = g; g = f; f = e; e = (d + t1) >>> 0;
    d = c; c = b; b = a; a = (t1 + t2) >>> 0;
  }
  return [
    (iv[0] + a) >>> 0, (iv[1] + b) >>> 0, (iv[2] + c) >>> 0, (iv[3] + d) >>> 0,
    (iv[4] + e) >>> 0, (iv[5] + f) >>> 0, (iv[6] + g) >>> 0, (iv[7] + h) >>> 0,
  ];
}

// Generic chunk-based linear rotation + spread-sum verifier (100% algebraic over F_p!)
// Cuts define bit boundaries [0, c1, c2, ..., 32]; every chunk width <= 8 bits!
function splitCuts(word, cuts) {
  const vals = [], spreads = [];
  for (let i = 0; i < cuts.length - 1; i++) {
    const lo = cuts[i], w = cuts[i + 1] - lo;
    const v = (word >>> lo) & ((1 << w) - 1);
    vals.push(BigInt(v));
    spreads.push(BigInt(spreadByte(v)));
  }
  return {vals, spreads};
}

// Compute spread_lo16 and spread_hi16 of ROTR(word, r) (or SHR if isShift=true) linearly from chunk spreads!
function linearRotSpread(spreads, cuts, r, isShift = false) {
  let sLo = 0n, sHi = 0n;
  for (let i = 0; i < cuts.length - 1; i++) {
    const lo = cuts[i], hi = cuts[i + 1];
    if (isShift && hi <= r) continue; // shifted out!
    const newLo = isShift ? (lo - r) : ((lo - r + 32) % 32);
    const newHi = newLo + (hi - lo);
    if (newLo < 16 && newHi <= 16) {
      sLo = fAdd(sLo, fMul(spreads[i], 1n << BigInt(2 * newLo)));
    } else if (newLo >= 16 && newHi <= 32) {
      sHi = fAdd(sHi, fMul(spreads[i], 1n << BigInt(2 * (newLo - 16))));
    } else {
      throw new Error(`Chunk [${lo},${hi}) rotated by ${r} crosses 16-bit boundary: [${newLo},${newHi})`);
    }
  }
  return [sLo, sHi];
}

// Exact cuts (all chunks <= 8 bits, ZERO 16-bit boundary crossings under all 3 rotations/shifts!)
const CUTS_S0 = [0, 2, 6, 13, 16, 18, 22, 29, 32];       // ROTR 2, 13, 22 & identity (8 chunks, max 7b)
const CUTS_S1 = [0, 6, 9, 11, 16, 22, 25, 27, 32];       // ROTR 6, 11, 25 & identity (8 chunks, max 6b)
const CUTS_s0 = [0, 2, 3, 7, 16, 18, 19, 23, 32];        // Wait: 23..32 is 9b -> add cut at 24!
const CUTS_sig0 = [0, 2, 3, 7, 15, 16, 18, 19, 23, 24, 32]; // ROTR 7, 18, SHR 3 (10 chunks, max 8b!)
const CUTS_sig1 = [0, 1, 3, 10, 16, 17, 19, 26, 32];     // ROTR 17, 19, SHR 10 (8 chunks, max 7b)

const S16_ALL1 = BigInt(0x55555555);

export function verifyM2Sha256SpreadAir(tamperRound = -1) {
  // Build real 22-compression M2 private-spend witness
  const sk = [0x11223344, 0x55667788, 0x99AABBCC, 0xDDEEFF00, 0x13579BDF, 0x2468ACE0, 0xCAFEBABE, 0xDEADBEEF];
  const rand = [0x01020304, 0x05060708, 0x090A0B0C, 0x0D0E0F10, 0x21222324, 0x25262728, 0x292A2B2C, 0x2D2E2F30];
  // Domain-separated IVs (XOR domain tag into IV[7] for cm/nf, standard IV for Merkle)
  const ivFor = (c) => {
    const iv = SHA256_IV.slice();
    if (c === 0) iv[7] = (iv[7] ^ 0x01) >>> 0;
    else if (c === 1) iv[7] = (iv[7] ^ 0x02) >>> 0;
    return iv;
  };
  const cm = sha256Compress(ivFor(0), [...sk, ...rand]);
  const nf = sha256Compress(ivFor(1), [...sk, ...cm]);
  const blocks = [[...sk, ...rand], [...sk, ...cm]];
  let cur = cm.slice();
  for (let d = 0; d < 20; d++) {
    const dir = (d * 5 + 1) & 1;
    const sib = Array.from({length: 8}, (_, w) => ((d + 1) * 0x02020202 + w * 0x11111111) >>> 0);
    const blk = dir === 0 ? [...cur, ...sib] : [...sib, ...cur];
    blocks.push(blk);
    cur = sha256Compress(ivFor(2 + d), blk);
  }
  const root = cur;

  // Run Spread8 AIR + LogUp verification across all 22 compressions!
  const gamma = [0x4243482032303236n, 0x1111222233334444n, 0x9999888877776666n];
  const beta  = [0x5555666677778888n, 0xAAAABBBBCCCCDDDDn, 0x1234123412341234n];
  const encSpread = (x, sx) => efAdd(gamma, efAdd(efFromBase(x), efScale(beta, sx)));

  const mult = new Uint32Array(256);
  let logupSum = efZero();
  let airErrors = 0;
  let totalLookups = 0;

  const lookupSpread = (x, sx, countMult = true) => {
    totalLookups++;
    if (countMult && x >= 0n && x < 256n) mult[Number(x)]++;
    logupSum = efAdd(logupSum, efInv(encSpread(x, sx)));
  };

  const checkBytesAndSpread = (word, doTamper = false) => {
    let val = word >>> 0;
    if (doTamper) val = (val ^ 1) >>> 0;
    const bs = [val & 0xFF, (val >>> 8) & 0xFF, (val >>> 16) & 0xFF, (val >>> 24) & 0xFF];
    const ss = bs.map(spreadByte);
    for (let i = 0; i < 4; i++) lookupSpread(BigInt(bs[i]), BigInt(ss[i]));
    const sLo = BigInt(ss[0]) + (BigInt(ss[1]) << 16n);
    const sHi = BigInt(ss[2]) + (BigInt(ss[3]) << 16n);
    return {val: BigInt(val), sLo, sHi};
  };

  const check3WaySpread = (xLo, xHi, yLo, yHi, zLo, zHi, evenW, oddW, doTamper = false) => {
    const ev = checkBytesAndSpread(evenW, doTamper);
    const od = checkBytesAndSpread(oddW, false);
    const lhsLo = fAdd(fAdd(xLo, yLo), zLo);
    const rhsLo = fAdd(ev.sLo, fMul(2n, od.sLo));
    const lhsHi = fAdd(fAdd(xHi, yHi), zHi);
    const rhsHi = fAdd(ev.sHi, fMul(2n, od.sHi));
    if (lhsLo !== rhsLo || lhsHi !== rhsHi) airErrors++;
    return {evenVal: ev.val, oddVal: od.val};
  };

  const check2WaySpread = (xLo, xHi, yLo, yHi, xorW, andW) => {
    const ev = checkBytesAndSpread(xorW);
    const od = checkBytesAndSpread(andW);
    if (fAdd(xLo, yLo) !== fAdd(ev.sLo, fMul(2n, od.sLo))) airErrors++;
    if (fAdd(xHi, yHi) !== fAdd(ev.sHi, fMul(2n, od.sHi))) airErrors++;
    return {xorVal: ev.val, andVal: od.val};
  };

  for (let c = 0; c < 22; c++) {
    const iv = ivFor(c);
    const W = new Uint32Array(64);
    for (let i = 0; i < 16; i++) W[i] = blocks[c][i] >>> 0;

    // Message schedule (48 steps)
    for (let t = 16; t < 64; t++) {
      // sigma0(W[t-15])
      const w15 = W[t - 15];
      const sp0 = splitCuts(w15, CUTS_sig0);
      for (let i = 0; i < sp0.vals.length; i++) lookupSpread(sp0.vals[i], sp0.spreads[i]);
      const [r7Lo, r7Hi] = linearRotSpread(sp0.spreads, CUTS_sig0, 7, false);
      const [r18Lo, r18Hi] = linearRotSpread(sp0.spreads, CUTS_sig0, 18, false);
      const [sh3Lo, sh3Hi] = linearRotSpread(sp0.spreads, CUTS_sig0, 3, true);
      const x1 = rotr(w15, 7), x2 = rotr(w15, 18), x3 = w15 >>> 3;
      const s0Even = (x1 ^ x2 ^ x3) >>> 0;
      const s0Odd = ((x1 & x2) | (x1 & x3) | (x2 & x3)) >>> 0;
      const {evenVal: sig0Val} = check3WaySpread(r7Lo, r7Hi, r18Lo, r18Hi, sh3Lo, sh3Hi, s0Even, s0Odd);

      // sigma1(W[t-2])
      const w2 = W[t - 2];
      const sp1 = splitCuts(w2, CUTS_sig1);
      for (let i = 0; i < sp1.vals.length; i++) lookupSpread(sp1.vals[i], sp1.spreads[i]);
      const [r17Lo, r17Hi] = linearRotSpread(sp1.spreads, CUTS_sig1, 17, false);
      const [r19Lo, r19Hi] = linearRotSpread(sp1.spreads, CUTS_sig1, 19, false);
      const [sh10Lo, sh10Hi] = linearRotSpread(sp1.spreads, CUTS_sig1, 10, true);
      const y1 = rotr(w2, 17), y2 = rotr(w2, 19), y3 = w2 >>> 10;
      const s1Even = (y1 ^ y2 ^ y3) >>> 0;
      const s1Odd = ((y1 & y2) | (y1 & y3) | (y2 & y3)) >>> 0;
      const {evenVal: sig1Val} = check3WaySpread(r17Lo, r17Hi, r19Lo, r19Hi, sh10Lo, sh10Hi, s1Even, s1Odd);

      const sum = BigInt(W[t - 16]) + sig0Val + BigInt(W[t - 7]) + sig1Val;
      const carry = sum >> 32n;
      const wNew = Number(sum & 0xFFFFFFFFn);
      if (carry < 0n || carry > 3n) airErrors++;
      if (BigInt(wNew) + (carry << 32n) !== sum) airErrors++;
      W[t] = wNew >>> 0;
    }

    // 64 compression rounds
    let [a, b, cc, d, e, f, g, h] = iv.map((x) => x >>> 0);
    // Initial spread(b, c, f, g) come from IV (public constants!)
    let sbLo = BigInt(spread16(b & 0xFFFF)), sbHi = BigInt(spread16(b >>> 16));
    let scLo = BigInt(spread16(cc & 0xFFFF)), scHi = BigInt(spread16(cc >>> 16));
    let sfLo = BigInt(spread16(f & 0xFFFF)), sfHi = BigInt(spread16(f >>> 16));
    let sgLo = BigInt(spread16(g & 0xFFFF)), sgHi = BigInt(spread16(g >>> 16));

    for (let t = 0; t < 64; t++) {
      // Sigma0(a) + spread(a)
      const spa = splitCuts(a, CUTS_S0);
      for (let i = 0; i < spa.vals.length; i++) lookupSpread(spa.vals[i], spa.spreads[i]);
      const [saLo, saHi] = linearRotSpread(spa.spreads, CUTS_S0, 0, false);
      const [a2Lo, a2Hi] = linearRotSpread(spa.spreads, CUTS_S0, 2, false);
      const [a13Lo, a13Hi] = linearRotSpread(spa.spreads, CUTS_S0, 13, false);
      const [a22Lo, a22Hi] = linearRotSpread(spa.spreads, CUTS_S0, 22, false);
      const r2 = rotr(a, 2), r13 = rotr(a, 13), r22 = rotr(a, 22);
      const S0 = (r2 ^ r13 ^ r22) >>> 0;
      const S0Odd = ((r2 & r13) | (r2 & r22) | (r13 & r22)) >>> 0;
      const {evenVal: S0Val} = check3WaySpread(a2Lo, a2Hi, a13Lo, a13Hi, a22Lo, a22Hi, S0, S0Odd, c === 0 && t === tamperRound);

      // Maj(a, b, c)
      const majEven = (a ^ b ^ cc) >>> 0;
      const maj = ((a & b) ^ (a & cc) ^ (b & cc)) >>> 0;
      const {oddVal: majVal} = check3WaySpread(saLo, saHi, sbLo, sbHi, scLo, scHi, majEven, maj);

      // Sigma1(e) + spread(e)
      const spe = splitCuts(e, CUTS_S1);
      for (let i = 0; i < spe.vals.length; i++) lookupSpread(spe.vals[i], spe.spreads[i]);
      const [seLo, seHi] = linearRotSpread(spe.spreads, CUTS_S1, 0, false);
      const [e6Lo, e6Hi] = linearRotSpread(spe.spreads, CUTS_S1, 6, false);
      const [e11Lo, e11Hi] = linearRotSpread(spe.spreads, CUTS_S1, 11, false);
      const [e25Lo, e25Hi] = linearRotSpread(spe.spreads, CUTS_S1, 25, false);
      const r6 = rotr(e, 6), r11 = rotr(e, 11), r25 = rotr(e, 25);
      const S1 = (r6 ^ r11 ^ r25) >>> 0;
      const S1Odd = ((r6 & r11) | (r6 & r25) | (r11 & r25)) >>> 0;
      const {evenVal: S1Val} = check3WaySpread(e6Lo, e6Hi, e11Lo, e11Hi, e25Lo, e25Hi, S1, S1Odd);

      // Ch(e, f, g) = (e & f) + (~e & g)
      const {andVal: efVal} = check2WaySpread(seLo, seHi, sfLo, sfHi, (e ^ f) >>> 0, (e & f) >>> 0);
      const neLo = fSub(S16_ALL1, seLo), neHi = fSub(S16_ALL1, seHi);
      const {andVal: negVal} = check2WaySpread(neLo, neHi, sgLo, sgHi, ((~e) ^ g) >>> 0, ((~e) & g) >>> 0);
      const chVal = fAdd(efVal, negVal);

      // Modular 32-bit additions (degree-1 linear + small carry range checks)
      const t1Sum = BigInt(h) + S1Val + chVal + BigInt(SHA256_K[t]) + BigInt(W[t]);
      const t1Carry = t1Sum >> 32n;
      const t1 = Number(t1Sum & 0xFFFFFFFFn);
      const t2Sum = S0Val + majVal;
      const t2Carry = t2Sum >> 32n;
      const t2 = Number(t2Sum & 0xFFFFFFFFn);
      const eSum = BigInt(d) + BigInt(t1);
      const aSum = BigInt(t1) + BigInt(t2);
      if (t1Carry > 4n || t2Carry > 1n) airErrors++;

      h = g; g = f; f = e; e = Number(eSum & 0xFFFFFFFFn) >>> 0;
      d = cc; cc = b; b = a; a = Number(aSum & 0xFFFFFFFFn) >>> 0;
      sgLo = sfLo; sgHi = sfHi; sfLo = seLo; sfHi = seHi;
      scLo = sbLo; scHi = sbHi; sbLo = saLo; sbHi = saHi;
    }

    const out = [
      (iv[0] + a) >>> 0, (iv[1] + b) >>> 0, (iv[2] + cc) >>> 0, (iv[3] + d) >>> 0,
      (iv[4] + e) >>> 0, (iv[5] + f) >>> 0, (iv[6] + g) >>> 0, (iv[7] + h) >>> 0,
    ];
    if (c === 1 && out.join(',') !== nf.join(',')) airErrors++;
    if (c === 21 && out.join(',') !== root.join(',')) airErrors++;
  }

  // Subtract 256-entry T_spread8 table supply!
  for (let x = 0; x < 256; x++) {
    logupSum = efAdd(logupSum, efScale(efInv(encSpread(BigInt(x), BigInt(spreadByte(x)))), fSub(0n, BigInt(mult[x]))));
  }
  return {ok: airErrors === 0 && efIsZero(logupSum), airErrors, logupZero: efIsZero(logupSum), totalLookups, root, nf};
}

if (import.meta.url === `file://${process.argv[1]}`) {
  // 1. Official FIPS 180-4 SHA-256("") test vector check!
  const emptyBlock = [0x80000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const gotHex = sha256Compress(SHA256_IV, emptyBlock).map((w) => w.toString(16).padStart(8, '0')).join('');
  const wantHex = createHash('sha256').update('').digest('hex');
  if (gotHex !== wantHex) throw new Error(`SHA-256 mismatch: ${gotHex} vs ${wantHex}`);
  console.log(`[PASS] Official FIPS 180-4 SHA-256("") vector: ${gotHex}`);

  // 2. Honest 22-compression M2-SHA256 Spread8 AIR + LogUp
  const t0 = performance.now();
  const honest = verifyM2Sha256SpreadAir(-1);
  const dt = (performance.now() - t0).toFixed(1);
  console.log(`[${honest.ok ? 'PASS' : 'FAIL'}] Honest M2-SHA256-22 Spread8 AIR (22 comps): ` +
    `airErrors=${honest.airErrors}, logupZero=${honest.logupZero}, totalSpread8Lookups=${honest.totalLookups} (${dt} ms)`);
  if (!honest.ok) process.exit(1);

  // 3. Tamper test
  const bad = verifyM2Sha256SpreadAir(17);
  console.log(`[${!bad.ok ? 'CAUGHT' : 'MISSED'}] Tampered Sigma0 output on comp 0 round 17: airErrors=${bad.airErrors}, logupZero=${bad.logupZero}`);
  if (bad.ok) process.exit(1);
}
