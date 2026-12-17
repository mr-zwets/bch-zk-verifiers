// Layout search for BLS12-381 v2: searches cuts, blob hosts (1 or 2 carriers), K-piece placements, P2S vs P2SH32!
import {readFileSync} from 'node:fs';
import {CHUNK_START, CHUNK_END, K_IDS, NSTATES, STMT_SIZE, ZR_SIZE, NQ_MAX, N_MIN, W, hdrLen, USE_P2S} from './protocol.mjs';

const meas = JSON.parse(readFileSync(process.argv[2]));
const MARGIN = Number(process.env.MARGIN ?? 0.062);
const CAP = 10000 - Number(process.env.CAP_SLACK ?? 0);
const READ_PER_B = 2.2, READ_FIX = 2500;
const P2S = process.env.SEARCH_P2S !== undefined ? process.env.SEARCH_P2S === '1' : USE_P2S;
const RLEN = P2S ? 0 : (meas.R + hdrLen(meas.R));
const LOCK_OVERHEAD = P2S ? (4 * meas.R) : (4 * 35);
const TX_OVERHEAD = 192;
const BLOB = meas.blob;
const isAddE = (e) => [0, 2, 5, 14, 46].includes(e);

const evDense = [], evForced = [];
const WD = 'all15', WF = 'forced:44d3';
const WR = Object.keys(meas.wit).filter((k) => k.startsWith('random') || k === 'dense');
for (const k of [WD, ...WR]) for (const x of meas.wit[k].inputs) for (const v of x.events) evDense[v.e] = Math.max(evDense[v.e] ?? 0, v.op);
for (const x of meas.wit[WF].inputs) for (const v of x.events) evForced[v.e] = v.op;
const allW = [WD, ...WR].map((k) => meas.wit[k].inputs);
// Subtract the baseline blob read cost already embedded in measured prefix before adding candidate blob read cost
const BASE_BLOB_READ = READ_PER_B * (meas.wit[WD].inputs[1].U + meas.wit[WD].inputs[2].U);
const PRE_W = Math.max(...allW.flatMap((xs) => [xs[1].prefix, xs[2].prefix, xs[3].prefix])) - BASE_BLOB_READ;
const SUF_W = Math.max(...allW.map((xs) => xs[1].suffix));
const SUF_T = Math.max(...allW.map((xs) => xs[3].suffix));
const PRE_H = meas.wit[WF].inputs[0].prefix - BASE_BLOB_READ;

const roleOf = (cuts, i) => {
  const c0 = cuts[i], c1 = cuts[i + 1]; const e0 = CHUNK_START[c0], e1 = CHUNK_END[c1 - 1];
  const events = []; for (let e = e0; e <= e1; e++) events.push(e);
  const ns = []; for (let k = c0; k < c1; k++) if (k < NSTATES) ns.push(k);
  const nsl = events.reduce((s, e) => s + 1 + (isAddE(e) ? 1 : 0), 0);
  return {e0, e1, events, G: (i === 0 ? STMT_SIZE : 0) + 288 * ns.length + 96 * nsl, K: (i === 0 ? 0 : 192) + 96 * nsl, CL: i === 3 ? W : 5 * W};
};
const push = (n) => hdrLen(n) + n;

function evalCuts(cuts) {
  const ro = [0, 1, 2, 3].map((i) => roleOf(cuts, i));
  const op = ro.map((r, i) => (i === 0
    ? PRE_H + r.events.reduce((s, e) => s + evForced[e], 0) + SUF_W
    : PRE_W + r.events.reduce((s, e) => s + evDense[e], 0) + (i === 3 ? SUF_T : SUF_W)));
  const fixedB = ro.map((r, i) => push(r.G) + push(r.CL) + RLEN + (i === 0 ? push(ZR_SIZE) + push(48 * N_MIN) : 0));
  const capB = ro.map((r, i) => CAP - (i === 0 ? 48 * (NQ_MAX - N_MIN) : 0));
  return {ro, op, fixedB, capB};
}

const needOf = (o) => Math.ceil(o / (800 * (1 - MARGIN))) - 41;

function place(L, blobHosts) {
  const {ro, fixedB, capB} = L; const op = L.op.slice(); const n = 4;
  const U = fixedB.slice(); const pieces = ro.map(() => []); const blobParts = [];
  const room = (i) => capB[i] - U[i] - 3;
  const rDelta = blobHosts.length === 1 ? (P2S ? -8 : -13) : 0;
  let left = BLOB;
  blobHosts.forEach((h, j) => {
    const last = j === blobHosts.length - 1;
    const def = needOf(op[h]) - U[h] - 3;
    const take = last ? left : Math.max(200, Math.min(left - 200, def, room(h)));
    if (take > room(h)) { blobParts.push(null); return; }
    blobParts.push([h, take]); U[h] += take + 3; left -= take;
  });
  if (blobParts.some((x) => x === null)) return null;
  for (let i = 0; i < n; i++) for (const [h] of blobParts) op[i] += READ_PER_B * U[h];
  const kl = ro.map((r) => r.K);
  for (let i = 0; i < n; i++) {
    const def = needOf(op[i]) - U[i] - 3;
    const take = Math.min(kl[i], Math.max(0, def), room(i));
    if (take >= 48) { pieces[i].push([i, take]); U[i] += take + 3; kl[i] -= take; }
  }
  for (let j = 0; j < n; j++) while (kl[j] > 0) {
    let best = -1, bs = -Infinity;
    for (let i = 0; i < n; i++) {
      if (room(i) < 48 || pieces[j].some(([h]) => h === i)) continue;
      const def = needOf(op[i]) - U[i] - 3;
      const sc = (def > 0 ? 1e6 + def : 0) + (i === j ? 5e5 : 0) + room(i) / 1e3;
      if (sc > bs) { bs = sc; best = i; }
    }
    if (best < 0 || pieces[j].length >= 2) return null;
    const def = needOf(op[best]) - U[best] - 3;
    let take = Math.min(kl[j], room(best));
    if (def > 0 && pieces[j].length === 0 && kl[j] - def >= 48) take = Math.min(take, Math.max(48, def));
    if (kl[j] - take > 0 && kl[j] - take < 48) take = kl[j] - 48;
    pieces[j].push([best, take]); U[best] += take + 3; kl[j] -= take;
    if (best !== j) op[j] += READ_FIX + READ_PER_B * U[best];
  }
  const need = op.map(needOf); const filler = U.map((u, i) => Math.max(0, need[i] - u));
  const extra = 14 * pieces.reduce((s, pc, j) => s + pc.filter(([h]) => h !== j).length, 0) + 6 * filler.filter((x) => x > 0).length;
  U[blobHosts.at(-1)] += extra; blobParts.at(-1)[1] += extra;
  for (let i = 0; i < n; i++) if (filler[i]) filler[i] = Math.max(0, need[i] - U[i]) + 3;
  if (U.some((u, i) => u + filler[i] > capB[i])) return null;
  const sumUnl = U.reduce((s, u, i) => s + u + filler[i], 0) + 48; // +48 for committed nq=45 vs N_MIN=44
  const score = sumUnl + LOCK_OVERHEAD + (P2S ? 4 * rDelta : 0) + TX_OVERHEAD;
  return {U, filler, sumUnl, score, pieces, blobParts, op, need};
}

const res = [];
const HOSTSETS = [[1], [2], [3], [1, 2], [1, 3], [2, 3], [2, 1], [3, 1], [3, 2]];
for (let c1 = 3; c1 <= 9; c1++) for (let c2 = c1 + 4; c2 <= 29; c2++) for (let c3 = c2 + 4; c3 <= 32; c3++) for (const hs of HOSTSETS) {
  const L = evalCuts([0, c1, c2, c3, K_IDS]); const P = place(L, hs); if (!P) continue;
  res.push({cuts: [0, c1, c2, c3, K_IDS], hs, ...P});
}
res.sort((a, b) => a.score - b.score);
console.log(`Search P2S=${P2S} MARGIN=${MARGIN} BLOB=${BLOB}: found ${res.length} valid layouts`);
for (const x of res.slice(0, Number(process.argv[3] ?? 8))) {
  console.log(`score=${x.score} sumU=${x.sumUnl} cuts=${x.cuts} blob=${JSON.stringify(x.blobParts)} U=${x.U.join(',')} fill=${x.filler.join(',')} op=${x.op.map((o) => (o / 1e6).toFixed(2)).join(',')}`);
  console.log(`   '{"bc":false,"p2s":${P2S},"modes":["l","l","l","l"],"cuts":${JSON.stringify(x.cuts)},"place":{"blob":${JSON.stringify(x.blobParts.map(([h]) => h))},"blobLens":${JSON.stringify(x.blobParts.slice(0, -1).map(([, l]) => l))},"K":${JSON.stringify(x.pieces)},"fill":${JSON.stringify(x.filler)}}}'`);
}
