#!/usr/bin/env node
// path-sharing.mjs: how many Merkle path digests a whole-proof multiproof below the cap would need, against the full
// paths layout a' pushes. This is the upper bound of what any path-sharing layout could save at these parameters.
// Counting only; nothing is built.  usage: node path-sharing.mjs VECTOR.json...
import {readVector} from '../layoutn.mjs';
import {vkxA, encodeA} from '../modela.mjs';
let tFull = 0, tMulti = 0, tIn = 0, n = 0;
for (const path of process.argv.slice(2)) {
  const v = readVector(path); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
  const enc = encodeA(vk, Buffer.from(v.proof_hex, 'hex'), pis, null);
  let full = 0, multi = 0, inInput = 0;
  for (const tr of vk.trees) {
    const levels = tr.depth - tr.capH, leaves = enc.idx.map((i) => i >>> tr.shift);
    const need = (ls) => { let cnt = 0, cur = new Set(ls); for (let l = 0; l < levels; l++) { for (const k of cur) if (!cur.has(k ^ 1)) cnt++; cur = new Set([...cur].map((k) => k >>> 1)); } return cnt; };
    full += leaves.length * levels; multi += need(leaves);
    for (let q = 0; q < leaves.length; q += 3) inInput += need(leaves.slice(q, q + 3));   // sharing inside one QRY input (3 queries, transcript order)
  }
  console.log(`${path.split('/').pop()}: full paths ${full} digests (${full * 32} B); one multiproof for all queries ${multi} (${(full - multi) * 32} B less); sharing only inside each 3-query input ${inInput} (${(full - inInput) * 32} B less)`);
  tFull += full; tMulti += multi; tIn += inInput; n++;
}
console.log(`mean over ${n} proofs: multiproof saves ${((tFull - tMulti) * 32 / n).toFixed(0)} B, per-input sharing saves ${((tFull - tIn) * 32 / n).toFixed(0)} B, of ${tFull * 32 / n} B of paths`);
