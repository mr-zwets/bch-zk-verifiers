#!/usr/bin/env node
// owner-trace.mjs: an execution-level reading of the owner checks that the layout options add (second review,
// 2026-12-09; SOUNDNESS-T8-ADDENDUM-1.md Lemma 9', Lemma PER, section 3.1). No proof is changed. For each valid
// vector the deployed transaction runs on libauth BCH 2026 (standard) with OP_INVOKE, OP_NUMEQUALVERIFY,
// OP_EQUALVERIFY, OP_MOD and OP_SHA256 instrumented, and the values the owners compare are checked against values
// computed here from the reference model (modela.mjs airPartsN, the field of modeln.mjs):
//   model   A_[0,16) alpha^37 + A_[16,23) alpha^30 + A_[23,53) = A_[0,53) (one range); exponents 36 or 31 do not
//   HEAD    multiplies the ACC_1 it reads from input 1 exactly once, by alpha^37, and ACC_2 exactly once, by alpha^30
//           (exponent C - hi_j); its last three NUMEQUALVERIFY compare the lanes of the full fold A_[0,53) on both sides
//   TRN     in every input that runs the transcript (0..3): the first three words reduced mod a power of two are
//           reduced mod 2^28, 2^13, 2^23 in this order and compared with 0; each word is the big-endian value of
//           bytes 24..31 of SHA-256(32-byte state || 8-byte witness) for the batch, commit and query witness; 18
//           index words follow
//   CODE 1  compares one 264-byte string with its PER push; both equal the model's periodic values (coefficient
//           form), canonical 8-byte lanes; compares ENC(result) with its ACC push = model A_[0,16)
//   CODE 2  compares ENC(result) with its ACC push = model A_[16,23)
// The constants (ranges 16:23, exponents, bit counts) are those of the candidate B28 + P1.
// usage: node owner-trace.mjs VECTOR.json...     exit code 1 on a failed check
import {createHash} from 'node:crypto';
import {createInstructionSetBch2026, createVirtualMachine, vmNumberToBigInt} from '@bitauth/libauth';
import {readVector} from '../layoutn.mjs';
import {vkxA, airPartsN} from '../modela.mjs';
import {makePlanA, spendA, parseOpt, perBytes} from './layoutx.mjs';

const P = (1n << 64n) - (1n << 32n) + 1n;
const P1 = 'ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50';
const RANGES = [[0, 16], [16, 23], [23, 53]], POW = [28, 13, 23];
const hx = (b) => Buffer.from(b).toString('hex');
const num = (b) => vmNumberToBigInt(b, {requireMinimalEncoding: false, maximumVmNumberByteLength: 10000});
const sha = (b) => createHash('sha256').update(b).digest();
let fails = 0, checks = 0;
const ok = (c, what) => { checks++; if (!c) { fails++; console.log('FAIL ' + what); } };
const files = process.argv.slice(2);
if (!files.length) { console.error('usage: node owner-trace.mjs VECTOR.json...'); process.exit(2); }

for (const file of files) {
  const name = file.split('/').pop();
  const v = readVector(file), vk = vkxA(v), pis = v.public_values.flat().map(BigInt), F = vk.F;
  if (vk.C !== 53 || vk.Q !== 18 || vk.bpow !== 28 || vk.cpow !== 13 || vk.qpow !== 23) throw new Error(`${name}: not a B28 vector`);
  const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
  const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
  const counts = [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))];
  const sp = spendA(vk, makePlanA(vk, counts, {opt: parseOpt(P1)}), Buffer.from(v.proof_hex, 'hex'), pis, outputs);
  const tx = sp.txs[0], enc = sp.enc, t = enc.t, pr = enc.pr;
  // ---- model ----
  const lanes = (A) => A.map((x) => ((x % P) + P) % P);
  const eq3 = (a, b) => a.length === 3 && b.length === 3 && a.every((x, i) => x === b[i]);
  const a37 = F.pow(t.alpha, 37n), a30 = F.pow(t.alpha, 30n);
  const [A1, A2, AH] = airPartsN(vk, pr, enc.c, t, pis, RANGES);
  const [AF] = airPartsN(vk, pr, enc.c, t, pis, [[0, 53]]);
  ok(F.eq(F.add(F.add(F.mul(A1, a37), F.mul(A2, a30)), AH), AF), `${name}: model: the three ranges recombine to the full fold`);
  ok(!F.eq(F.add(F.add(F.mul(A1, F.pow(t.alpha, 36n)), F.mul(A2, a30)), AH), AF) && !F.eq(F.add(F.add(F.mul(A1, a37), F.mul(A2, F.pow(t.alpha, 31n))), AH), AF), `${name}: model: exponents 36 or 31 do not give the full fold`);
  const perModel = perBytes(vk, enc, sp.pg.perOrder);
  const idMULE = sp.pg.table.find((f) => f.name === 'MULE').id;
  // ---- instrumented VM ----
  const is = createInstructionSetBch2026(true);
  let rec = null;
  const wrap = (code, fn) => { const f = is.operations[code]; return (s) => { fn(s); return f(s); }; };
  const vm = createVirtualMachine({...is, operations: {...is.operations,
    [0x8a]: wrap(0x8a, (s) => { const top = s.stack[s.stack.length - 1]; if (top && top.length <= 2 && Number(num(top)) === idMULE && s.stack.length >= 7) rec.mule.push(s.stack.slice(-7, -1).map(num)); }),
    [0x9d]: wrap(0x9d, (s) => { rec.neq.push(s.stack.slice(-2).map(num)); }),
    [0x88]: wrap(0x88, (s) => { rec.eqv.push(s.stack.slice(-2).map(hx)); }),
    [0x97]: wrap(0x97, (s) => { rec.mod.push(s.stack.slice(-2).map(num)); }),
    [0xa8]: wrap(0xa8, (s) => { rec.sha.push(Buffer.from(s.stack[s.stack.length - 1])); }),
  }});
  const run = (i) => { rec = {mule: [], neq: [], eqv: [], mod: [], sha: []}; const st = vm.evaluate({inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction}); return {acc: st.error === undefined && st.stack.length === 1 && st.stack[0].length === 1 && st.stack[0][0] === 1, rec}; };
  const wit = [pr.BPOW, pr.CPOW, pr.QPOW].map((b) => Buffer.from(b));
  for (const i of [0, 1, 2, 3]) {
    const r = run(i);
    ok(r.acc, `${name}: input ${i} accepts`);
    // PoW in TRN
    const seq = r.rec.mod.filter(([, m]) => POW.some((g) => m === 1n << BigInt(g)));
    const first = seq.slice(0, 3).map(([x, m]) => [x, m.toString(2).length - 1]);
    ok(first.length === 3 && first.every(([x, g], k) => g === POW[k] && x % (1n << BigInt(g)) === 0n), `${name}: input ${i}: PoW checks of 28, 13, 23 bits in this order`);
    ok(seq.length === 3 + vk.Q, `${name}: input ${i}: 3 PoW words and ${vk.Q} index words (found ${seq.length})`);
    first.forEach(([x], k) => ok(r.rec.sha.some((b) => b.length === 40 && b.subarray(32).equals(wit[k]) && BigInt('0x' + sha(b).subarray(24).toString('hex')) === x), `${name}: input ${i}: PoW word ${k} = bytes 24..31 of SHA-256(state || witness)`));
    if (i === 0) {
      const acc1 = lanes(A1), acc2 = lanes(A2), other = (x, a) => (eq3(x.slice(0, 3), a) ? x.slice(3) : x.slice(0, 3));
      const m1 = r.rec.mule.filter((x) => eq3(x.slice(0, 3), acc1) || eq3(x.slice(3), acc1)), m2 = r.rec.mule.filter((x) => eq3(x.slice(0, 3), acc2) || eq3(x.slice(3), acc2));
      ok(m1.length === 1 && eq3(other(m1[0], acc1), lanes(a37)), `${name}: HEAD multiplies ACC_1 once, by alpha^37 (found ${m1.length})`);
      ok(m2.length === 1 && eq3(other(m2[0], acc2), lanes(a30)), `${name}: HEAD multiplies ACC_2 once, by alpha^30 (found ${m2.length})`);
      const last3 = r.rec.neq.slice(-3);
      ok(last3.length === 3 && last3.every(([a, b]) => a === b) && last3.map(([a]) => String(a)).sort().join() === lanes(AF).map(String).sort().join(), `${name}: HEAD's last three NUMEQUALVERIFY compare the lanes of the full fold`);
    }
    if (i === 1) {
      const per = r.rec.eqv.filter(([a, b]) => a.length === 2 * perModel.length && b.length === 2 * perModel.length);
      ok(per.length === 1 && per[0][0] === per[0][1] && per[0][0] === perModel.toString('hex'), `${name}: CODE 1 compares its computed periodic values with its PER push (= the model's)`);
    }
    if (i === 1 || i === 2) ok(r.rec.eqv.some(([a, b]) => a === b && a === hx(enc.ACC[i - 1])), `${name}: CODE ${i} compares ENC(result) with its ACC push (= the model's range value)`);
  }
  console.log(`${name}: ${checks - fails}/${checks} so far`);
}
console.log(`owner-trace [${P1}]: ${checks - fails}/${checks} checks passed on ${files.length} vector(s)`);
process.exit(fails ? 1 : 0);
