#!/usr/bin/env node
// pow-reject.mjs: checks on the PoW bit counts of a parameter set (added in the review of exp-params).
// The tamper sweep (test-a.mjs) flips PoW witness bytes. That also changes every later challenge, so it does not show
// which bit counts the scripts check. Two checks here, neither an attack:
// 1. Constructive: the PoW checks compiled into the code blobs are counted by their byte pattern and must equal the
//    set's bit counts (batch, one per fold round, query).
// 2. Plain rejection: honest proofs of the SAME statement under sets that differ from the set under test in exactly
//    one PoW bit count (a weaker one) are run under the scripts, the a' model and the JS reference verifier of the
//    set under test. Every one must be rejected. Each is also run under its own verifying key (control: accepted),
//    so a rejection is not a broken vector.
//    What this does and does not show: at the Plonky3 pin the PCS and FRI domain separators contain the PoW bit
//    counts, so such a proof has another transcript from the separator on. It is rejected at the first PoW check
//    after that point (a weaker query PoW fails at the commit PoW), and the test cannot tell the separator from the
//    bit-count check. Check 1 is the direct evidence for the bit counts.
// usage: node pow-reject.mjs [--out FILE] SET_VECTOR.json WEAKER_VECTOR.json...
import {writeFileSync} from 'node:fs';
import {readVector} from '../onchain/layoutn.mjs';
import {vkxA, verifyModelA} from '../onchain/modela.mjs';
import {makePlanA, programA, spendA, evaluateTxA, verifyTxA} from '../onchain/layouta.mjs';
import {runCase, vkFromVector} from '../verifier/verify-batch.mjs';

const args = process.argv.slice(2);
const oi = args.indexOf('--out'); const outFile = oi >= 0 ? args[oi + 1] : null;
const files = args.filter((a, i) => a !== '--out' && args[i - 1] !== '--out');
const [setFile, ...weak] = files;
const v = readVector(setFile), vk = vkxA(v), ref = vkFromVector(v);
const pis = v.public_values.flat().map(BigInt);
const outs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis)}));
const planOf = (k) => makePlanA(k, [Array.from({length: Math.ceil(k.Q / 3)}, (_, i) => Math.min(3, k.Q - 3 * i))]);
const plan = planOf(vk);
const bits = (k) => ({batch: k.bpow, commit: k.cpow, query: k.qpow});
const roleOf = (i) => (i === 0 ? 'HEAD' : i <= plan.nc ? `CODE${i}` : i === plan.nc + 1 ? 'FIN' : 'QRY');
// standard + consensus VM on every input and whole-transaction verification (the grade-a criterion without budgets)
const acceptsStd = (k, pl, buf, pv) => { const tx = spendA(k, pl, buf, pv, outs).txs[0]; return ['bchStd', 'bchCons'].every((vm) => evaluateTxA(tx, vm).every((r) => r.accepted)) && verifyTxA(tx, 'bchStd') === true; };

const rows = []; let bad = 0;
// constructive check: the PoW checks compiled into the code blobs carry the set's bit counts. genn.mjs powCheck emits
// <2^g> OP_MOD OP_0 OP_NUMEQUALVERIFY on the 8-byte sample; count that pattern for every g in 1..40.
const scriptNum = (n) => { if (n <= 16n) return [0x50 + Number(n)]; const b = []; for (let x = n; x > 0n; x >>= 8n) b.push(Number(x & 0xffn)); if (b[b.length - 1] & 0x80) b.push(0); return [b.length, ...b]; };
const compiledPow = (k, pl, pv) => {
  const all = Buffer.concat(programA(k, pv, pl).code.map((c) => Buffer.from(c))); const out = [];
  for (let g = 1; g <= 40; g++) { const pat = Buffer.from([...scriptNum(1n << BigInt(g)), 0x97, 0x00, 0x9d]); for (let i = all.indexOf(pat); i >= 0; i = all.indexOf(pat, i + 1)) out.push(g); }
  return out;
};
const compiled = compiledPow(vk, plan, pis), want = [vk.bpow, ...vk.logArities.map(() => vk.cpow), vk.qpow].filter(Boolean).sort((x, y) => x - y);
const compiledOk = JSON.stringify(compiled) === JSON.stringify(want);
console.log(`compiled PoW checks (bit counts found in the code blobs): ${JSON.stringify(compiled)}; the set's: ${JSON.stringify(want)}: ${compiledOk ? 'equal' : 'DIFFERENT'}`);
if (!compiledOk) bad++;
const self = acceptsStd(vk, plan, Buffer.from(v.proof_hex, 'hex'), pis);
console.log(`${setFile.split('/').pop()}: set under test ${v.set.name}, PoW bits ${JSON.stringify(bits(vk))}; its own proof: ${self ? 'ACCEPT' : 'reject'}`);
if (!self) bad++;
for (const f of weak) {
  const w = readVector(f), wk = vkxA(w), buf = Buffer.from(w.proof_hex, 'hex');
  const wp = w.public_values.flat().map(BigInt);
  const diff = Object.entries(bits(wk)).filter(([k, b]) => b !== bits(vk)[k]).map(([k, b]) => `${k} ${b} (set: ${bits(vk)[k]})`);
  const sameRest = wp.every((x, i) => x === pis[i]) && wk.Q === vk.Q && wk.logBlowup === vk.logBlowup && wk.capHeight === vk.capHeight && JSON.stringify(wk.logArities) === JSON.stringify(vk.logArities) && wk.L === vk.L;
  if (!sameRest || diff.length !== 1) throw new Error(`${f}: must be the same statement and differ from the set in exactly one PoW bit count (differs: ${diff.join(', ') || 'none'})`);
  // under the scripts of the set under test, limit-free VM: a rejection is a failed check, not an exceeded limit
  const tx = spendA(vk, plan, buf, wp, outs).txs[0];
  const r = evaluateTxA(tx, 'looseStd'); const rej = r.map((x, i) => (x.accepted ? null : `in${i} ${roleOf(i)}`)).filter(Boolean);
  const chain = rej.length === 0;
  const model = verifyModelA(vk, buf, wp, plan.parts);
  const rf = runCase(ref, w, null);
  const control = acceptsStd(wk, planOf(wk), buf, wp);
  const ok = !chain && !model.ok && !rf.accept && control && rej.includes('in0 HEAD');   // HEAD owns the transcript and every PoW check
  if (!ok) bad++;
  rows.push({vector: f.split('/').pop(), set: w.set.name, differs: diff[0], chain: chain ? 'ACCEPT' : 'reject', rejectingInputs: rej, headError: String(r[0].error ?? ''),
    model: model.ok ? 'ACCEPT' : 'reject', modelReason: model.reason ?? null, reference: rf.accept ? 'ACCEPT' : 'reject', referenceReason: rf.why ?? null, controlOwnVk: control ? 'ACCEPT' : 'reject', ok});
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${w.set.name}: ${diff[0]}; chain ${chain ? 'ACCEPT' : `reject (${rej.join(', ')})`}; model ${model.ok ? 'ACCEPT' : `reject (${model.reason})`}; reference ${rf.accept ? 'ACCEPT' : `reject (${rf.why})`}; control under its own VK: ${control ? 'ACCEPT' : 'reject'}`);
}
console.log(`pow-reject: ${weak.length} weaker-PoW proofs, ${bad} unexpected`);
if (outFile) writeFileSync(outFile, JSON.stringify({setVector: setFile.split('/').pop(), set: v.set.name, powBits: bits(vk), ownProofAccepted: self, compiledPowChecks: compiled, compiledPowChecksEqualSet: compiledOk, rows, unexpected: bad}, null, 1) + '\n');
process.exit(bad ? 1 : 0);
