#!/usr/bin/env node
// trace-invariance.mjs: is the executed instruction sequence of every input the same for every valid proof?
// (SOUNDNESS-T8-ADDENDUM-1.md, item 7: the op-cost of an input then varies only through the byte lengths of the
// values it handles, not through what it executes.) Measurement only: it runs valid proofs, builds nothing new.
// For each vector it builds the transaction with the given options, runs every input on libauth BCH 2026 (standard)
// and records, from the dispatch's role call to the end, every executed instruction (opcode and the push data in the
// code). It then requires one sequence per input index and number of transaction outputs (HEAD serializes the outputs
// for CTX in a loop, so its sequence depends on the output count, which the statement fixes, not the proof), and prints
// the op-cost range per input.
// usage: node trace-invariance.mjs --opt OPTIONS VECTOR.json...      exit code 1 if an input has two sequences
import {createHash} from 'node:crypto';
import {createInstructionSetBch2026, createVirtualMachine} from '@bitauth/libauth';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {ROLE_BASE} from './genx.mjs';
import {makePlanA, spendA, parseOpt} from './layoutx.mjs';

const args = process.argv.slice(2);
const optStr = args.includes('--opt') ? args[args.indexOf('--opt') + 1] : '';
const files = args.filter((a, i) => !a.startsWith('--') && args[i - 1] !== '--opt');
if (!files.length) { console.error('usage: node trace-invariance.mjs --opt OPTIONS VECTOR.json...'); process.exit(2); }
const opt = parseOpt(optStr);
const OP_INVOKE = 0x8a;
let h = null, n = 0, started = false;
const is = createInstructionSetBch2026(true);
const operations = Object.fromEntries(Object.entries(is.operations).map(([k, f]) => [k, (s) => {
  const ins = s.instructions[s.ip];
  if (+k === OP_INVOKE && !started) {
    const top = s.stack[s.stack.length - 1];
    const id = top && top.length === 2 ? top[0] | (top[1] << 8) : -1;
    if (id >= ROLE_BASE && id < ROLE_BASE + 100) { started = true; h = createHash('sha256'); n = 0; return f(s); }
  }
  if (started) { h.update(ins.opcode.toString(16) + (ins.data ? ':' + Buffer.from(ins.data).toString('hex') : '') + ' '); n++; }
  return f(s);
}]));
const vm = createVirtualMachine({...is, operations});
const per = new Map();   // 'input index, outputs' -> {seqs: Map(hash -> [vector names]), n: Set, lo, hi, budget}
for (const path of files) {
  const v = readVector(path); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
  // a token of a statement output (T0 vectors of output profile 3, t0-vectors.mjs) is kept, as in grade-x.mjs
  const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
  const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
  const counts = [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))];
  const sp = spendA(vk, makePlanA(vk, counts, {opt}), Buffer.from(v.proof_hex, 'hex'), pis, outputs);
  const tx = sp.txs[0];
  tx.transaction.inputs.forEach((inp, i) => {
    started = false; h = null; n = 0;
    const st = vm.evaluate({inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
    const ok = st.error === undefined && st.stack.length === 1 && st.stack[0].length === 1 && st.stack[0][0] === 1;
    if (!ok || !started) throw new Error(`${path}: input ${i} did not accept (${st.error ?? 'stack'})`);
    const key = h.digest('hex').slice(0, 16), cost = st.metrics.operationCost;
    const budget = (41 + inp.unlockingBytecode.length) * 800;
    const pk = `input ${i}, ${outputs.length} output(s)`;
    const e = per.get(pk) ?? {seqs: new Map(), n: new Set(), lo: Infinity, hi: -Infinity, budget, nv: 0};
    e.nv++;
    if (!e.seqs.has(key)) e.seqs.set(key, []);
    e.seqs.get(key).push(path.split('/').pop().slice(0, 5)); e.n.add(n);
    e.lo = Math.min(e.lo, cost); e.hi = Math.max(e.hi, cost); per.set(pk, e);
  });
}
let bad = 0;
console.log(`trace-invariance [${optStr || 'none'}], ${files.length} vectors (libauth op-cost, without the OP_DEFINE body bytes)`);
for (const [i, e] of per) {
  if (e.seqs.size !== 1) bad++;
  console.log(`  ${i} (${e.nv} vectors): ${e.seqs.size} instruction sequence(s)${e.seqs.size > 1 ? ' ' + JSON.stringify([...e.seqs.values()]) : ''}, ${[...e.n].join('/')} instructions; op-cost ${e.lo}..${e.hi} (spread ${e.hi - e.lo}), budget ${e.budget}`);
}
console.log(bad ? `${bad} group(s) execute different sequences for different proofs` : 'every input executes one instruction sequence for all vectors with the same number of outputs');
process.exit(bad ? 1 : 0);
