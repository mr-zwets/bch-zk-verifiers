#!/usr/bin/env node
// check-trace.mjs: an execution-level check of opt.compact that does not use compact.mjs (review, 2026-12-09).
// For a valid proof it runs every input of the transaction twice on libauth BCH 2026 (standard): built with the given
// options without `compact`, and with it. For each input it records the instructions the role executes (opcode and
// push data, from the dispatch's role call to the end), leaves out every OP_INVOKE and the identifier push directly
// before it, and requires that both builds give the same sequence. That is NOTES.md §4.1's claim ("the instructions
// executed are the same, in the same order") observed on accepting runs. It says nothing about rejecting runs; those
// rest on the static inverse in compact.mjs.
// usage: node check-trace.mjs --opt OPTIONS_WITH_COMPACT VECTOR.json...     exit code 1 on a difference
import {createHash} from 'node:crypto';
import {createInstructionSetBch2026, createVirtualMachine} from '@bitauth/libauth';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {ROLE_BASE} from './genx.mjs';
import {makePlanA, spendA, parseOpt} from './layoutx.mjs';

const args = process.argv.slice(2);
const optStr = args[args.indexOf('--opt') + 1] ?? '';
const files = args.filter((a, i) => !a.startsWith('--') && args[i - 1] !== '--opt');
if (!args.includes('--opt') || !/(^|,)compact/.test(optStr) || !files.length) { console.error('usage: node check-trace.mjs --opt OPTIONS_WITH_COMPACT VECTOR.json...'); process.exit(2); }
const withC = parseOpt(optStr);
const without = Object.fromEntries(Object.entries(withC).filter(([k]) => !/^(compact|l[hcfq]|maxN)$/.test(k)));

const OP_INVOKE = 0x8a;
let trace = [], started = false, calls = 0;
const is = createInstructionSetBch2026(true);
const operations = Object.fromEntries(Object.entries(is.operations).map(([k, f]) => [k, (s) => {
  const ins = s.instructions[s.ip];
  if (+k === OP_INVOKE) {
    const top = s.stack[s.stack.length - 1];
    const id = top && top.length === 2 ? top[0] | (top[1] << 8) : -1;
    if (!started && id >= ROLE_BASE && id < ROLE_BASE + 100) { started = true; trace = []; calls = 0; return f(s); }   // the dispatch's role call
    calls++;
    if (trace.length && trace[trace.length - 1].push) trace.pop();   // the identifier push of a static call
    return f(s);
  }
  if (started) trace.push({push: ins.opcode <= 0x60 && ins.opcode !== 0x50, key: ins.opcode.toString(16) + (ins.data ? ':' + Buffer.from(ins.data).toString('hex') : '')});
  return f(s);
}]));
const vm = createVirtualMachine({...is, operations});

let bad = 0, total = 0;
for (const path of files) {
  const v = readVector(path); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
  // a token of a statement output (T0 vectors of output profile 3, t0-vectors.mjs) is kept, as in grade-x.mjs
  const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
  const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
  const counts = [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))];
  const run = (opt) => {
    const sp = spendA(vk, makePlanA(vk, counts, {opt}), Buffer.from(v.proof_hex, 'hex'), pis, outputs);
    const tx = sp.txs[0];
    return {bytes: tx.txBytes, inputs: tx.transaction.inputs.map((_, i) => {
      started = false; trace = []; calls = 0;
      const st = vm.evaluate({inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
      const ok = st.error === undefined && st.stack.length === 1 && st.stack[0].length === 1 && st.stack[0][0] === 1;
      return {ok, started, n: trace.length, calls, hash: createHash('sha256').update(trace.map((t) => t.key).join(' ')).digest('hex')};
    })};
  };
  const A = run(without), B = run(withC);
  let same = 0;
  A.inputs.forEach((a, i) => {
    const b = B.inputs[i]; total++;
    if (a.ok && b.ok && a.started && b.started && a.n > 0 && a.n === b.n && a.hash === b.hash) { same++; return; }
    bad++; console.log(`   input ${i}: without compact ok ${a.ok}, ${a.n} instructions, ${a.calls} calls; with compact ok ${b.ok}, ${b.n} instructions, ${b.calls} calls: DIFFERENT`);
  });
  console.log(`${path.split('/').pop()}: ${same}/${A.inputs.length} inputs execute the same instruction sequence (${A.bytes} B without compact, ${B.bytes} B with; calls per transaction ${A.inputs.reduce((x, y) => x + y.calls, 0)} -> ${B.inputs.reduce((x, y) => x + y.calls, 0)})`);
}
console.log(`check-trace [${optStr}]: ${total - bad}/${total} inputs the same`);
process.exit(bad ? 1 : 0);
