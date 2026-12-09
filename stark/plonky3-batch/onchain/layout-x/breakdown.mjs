#!/usr/bin/env node
// breakdown.mjs: where the bytes of a layout a' transaction go, per input role. Every byte of the encoded
// transaction is put in exactly one class; the classes must add up to the transaction size (asserted).
//   proof      proof data the prover's proof contains: Merkle caps, opened values (OOD), PoW witnesses, final
//              polynomial, opened rows with their salts, FRI sibling values with their salt
//   paths      Merkle path digests (full paths below the cap)
//   hint       the per-query inverse hint T
//   statement  NF and CTXW
//   published  values an input computes and publishes for the others: TBL (FIN), ACC (CODE)
//   code       the code blobs: logic (opcodes, pushes of at most 4 bytes), constants (longer pushes, header
//              included), framing (per function: the body's push header, the identifier push, OP_DEFINE), dispatch
//   pad        padding (none in layout a' for M1)
//   push       push headers of the unlocking items
//   tx         version, locktime, counts, per input 36 B outpoint + 4 B sequence + the script length, the outputs
// usage: node breakdown.mjs [--opt a,b] [--json FILE] VECTOR.json
import {writeFileSync} from 'node:fs';
import {encodeDataPush} from '@bitauth/libauth';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {makePlanA, spendA, parseOpt} from './layoutx.mjs';
import {decode} from './compact.mjs';

const args = process.argv.slice(2);
const argOf = (k, d) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : d; };
const files = args.filter((a, i) => !a.startsWith('--') && !['--opt', '--json'].includes(args[i - 1]));
const OPT = parseOpt(argOf('--opt', ''));
const hdr = (n) => encodeDataPush(new Uint8Array(n)).length - n;
const varint = (n) => (n < 0xfd ? 1 : n <= 0xffff ? 3 : 5);

export function breakdown(vk, plan, sp) {
  const tx = sp.txs[0], pg = sp.pg, nc = plan.nc;
  const roles = {}; const add = (role, cls, n) => { const r = (roles[role] ??= {}); r[cls] = (r[cls] ?? 0) + n; };
  // code blobs: classify every byte
  const codeCls = {logic: 0, constants: 0, framing: 0, dispatch: pg.dispatch.length};
  for (const f of pg.table) {
    for (const x of decode(f.body)) { if (x.push !== undefined && x.push.length > 4) codeCls.constants += x.bytes.length; else codeCls.logic += x.bytes.length; }
    codeCls.framing += hdr(f.body.length) + encodeDataPush(Uint8Array.from(Buffer.from(f.id.toString(16).padStart(f.id > 255 ? 4 : 2, '0'), 'hex'))).length - (f.id >= 1 && f.id <= 16 ? 1 : 0) + 1;
  }
  const codeTotal = pg.code.reduce((a, c) => a + c.length, 0);
  // framing computed from the blobs to be exact: total - bodies - dispatch
  codeCls.framing = codeTotal - codeCls.logic - codeCls.constants - codeCls.dispatch;
  const saltB = 8 * (vk.salt ?? 0);
  const nMat = vk.rounds.reduce((a, r) => a + r.matrices.length, 0);
  tx.unl.forEach((u, i) => {
    const role = i === 0 ? 'HEAD' : i <= nc ? 'CODE' : i === nc + 1 ? 'FIN' : 'QRY';
    const items = sp.wit[0][i];
    let seen = 0;
    items.forEach((it, k) => {
      const n = it.length; seen += n + hdr(n); add(role, 'push', hdr(n));
      if (role === 'HEAD') { const nm = pg.hItems[k][0]; add(role, nm === 'NF' || nm === 'CTXW' ? 'statement' : 'proof', n); if (/ROOTS/.test(nm)) add(role, '(caps)', n); }
      else if (role === 'CODE') add(role, k === 0 ? 'code' : 'published', n);
      else if (role === 'FIN') add(role, k === 0 ? 'proof' : pg.fItems[k]?.[0] === 'TBL' ? 'published' : 'pad', n);
      else if (n === vk.blob.total) { add(role, 'proof', n - vk.blob.hints); add(role, 'hint', vk.blob.hints); add(role, '(salts)', saltB * nMat + vk.blob.fri.length * saltB); }
      else if (n === vk.pathB || n === vk.h) add(role, 'paths', n);
      else add(role, 'pad', n);
    });
    if (seen !== u.length) throw new Error('breakdown: unlocking of input ' + i);
    add(role, 'tx', 36 + 4 + varint(u.length));
    add(role, 'inputs', 1);
  });
  const outs = tx.transaction.outputs.reduce((a, o) => a + 8 + varint(o.lockingBytecode.length) + o.lockingBytecode.length + (o.token ? 34 : 0), 0);
  const fixed = 4 + 4 + varint(tx.transaction.inputs.length) + varint(tx.transaction.outputs.length) + outs;
  const CLS = ['proof', 'paths', 'hint', 'statement', 'published', 'code', 'pad', 'push', 'tx'];
  const total = Object.fromEntries(CLS.map((c) => [c, Object.values(roles).reduce((a, r) => a + (r[c] ?? 0), 0)]));
  total.tx += fixed;
  const sum = CLS.reduce((a, c) => a + total[c], 0);
  if (sum !== tx.txBytes) throw new Error(`breakdown: classes add up to ${sum}, transaction is ${tx.txBytes} B`);
  return {txBytes: tx.txBytes, inputs: tx.unl.length, roles, total, code: {total: codeTotal, ...codeCls, functions: pg.table.length}, txFixed: fixed,
    notes: {caps: roles.HEAD['(caps)'], saltsInProof: roles.QRY['(salts)'], queries: vk.Q, pathDigestsPerQuery: vk.pathB / vk.h}};
}

if (import.meta.url === `file://${process.argv[1]}`) {
  for (const path of files) {
    const v = readVector(path); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
    const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis)}));
    const plan = makePlanA(vk, [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))], {opt: OPT});
    const sp = spendA(vk, plan, Buffer.from(v.proof_hex, 'hex'), pis, outputs);
    const b = breakdown(vk, plan, sp);
    const CLS = ['proof', 'paths', 'hint', 'statement', 'published', 'code', 'pad', 'push', 'tx'];
    console.log(`${path.split('/').pop()}${argOf('--opt') ? ' [' + argOf('--opt') + ']' : ''}: ${b.txBytes} B, ${b.inputs} inputs`);
    console.log(['role', 'n', ...CLS, 'sum'].map((x) => x.padStart(10)).join(''));
    for (const [role, r] of Object.entries(b.roles)) console.log([role, r.inputs, ...CLS.map((c) => r[c] ?? 0), CLS.reduce((a, c) => a + (r[c] ?? 0), 0)].map((x) => String(x).padStart(10)).join(''));
    console.log(['(fixed)', '', ...CLS.map((c) => (c === 'tx' ? b.txFixed : 0)), b.txFixed].map((x) => String(x).padStart(10)).join(''));
    console.log(['total', b.inputs, ...CLS.map((c) => b.total[c]), b.txBytes].map((x) => String(x).padStart(10)).join(''));
    console.log(['%', '', ...CLS.map((c) => (100 * b.total[c] / b.txBytes).toFixed(1)), '100'].map((x) => String(x).padStart(10)).join(''));
    console.log(`code ${b.code.total} B in ${b.code.functions} functions: logic ${b.code.logic}, constants ${b.code.constants}, framing ${b.code.framing}, dispatch ${b.code.dispatch}`);
    console.log(`inside "proof": Merkle caps ${b.notes.caps} B (HEAD), salts ${b.notes.saltsInProof} B (QRY inputs); ${b.notes.queries} queries, ${b.notes.pathDigestsPerQuery} path digests per query`);
    if (argOf('--json')) writeFileSync(argOf('--json'), JSON.stringify({vector: path.split('/').pop(), opt: OPT, ...b}, null, 1) + '\n');
  }
}
