#!/usr/bin/env node
// inline-check.mjs: a static check of opt.compact on the deployed bytes that does not use compact.mjs (second review,
// 2026-12-09). It complements check-trace.mjs, which observes accepting runs only: this check covers every run.
//
// For one valid statement it takes the transaction that layoutx.mjs builds with the given options and reads only its
// bytes: R (the locking bytecode of the coins) and the two blobs (first push of inputs 1 and 2). With its own
// instruction decoder it
//   1. rebuilds R from the blob lengths and SHA-256 hashes and requires byte equality;
//   2. parses each blob as `<body> <id> OP_DEFINE` ... and the dispatch at the end of the last blob; every identifier
//      is defined once; the dispatch is the expected literal for the input count;
//   3. requires every body and the dispatch to have balanced IF/ENDIF and BEGIN/UNTIL (then a static call acts as the
//      inlined body does);
//   4. requires that no body holds an opcode whose effect depends on where it sits (OP_RETURN, OP_NOP, OP_DEFINE,
//      OP_CODESEPARATOR, OP_ACTIVEBYTECODE, signature checks) or an opcode without a name in the assembler's table;
//   5. finds the computed OP_INVOKEs (an OP_INVOKE not directly preceded by a push): one body (D_RUN) and the
//      dispatch; every constraint-program chunk pushed before a D_RUN call parses as whole DAG instructions whose op
//      bytes are 100..113 (operand lengths read from the op bodies), so D_RUN can only invoke those identifiers; the
//      dispatch can only invoke 1000 .. 1000 + inputs - 1;
//   6. inlines every static call (a push directly followed by OP_INVOKE) recursively, for each of these computed-call
//      targets, in the deployed table and in the table of the same options without `compact`, and requires the two
//      fully inlined byte strings to be equal. Then both builds execute the same instructions on the same stacks,
//      apart from the call pairs, whatever the witness is (SOUNDNESS-T8-ADDENDUM-1.md Lemma C).
// No proof is changed. usage: node inline-check.mjs --opt OPTIONS_WITH_COMPACT VECTOR.json     exit code 1 on a failure
import {createHash} from 'node:crypto';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {OP} from '../lib/asm.mjs';
import {makePlanA, spendA, parseOpt} from './layoutx.mjs';

const args = process.argv.slice(2);
const optStr = args[args.indexOf('--opt') + 1] ?? '';
const file = args.find((a, i) => !a.startsWith('--') && args[i - 1] !== '--opt');
if (!args.includes('--opt') || !/(^|,)compact/.test(optStr) || !file) { console.error('usage: node inline-check.mjs --opt OPTIONS_WITH_COMPACT VECTOR.json'); process.exit(2); }
const withC = parseOpt(optStr);
const without = Object.fromEntries(Object.entries(withC).filter(([k]) => !/^(compact|l[hcfq]|maxN|c2p)$/.test(k)));

const v = readVector(file), vk = vkxA(v), pis = v.public_values.flat().map(BigInt);
const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
const counts = [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))];
const build = (opt, loose = false) => spendA(vk, makePlanA(vk, counts, {opt}), Buffer.from(v.proof_hex, 'hex'), pis, outputs, loose ? {gen: {looseBlob: true}} : {}).txs[0];

let fails = 0, n = 0;
const ok = (cond, what) => { n++; if (!cond) fails++; console.log(`${cond ? 'ok  ' : 'FAIL'} ${what}`); };
const hx = (b) => Buffer.from(b).toString('hex');
const NAME = {}; for (const [k, c] of Object.entries(OP)) NAME[c] ??= k;

// ---------- own decoder: [{o: opcode, data?: pushed item, bytes: the instruction's bytes}] ----------
function dec(b) {
  const out = []; let i = 0;
  const push = (h, len) => { if (i + h + len > b.length) throw new Error('truncated push'); out.push({o: b[i], data: b.subarray(i + h, i + h + len), bytes: b.subarray(i, i + h + len)}); i += h + len; };
  while (i < b.length) {
    const o = b[i];
    if (o >= 1 && o <= 75) push(1, o);
    else if (o === 0x4c) push(2, b[i + 1]);
    else if (o === 0x4d) push(3, b[i + 1] | (b[i + 2] << 8));
    else if (o === 0x4e) throw new Error('PUSHDATA4');
    else { out.push({o, bytes: b.subarray(i, i + 1), ...(o === 0x00 ? {data: new Uint8Array(0)} : o === 0x4f ? {data: Uint8Array.of(0x81)} : o >= 0x51 && o <= 0x60 ? {data: Uint8Array.of(o - 0x50)} : {})}); i++; }
  }
  return out;
}
const isPush = (x) => x.data !== undefined;
const OP_DEFINE = 0x89, OP_INVOKE = 0x8a;
// minimal pushes of a number and of data (own encoder, for the expected R and dispatch)
const numBytes = (x) => { x = BigInt(x); const b = []; while (x > 0n) { b.push(Number(x & 255n)); x >>= 8n; } if (b.length && b[b.length - 1] & 0x80) b.push(0); return Uint8Array.from(b); };
const pushData = (d) => (d.length === 0 ? [0x00] : d.length === 1 && d[0] >= 1 && d[0] <= 16 ? [0x50 + d[0]] : d.length <= 75 ? [d.length, ...d] : d.length <= 255 ? [0x4c, d.length, ...d] : [0x4d, d.length & 255, d.length >> 8, ...d]);
const pushNum = (x) => pushData(numBytes(x));
const idHex = (x) => hx(numBytes(x));

const nc = withC.nc ?? 2;
function read(tx) {
  const lock = new Set(tx.sourceOutputs.map((s) => hx(s.lockingBytecode)));
  const R = tx.sourceOutputs[0].lockingBytecode;
  const blobs = Array.from({length: nc}, (_, i) => dec(tx.transaction.inputs[i + 1].unlockingBytecode)[0].data);
  const table = new Map(); let dispatch = new Uint8Array(0), dup = 0, stray = 0;
  blobs.forEach((b, bi) => {
    const ins = dec(b); let i = 0, off = 0;
    while (i + 2 < ins.length && isPush(ins[i]) && isPush(ins[i + 1]) && ins[i + 2].o === OP_DEFINE) {
      const id = hx(ins[i + 1].data); if (table.has(id)) dup++;
      table.set(id, Uint8Array.from(ins[i].data)); off += ins[i].bytes.length + ins[i + 1].bytes.length + 1; i += 3;
    }
    if (ins.slice(i).some((x) => x.o === OP_DEFINE)) stray++;
    if (i < ins.length) { if (bi !== blobs.length - 1) stray++; dispatch = b.subarray(off); }
  });
  return {tx, lockings: lock.size, R, blobs, table, dispatch, dup, stray, inputs: tx.transaction.inputs.length};
}
const C = read(build(withC)), U = read(build(without, true));
console.log(`deployed: R ${C.R.length} B, blobs ${C.blobs.map((b) => b.length).join(' + ')} B, ${C.table.size} definitions; without compact: blobs ${U.blobs.map((b) => b.length).join(' + ')} B, ${U.table.size} definitions`);

// 1. R
for (const [nm, T] of [['deployed', C], ['uncompacted', U]]) {
  const exp = withC.r50 && nc === 1
    ? (() => { const b = T.blobs[0], hd = pushData(b).slice(0, 3); return Uint8Array.from([...pushNum(1), OP.INPUTBYTECODE, ...pushNum(3 + b.length), OP.SPLIT, OP.DROP, OP.DUP, OP.SHA256, ...pushData(createHash('sha256').update(Uint8Array.from([...hd, ...b])).digest()), OP.EQUALVERIFY, ...pushNum(3), OP.SPLIT, OP.NIP, 0x4f, OP.DEFINE, 0x4f, OP.INVOKE]); })()
    : Uint8Array.from([
      ...T.blobs.flatMap((b, i) => { const hd = pushData(b).slice(0, 3); return [...pushNum(i + 1), OP.INPUTBYTECODE, ...pushNum(3), OP.SPLIT, OP.SWAP, ...pushData(hd), OP.EQUALVERIFY, ...pushNum(b.length), OP.SPLIT, OP.DROP, OP.DUP, OP.SHA256, ...pushData(createHash('sha256').update(b).digest()), OP.EQUALVERIFY, ...pushNum(991 + i), OP.DEFINE]; }),
      ...T.blobs.flatMap((_, i) => [...pushNum(991 + i), OP.INVOKE])]);
  ok(T.lockings === 1 && hx(exp) === hx(T.R), `1 ${nm}: every coin is locked by one R; R authenticates input(s) 1..${nc} first push header, length, and SHA-256 and defines/invokes (${T.R.length} B)`);
}
// 2. definitions and dispatch
ok(C.dup === 0 && C.stray === 0 && U.dup === 0 && U.stray === 0, `2 the blobs are definition lists (each identifier once, no other OP_DEFINE); the dispatch follows the definitions of the last blob`);
{
  const nIn = C.inputs;
  const exp = withC.mfin
    ? Uint8Array.from([...pushNum(nIn), OP.TXINPUTCOUNT, OP.NUMEQUALVERIFY, OP.INPUTINDEX, OP.UTXOBYTECODE, ...pushNum(nIn - 1),
      OP.BEGIN, OP.DUP, OP.UTXOBYTECODE, ...pushNum(2), OP.PICK, OP.EQUALVERIFY, OP['1SUB'], OP.DUP, 0x00, OP.LESSTHAN, OP.UNTIL, OP['2DROP'],
      OP.INPUTINDEX, ...pushNum(1000), OP.ADD, OP.INVOKE])
    : Uint8Array.from([0x00, ...pushNum(nIn), OP.TXINPUTCOUNT, OP.NUMEQUALVERIFY, OP.INPUTINDEX, OP.UTXOBYTECODE, OP.TXINPUTCOUNT, OP['1SUB'],
      OP.BEGIN, OP.DUP, OP.UTXOBYTECODE, ...pushNum(2), OP.PICK, OP.EQUALVERIFY, OP['1SUB'], OP.DUP, 0x00, OP.LESSTHAN, OP.UNTIL, OP['2DROP'],
      ...pushNum(100), OP.MUL, OP.INPUTINDEX, OP.ADD, ...pushNum(1000), OP.ADD, OP.INVOKE]);
  ok(hx(C.dispatch) === hx(exp) && hx(U.dispatch) === hx(exp), `2 the dispatch is the expected ${exp.length} bytes in both builds: input count ${nIn}, every locking = this input's, role 1000 + input index`);
}
// 3. balance
const balanced = (body) => { const st = []; for (const x of dec(body)) { if (x.o === 0x63 || x.o === 0x64) st.push(1); else if (x.o === 0x67) { if (st[st.length - 1] !== 1) return false; } else if (x.o === 0x68) { if (st.pop() !== 1) return false; } else if (x.o === 0x65) st.push(2); else if (x.o === 0x66) { if (st.pop() !== 2) return false; } } return st.length === 0; };
for (const [nm, T] of [['deployed', C], ['uncompacted', U]]) ok([...T.table.values()].every(balanced) && balanced(T.dispatch), `3 ${nm}: all ${T.table.size} bodies and the dispatch have balanced IF/ENDIF and BEGIN/UNTIL`);
// 4. opcode census of the deployed code
{
  const PLACE = new Map([[0x6a, 'RETURN'], [0x61, 'NOP'], [OP_DEFINE, 'DEFINE'], [0xab, 'CODESEPARATOR'], [0xac, 'CHECKSIG'], [0xad, 'CHECKSIGVERIFY'], [0xae, 'CHECKMULTISIG'], [0xaf, 'CHECKMULTISIGVERIFY'], [0xba, 'CHECKDATASIG'], [0xbb, 'CHECKDATASIGVERIFY'], [0xc1, 'ACTIVEBYTECODE']]);
  const census = new Map();
  for (const b of [...C.table.values(), C.dispatch]) for (const x of dec(b)) if (!isPush(x)) census.set(x.o, (census.get(x.o) ?? 0) + 1);
  const unknown = [...census.keys()].filter((o) => NAME[o] === undefined), placed = [...census.keys()].filter((o) => PLACE.has(o));
  ok(unknown.length === 0 && placed.length === 0, `4 deployed code: ${census.size} distinct opcodes besides pushes, none position-dependent, none unknown${placed.length ? ' (' + placed.map((o) => PLACE.get(o)) + ')' : ''}`);
  console.log('     ' + [...census.entries()].sort((a, b) => a[0] - b[0]).map(([o, c]) => `${NAME[o] ?? '0x' + o.toString(16)}:${c}`).join(' '));
}
// 5. computed calls
const computed = (body) => { const ins = dec(body); return ins.filter((x, i) => x.o === OP_INVOKE && !(i > 0 && isPush(ins[i - 1]))).length; };
const runOf = (T) => [...T.table.entries()].filter(([, b]) => computed(b) > 0).map(([id]) => id);
ok(runOf(C).length === 1 && runOf(U).length === 1 && computed(C.table.get(runOf(C)[0])) === 1 && computed(C.dispatch) === 1 && computed(U.dispatch) === 1, `5 one table body (D_RUN, deployed identifier 0x${runOf(C)[0]}) and the dispatch hold a computed OP_INVOKE, one each`);
ok(hx(C.table.get(runOf(C)[0])) === hx(Uint8Array.from([OP.BEGIN, ...pushNum(1), OP.SPLIT, OP.SWAP, OP.INVOKE, OP.SIZE, OP.NOT, OP.UNTIL, OP.DROP])), '5 D_RUN is BEGIN 1 SPLIT SWAP INVOKE SIZE NOT UNTIL DROP: it invokes one-byte identifiers taken from the program chunk');

// 6. full static inlining
function flattener(T) {
  const memo = new Map(), active = new Set();
  const flat = (id) => {
    if (memo.has(id)) return memo.get(id);
    if (active.has(id)) throw new Error('recursion at ' + id);
    const body = T.table.get(id); if (!body) throw new Error('static call to an undefined identifier 0x' + id);
    active.add(id);
    const ins = dec(body), out = [];
    for (let i = 0; i < ins.length; i++) {
      if (isPush(ins[i]) && ins[i + 1]?.o === OP_INVOKE) { out.push(flat(hx(ins[i].data))); i++; }
      else out.push(ins[i].bytes);   // a computed OP_INVOKE stays as it is
    }
    active.delete(id);
    const b = Buffer.concat(out); memo.set(id, b); return b;
  };
  return flat;
}
const fc = flattener(C), fu = flattener(U);
const ops = Array.from({length: 14}, (_, i) => 100 + i), roles = Array.from({length: C.inputs}, (_, i) => 1000 + i);
ok([...ops, ...roles].every((t) => C.table.has(idHex(t)) && U.table.has(idHex(t))), `6 both tables define the computed-call targets: DAG ops 100..113 and roles 1000..${1000 + C.inputs - 1}`);
{
  // operand length of each DAG op, read from its inlined body: `<n> SPLIT ...` at the start, otherwise no operand
  const opLen = new Map(ops.map((t) => { const ins = dec(fc(idHex(t))); return [t, isPush(ins[0]) && ins[1].o === OP.SPLIT ? Number(ins[0].data[0]) : 0]; }));
  for (const [nm, T] of [['deployed', C], ['uncompacted', U]]) {
    const rid = runOf(T)[0]; let chunks = 0, bytes = 0, instr = 0, bad = 0, calls = 0;
    for (const body of T.table.values()) {
      const ins = dec(body);
      // every static call of D_RUN; the instruction before the identifier push must be the push of the chunk
      for (let i = 1; i + 1 < ins.length; i++) if (isPush(ins[i]) && hx(ins[i].data) === rid && ins[i + 1].o === OP_INVOKE) {
        calls++;
        if (!isPush(ins[i - 1])) continue;
        const c = ins[i - 1].data; chunks++; bytes += c.length; let p = 0;
        while (p < c.length) { if (!opLen.has(c[p])) { bad++; break; } p += 1 + opLen.get(c[p]); instr++; }
        if (p !== c.length) bad++;
      }
      { const ins0 = dec(body); if (isPush(ins0[0]) && hx(ins0[0].data) === rid && ins0[1]?.o === OP_INVOKE) calls++; }   // a call at the very start has no chunk before it
    }
    ok(chunks > 0 && bad === 0 && calls === chunks, `5 ${nm}: D_RUN is called ${calls} times, each time directly after the push of a constraint-program chunk (${bytes} B, ${instr} DAG instructions in all); each chunk parses as whole instructions with op bytes in 100..113`);
  }
  const others = [...C.table.keys()].filter((id) => ![...ops, ...roles].map(idHex).includes(id));
  ok(others.every((id) => !(id.length === 2 && parseInt(id, 16) >= 100 && parseInt(id, 16) <= 113)), `5 deployed: none of the other ${others.length} identifiers is a one-byte value in 100..113`);
}
let same = 0; const sizes = [];
for (const t of [...ops, ...roles]) { const a = fc(idHex(t)), b = fu(idHex(t)); if (a.equals(b)) same++; else console.log(`     target ${t}: inlined bodies differ (${a.length} / ${b.length} B)`); sizes.push(`${t}:${a.length}`); }
ok(same === ops.length + roles.length, `6 ${same}/${ops.length + roles.length} computed-call targets have byte-identical fully inlined bodies with and without compact`);
console.log('     inlined sizes (B): ' + sizes.join(' '));
console.log(`inline-check [${optStr}]: ${n - fails}/${n} checks passed`);
process.exit(fails ? 1 : 0);
