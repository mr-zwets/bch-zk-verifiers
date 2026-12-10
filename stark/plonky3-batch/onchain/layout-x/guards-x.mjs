#!/usr/bin/env node
// guards-x.mjs: static checks and plain rejection tests for the checks that the layout options add
// (SOUNDNESS-T8-ADDENDUM-1.md). No proof is changed and no attack is built: part A reads the built code, part B asks
// the generator to build plans it must refuse, part C reads the compiled constants.
//   A. compaction (opt.compact): identifiers that are computed at run time keep their values; no other function has
//      an identifier in the DAG-op range or at the blob/role identifiers; helper bodies hold no control flow, no
//      position-dependent opcode and no computed OP_INVOKE; the only computed OP_INVOKEs are in D_RUN and in the
//      dispatch; every identifier is defined once over both blobs; the static call depth below a role is reported
//      (control-stack limit 100).
//   B. opt.hpart: plans whose ranges do not partition [0, C) in order are refused by buildA.
//   C. PoW: the bit counts of the set appear in the expanded transcript function as `2^g MOD 0 NUMEQUALVERIFY`.
// usage: node guards-x.mjs --opt OPTIONS VECTOR.json     exit code 1 on a failed check
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {ROLE_BASE, ID_CODE} from './genx.mjs';
import {makePlanA, programA, parseOpt} from './layoutx.mjs';
import {tokens, decode, expandTable} from './compact.mjs';
import {bigIntToVmNumber} from '@bitauth/libauth';

const args = process.argv.slice(2);
const optStr = args[args.indexOf('--opt') + 1] ?? '';
const file = args.find((a, i) => !a.startsWith('--') && args[i - 1] !== '--opt');
if (!args.includes('--opt') || !file) { console.error('usage: node guards-x.mjs --opt OPTIONS VECTOR.json'); process.exit(2); }
const opt = parseOpt(optStr);
const v = readVector(file), vk = vkxA(v), pis = v.public_values.flat().map(BigInt);
const counts = [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))];
const plan = makePlanA(vk, counts, {opt});
const pg = programA(vk, pis, plan);
let fails = 0, n = 0;
const ok = (cond, what) => { n++; if (!cond) fails++; console.log(`${cond ? 'ok  ' : 'FAIL'} ${what}`); };

// ---------------- A. compaction ----------------
// opcodes whose effect depends on control flow, on the position in the code or on a signature (independent list;
// compact.mjs has its own): IF NOTIF BEGIN UNTIL ELSE ENDIF RETURN NOP DEFINE CODESEPARATOR CHECKSIG(VERIFY)
// CHECKMULTISIG(VERIFY) CHECKDATASIG(VERIFY) ACTIVEBYTECODE
const POSITIONAL = new Set([0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x6a, 0x61, 0x89, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xba, 0xbb, 0xc1]);
const table = pg.table, base = new Map([...pg.fns.entries()].map(([name, f]) => [name, f.id]));
const byName = new Map(table.map((f) => [f.name, f]));
const nc = pg.nc, nIn = pg.inCount[0];
if (opt.compact) {
  // A1. computed targets keep their identifiers
  const roles = table.filter((f) => /^ROLE\d/.test(f.name)), ops = table.filter((f) => /^D_(?!RUN)/.test(f.name));
  ok(roles.length === nIn && roles.every((f) => f.id === base.get(f.name) && f.id >= ROLE_BASE && f.id < ROLE_BASE + nIn), `A1 the ${roles.length} role functions keep identifiers ${ROLE_BASE}..${ROLE_BASE + nIn - 1}`);
  ok(ops.length > 0 && ops.every((f) => f.id === base.get(f.name) && f.id >= 100 && f.id <= 113), `A1 the ${ops.length} DAG-op functions keep identifiers in 100..113 (${ops.map((f) => f.id).sort((a, b) => a - b).join(',')})`);
  // A2. no other function in the reserved ranges
  const others = table.filter((f) => !/^ROLE\d/.test(f.name) && !/^D_(?!RUN)/.test(f.name));
  ok(others.every((f) => !(f.id >= 100 && f.id <= 113) && f.id < ID_CODE), `A2 the other ${others.length} functions have identifiers outside 100..113 and below ${ID_CODE} (max ${Math.max(...others.map((f) => f.id))})`);
  ok(new Set(table.map((f) => f.id)).size === table.length, `A2 ${table.length} functions, ${table.length} distinct identifiers`);
  // A3. helper bodies
  const helpers = table.filter((f) => f.helper);
  const badH = helpers.filter((f) => tokens(f.body).some((t) => t.computed || (t.raw !== undefined && decode(Buffer.from(t.raw, 'hex'))[0].op !== undefined && POSITIONAL.has(decode(Buffer.from(t.raw, 'hex'))[0].op))));
  ok(badH.length === 0, `A3 ${helpers.length} helper bodies: none holds control flow, a position-dependent opcode or a computed OP_INVOKE${badH.length ? ' (' + badH.map((f) => f.name).join(',') + ')' : ''}`);
  // A4. computed OP_INVOKEs
  const comp = table.filter((f) => tokens(f.body).some((t) => t.computed)).map((f) => f.name);
  ok(comp.length === 1 && comp[0] === 'D_RUN', `A4 the only table body with a computed OP_INVOKE is D_RUN (${comp.join(',')})`);
  const dt = tokens(pg.dispatch);
  ok(dt.filter((t) => t.computed).length === 1 && !dt.some((t) => t.call !== undefined), 'A4 the dispatch holds one computed OP_INVOKE and no static call');
  // A5. every identifier defined once over both blobs: walk the blob bytes, `<body> <id> OP_DEFINE`
  const defined = [];
  for (const c of pg.code) { const ins = decode(Buffer.from(c)); for (let i = 2; i < ins.length; i++) if (ins[i].op === 0x89) defined.push(Buffer.from(ins[i - 1].push).toString('hex')); }
  ok(defined.length === table.length && new Set(defined).size === defined.length, `A5 the blobs define ${defined.length} identifiers, each once`);
  // A6. expansion gives the uncompacted table back (compactTable asserts this on every build; repeated here)
  const back = expandTable(table, base);
  ok([...pg.fns.entries()].every(([name, f]) => back.has(name) && Buffer.from(back.get(name)).equals(Buffer.from(f.body))) && back.size === pg.fns.size, `A6 expandTable gives all ${pg.fns.size} uncompacted bodies back byte for byte`);
  // A8. no body at all (helper or not) holds an opcode whose effect depends on where it sits in the code (OP_RETURN,
  // OP_NOP, OP_CODESEPARATOR, OP_ACTIVEBYTECODE, a signature check) or an OP_DEFINE; control flow is allowed outside
  // helpers. So moving code between functions cannot change what such an opcode sees.
  const PLACE = new Set([0x6a, 0x61, 0x89, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xba, 0xbb, 0xc1]);
  const badP = table.filter((f) => decode(Buffer.from(f.body)).some((x) => x.op !== undefined && PLACE.has(x.op)));
  ok(badP.length === 0 && !decode(Buffer.from(pg.dispatch)).some((x) => x.op !== undefined && PLACE.has(x.op)), `A8 no table body and not the dispatch holds OP_RETURN, OP_NOP, OP_DEFINE, OP_CODESEPARATOR, OP_ACTIVEBYTECODE or a signature check${badP.length ? ' (' + badP.map((f) => f.name).join(',') + ')' : ''}`);
  // A7. static call depth below each role (computed D_RUN -> DAG ops counted as one level)
  const idHex = new Map(table.map((f) => [Buffer.from(bigIntToVmNumber(BigInt(f.id))).toString('hex'), f]));
  const memo = new Map();
  const depth = (f, seen = new Set()) => {
    if (memo.has(f.name)) return memo.get(f.name);
    if (seen.has(f.name)) throw new Error('recursion at ' + f.name);
    seen.add(f.name);
    let d = 0;
    for (const t of tokens(f.body)) if (t.call !== undefined) d = Math.max(d, 1 + depth(idHex.get(t.call), seen));
    if (f.name === 'D_RUN') for (const o of table.filter((x) => /^D_(?!RUN)/.test(x.name))) d = Math.max(d, 1 + depth(o, seen));
    seen.delete(f.name); memo.set(f.name, d); return d;
  };
  const dmax = Math.max(...table.filter((f) => /^ROLE\d/.test(f.name)).map((f) => depth(f)));
  ok(dmax + 3 < 100, `A7 deepest static call chain below a role: ${dmax} (plus R's blob call and the role call: ${dmax + 2} OP_INVOKE frames; limit 100)`);
}

// ---------------- B. opt.hpart refusals ----------------
const C = vk.C;
for (const bad of ['16:16', '23:16', `16:${C}`, `16:${C + 1}`, '0:23', '16.5:23']) {
  const o2 = {...opt, hpart: bad};
  let refused = false, why = '';
  try { const p2 = makePlanA(vk, counts, {opt: o2}); programA(vk, pis, p2); } catch (e) { refused = true; why = e.message.slice(0, 90); }
  ok(refused, `B  hpart=${bad} is refused${why ? ': ' + why : ''}`);
}

// ---------------- C. PoW bit counts in the transcript function ----------------
const trn = pg.fns.get('TRN')?.body;
if (!trn) ok(false, 'C  no TRN function');
else {
  const ins = decode(Buffer.from(trn));
  const found = [];
  for (let i = 0; i + 3 < ins.length; i++) {
    if (ins[i].push === undefined || ins[i + 1].op !== 0x97 || ins[i + 2].push === undefined || ins[i + 2].push.length !== 0 || ins[i + 3].op !== 0x9d) continue;
    let x = 0n; const p = ins[i].push; for (let k = p.length - 1; k >= 0; k--) x = (x << 8n) | BigInt(p[k]);
    if (x > 0n && (x & (x - 1n)) === 0n) found.push(x.toString(2).length - 1);
  }
  const want = [vk.bpow, vk.cpow, vk.qpow].filter((g) => g > 0);
  ok(JSON.stringify(found) === JSON.stringify(want), `C  PoW checks in TRN, in transcript order: [${found}] (set: batch ${vk.bpow}, commit ${vk.cpow} x ${vk.logArities.length} round(s), query ${vk.qpow})`);
}
console.log(`guards-x [${optStr}]: ${n - fails}/${n} checks passed`);
process.exit(fails ? 1 : 0);
