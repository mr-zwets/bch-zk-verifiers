#!/usr/bin/env node
// profile-exec.mjs: how often every instruction of every function body runs, per input role, for a valid proof.
// compact.mjs uses these counts to price an outlined call (201 op-cost per execution) against the bytes it saves.
// The counts are per instruction index of the function bodies of the build WITHOUT opt.compact (the other options
// as given), so they hold for every statement: statements differ in constants only, not in the instruction list.
// Writes exec-profile.json (one entry per option key).  usage: node profile-exec.mjs [--opt a,b] VECTOR.json
import {readFileSync, writeFileSync, existsSync} from 'node:fs';
import {createInstructionSetBch2026, createVirtualMachine, encodeAuthenticationInstructions, ripemd160, secp256k1, sha1, sha256} from '@bitauth/libauth';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {consensusBch2026} from '../vm.mjs';
import {makePlanA, spendA, parseOpt} from './layoutx.mjs';

export const PROFILE_FILE = new URL('./exec-profile.json', import.meta.url).pathname;
export const ROLES = ['HEAD', 'CODE1', 'CODE2', 'FIN', 'QRY'];
// the options that change the function bodies (compact itself and its prices do not)
export const profileKey = (opt = {}) => Object.entries(opt).filter(([k]) => !/^(compact|l[hcfq]|maxN|c2p)$/.test(k)).sort().map(([k, v]) => `${k}=${v}`).join(',') || 'base';
const rle = (a) => { const out = []; for (const x of a) { const l = out[out.length - 1]; if (l && l[0] === x) l[1]++; else out.push([x, 1]); } return out; };
export const unrle = (r) => r.flatMap(([x, n]) => Array(n).fill(x));

export function execProfile(sp, plan) {
  const HUGE = Number.MAX_SAFE_INTEGER;
  const loose = {...consensusBch2026, maximumMemorySlots: HUGE, maximumStandardLockingBytecodeLength: -1, maximumStandardUnlockingBytecodeLength: HUGE, operationCostBudgetPerByte: HUGE,
    maximumStackItemLength: HUGE, maximumVmNumberByteLength: HUGE, maximumStackDepth: HUGE, maximumControlStackDepth: HUGE, maximumBytecodeLength: HUGE, maximumOperationCount: HUGE,
    hashDigestIterationsPerByteStandard: HUGE, hashDigestIterationsPerByteNonstandard: HUGE};
  const is = createInstructionSetBch2026(true, {consensus: loose, ripemd160, secp256k1, sha1, sha256});
  let cur = null; const seen = new WeakMap();
  const rec = (s) => {
    let c = seen.get(s.instructions);
    if (!c) { const key = Buffer.from(encodeAuthenticationInstructions(s.instructions)).toString('hex'); c = cur.get(key); if (!c) { c = new Array(s.instructions.length).fill(0); cur.set(key, c); } seen.set(s.instructions, c); }
    c[s.ip]++;
  };
  const vm = createVirtualMachine({...is, operations: Object.fromEntries(Object.entries(is.operations).map(([k, f]) => [k, (s) => { rec(s); return f(s); }]))});
  const tx = sp.txs[0], nc = plan.nc;
  const byHex = new Map(sp.pg.table.map((f) => [Buffer.from(f.body).toString('hex'), f.name]));
  const bodies = Object.fromEntries(sp.pg.table.map((f) => [f.name, {}]));
  const inputs = {HEAD: [0], CODE1: [1], ...(nc >= 2 ? {CODE2: [2]} : {}), ...(sp.pg.mfin ? {} : {FIN: [sp.pg.FIN_IN]}), QRY: tx.unl.map((_, i) => i).filter((i) => i >= sp.pg.QRY0)};
  for (const role of ROLES) for (const i of inputs[role] ?? []) {
    cur = new Map();
    const st = vm.evaluate({inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
    const top = st.stack[st.stack.length - 1];
    if (!(st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1)) throw new Error(`profile-exec: input ${i} (${role}) is not accepted: ${st.error}`);
    for (const [hexBody, c] of cur) { const name = byHex.get(hexBody); if (!name) continue; const prev = bodies[name][role]; bodies[name][role] = prev ? prev.map((x, k) => Math.max(x, c[k])) : c; }
  }
  return Object.fromEntries(Object.entries(bodies).map(([name, r]) => [name, Object.fromEntries(Object.entries(r).map(([role, c]) => [role, rle(c)]))]));
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  const argOf = (k, d) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : d; };
  const file = args.filter((a, i) => !a.startsWith('--') && args[i - 1] !== '--opt')[0];
  const all = parseOpt(argOf('--opt', ''));
  const OPT = Object.fromEntries(Object.entries(all).filter(([k]) => !/^(compact|l[hcfq]|maxN)$/.test(k)));
  const v = readVector(file); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
  const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
  const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
  const plan = makePlanA(vk, [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))], {opt: OPT});
  const sp = spendA(vk, plan, Buffer.from(v.proof_hex, 'hex'), pis, outputs, {gen: {looseBlob: true}});
  const prof = execProfile(sp, plan);
  const store = existsSync(PROFILE_FILE) ? JSON.parse(readFileSync(PROFILE_FILE, 'utf8')) : {};
  store[profileKey(OPT)] = {vector: file.split('/').pop(), bodies: prof};
  writeFileSync(PROFILE_FILE, JSON.stringify(store) + '\n');
  const tot = (role) => Object.values(prof).reduce((a, r) => a + unrle(r[role] ?? []).reduce((x, y) => x + y, 0), 0);
  console.log(`profile-exec [${profileKey(OPT)}]: instructions executed in function bodies per role: ${ROLES.map((r) => `${r} ${tot(r)}`).join(', ')}`);
}
