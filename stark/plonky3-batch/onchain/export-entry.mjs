#!/usr/bin/env node
// export-entry.mjs: write layout a' (gena.mjs, layouta.mjs) as an entry directory for the STARK leaderboard of
// zk-verifier-bench (stark/RULES.md §3, schema stark-plan-v1).
//
//   node export-entry.mjs <zk-verifier-bench checkout> [--plan 1tx|2tx] [--id <id>] [--out <dir>] [--check]
//
//   --plan   1tx (default): one transaction, 12 inputs. 2tx: 11 + 5 inputs linked by the NFT thread.
//   --id     entry id (default layout-a-<plan>-cap5)
//   --out    parent directory of the entry (default <bench>/stark/submission/<board>)
//   --check  write nothing; compare what would be written with the directory that exists (exit 1 on a difference)
//
// Inputs, all read from the bench checkout's statement package (stark/statements/private-spend):
//   vk/Z128+cap=5.json   verifying-key data of the set: FRI parameters, shape, constraint DAG
//   tree.json            the benchmark tree T0: its ROOT becomes a constant of the script
// The proof statement (NF, CTX) is not an input: one code set serves every statement of T0.
//
// Output: plan.json, code/R.hex, code/blob1.hex, code/blob2.hex, encode.mjs, layout.json, vk.json, lib/ (the model
// files the encoder imports, byte-identical), claims.json, ARGUMENT.md, SOURCE.json.
// The output is a function of the inputs and of this repository's files: no time, no randomness. SOURCE.json
// records the hashes of the inputs and of every copied file. It records no commit id, so that committing the
// exporter does not change its output.
//
// The checkout of this repository must resolve '@bitauth/libauth' (the generator uses it for push encoding only;
// no VM is run here).
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {vkxA} from './modela.mjs';
import {makePlanA, programA, CATEGORY} from './layouta.mjs';

const args = process.argv.slice(2);
const opt = (name) => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
const VALUE_FLAGS = ['--plan', '--id', '--out'];
const benchArg = args.find((a, i) => !a.startsWith('--') && !VALUE_FLAGS.includes(args[i - 1] ?? ''));
if (!benchArg) { console.error('usage: export-entry.mjs <zk-verifier-bench checkout> [--plan 1tx|2tx] [--id <id>] [--out <dir>] [--check]'); process.exit(2); }

const here = dirname(fileURLToPath(import.meta.url));
const stark = resolve(here, '../..');                       // bch-zk-verifiers/stark
const benchStark = resolve(benchArg, 'stark');
const pkg = join(benchStark, 'statements/private-spend');

const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const SET = 'Z128+cap=5';
const pname = opt('--plan') ?? '1tx';
if (pname !== '1tx' && pname !== '2tx') { console.error('--plan: 1tx or 2tx'); process.exit(2); }
const id = opt('--id') ?? `layout-a-${pname}-cap5`;
const outDir = join(resolve(opt('--out') ?? join(benchStark, 'submission', BOARD)), id);

const sha256 = (b) => createHash('sha256').update(b).digest('hex');
const hex = (b) => Buffer.from(b).toString('hex');
const json = (x) => JSON.stringify(x, null, 1) + '\n';
// numbers above 2^53 (field constants of the constraint DAG) keep their exact text through parse and stringify
const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);

// ---- inputs ----
const vkPath = join(pkg, 'vk', SET + '.json'), treePath = join(pkg, 'tree.json');
const vkFile = JSON.parse(readFileSync(vkPath, 'utf8'), exact);
const tree = JSON.parse(readFileSync(treePath, 'utf8'));
if (vkFile.schema !== 'stark-vk-v1' || vkFile.set !== SET || vkFile.statement !== 'private-spend/M1' || vkFile.format !== 'p3b-v1') throw new Error(`${vkPath}: not the stark-vk-v1 file of ${SET}`);
if (tree.schema !== 'stark-tree-v1' || tree.tree !== 0 || tree.root.length !== 4) throw new Error(`${treePath}: not the stark-tree-v1 file of T0`);
// the model's view of a verifying key: the fields of a prover vector
const v = {case: 'm1', set: vkFile.params, shape: vkFile.shape, dag: vkFile.dag, preprocessed_commitment: vkFile.preprocessedCommitment};
const vk = vkxA(v);
const root = tree.root.map(BigInt);
// only ROOT enters the code (buildA: stmt.root); NF and CTX are witness items
const pis = [...root, ...Array(8).fill(0n)];

// ---- code ----
const groups = Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i));
const plan = makePlanA(vk, pname === '1tx' ? [groups] : [groups.slice(0, -1), groups.slice(-1)]);
const pg = programA(vk, pis, plan);
const code = [['R', 'code/R.hex', pg.redeem], ...pg.code.map((c, j) => [`blob${j + 1}`, `code/blob${j + 1}.hex`, c])];

// ---- funding outputs and the transaction graph (the values of layouta.mjs txsA) ----
const T = plan.txs.length, funding = [], txs = [];
// libauth's order of a token category (as a transaction id is written); the script pushes the reverse
const category = plan.thread ? hex(Buffer.from(plan.thread.category).reverse()) : undefined;
plan.txs.forEach((tx, t) => {
  const final = t === T - 1, count = pg.inCount[t], inputs = [];
  for (let i = 0; i < count; i++) {
    if (T > 1 && final && i === 0) { inputs.push({from: `tx:0:${t}`}); continue; }   // the thread NFT minted by transaction 0
    let valueSats = 2000;
    if (final && i === (T > 1 ? 1 : 0)) valueSats = 1_000_000;                        // pays the statement's outputs and the fee
    if (!final && i === 0) valueSats = 200_000;
    const token = T > 1 && t === 0 && i === 0 ? {category, capability: 'minting', commitment: ''} : undefined;
    // the 1-transaction plan has no token check of its own: the token a statement pays out enters through input 0
    const statementTokens = T === 1 && i === 0 ? true : undefined;
    inputs.push({from: `funding:${funding.length}`});
    funding.push({code: 'R', wrap: 'p2s', valueSats, ...(token ? {token} : {}), ...(statementTokens ? {statementTokens} : {})});
  }
  txs.push({inputs, ...(final ? {verdict: true} : {})});
});

// ---- files ----
const files = new Map();   // relative path -> Buffer
const put = (path, content) => files.set(path, Buffer.from(content));
for (const [, file, bytes] of code) put(file, hex(bytes) + '\n');
put('plan.json', json({
  schema: 'stark-plan-v1', id, board: BOARD, set: SET, licence: 'MIT',
  code: code.map(([name, file, bytes]) => ({name, file, sha256: sha256(bytes)})),
  funding, txs,
}));
put('layout.json', json({
  source: `bch-zk-verifiers stark/plonky3-batch/onchain (gena.mjs, layouta.mjs), plan ${pname}, set ${SET}, ROOT of tree T0`,
  locking: 'code/R.hex', blobs: pg.code.map((_, j) => `code/blob${j + 1}.hex`),
  nc: plan.nc, parts: plan.parts, txs: plan.txs, hItems: pg.hItems.map(([k]) => k),
  ...(category ? {thread: {category}} : {}),
}));
put('vk.json', JSON.stringify({set: vkFile.params, shape: vkFile.shape, dag: vkFile.dag, preprocessed_commitment: vkFile.preprocessedCommitment}) + '\n');
put('encode.mjs', readFileSync(join(here, 'entry/encode.mjs')));

// the encoder's imports: the transitive relative imports of modela.mjs, copied under lib/ with the same relative
// layout, so that every import statement resolves unchanged
function closure(entry) {
  const seen = new Set(), todo = [entry];
  while (todo.length) {
    const f = todo.pop();
    if (seen.has(f)) continue;
    seen.add(f);
    for (const m of readFileSync(f, 'utf8').matchAll(/from\s+'(\.[^']+)'/g)) todo.push(resolve(dirname(f), m[1]));
  }
  return [...seen].sort();
}
const libFiles = closure(join(here, 'modela.mjs'));
for (const f of libFiles) put(join('lib', relative(stark, f)), readFileSync(f));

const premises = [
  'ROOT of the benchmark tree T0 is a constant of the code. The code verifies statements of that tree only.',
  `Every input of ${T === 1 ? 'the verdict transaction' : 'both transactions'} is locked by R (code/R.hex, bare script). R holds the SHA-256 of both code blobs.`,
  'M1 is not a pool: nothing here prevents a second transaction with the same proof (RULES §10).',
  ...(T === 1 ? ['The code does not look at tokens on its inputs. A token the statement pays out is carried by the coin of input 0 (plan.json statementTokens).']
    : ['The thread category is a test value, not the genesis outpoint of a real deployment. The minting baton must be created under R at deployment.',
       'Transaction 0 alone can be valid for a proof that transaction 1 rejects (a partial check). Only transaction 1 has the effect.',
       'The verdict transaction allows no token output: it rejects statements whose outputs carry a token.']),
];
put('claims.json', json({schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [], deploymentPremises: premises}));
if (T === 1) put('ARGUMENT.md', readFileSync(join(here, 'entry/ARGUMENT.md')));
put('SOURCE.json', json({
  note: 'Written by bch-zk-verifiers stark/plonky3-batch/onchain/export-entry.mjs. Hashes are SHA-256.',
  repo: 'bch-zk-verifiers', exporter: 'stark/plonky3-batch/onchain/export-entry.mjs', plan: pname,
  generator: ['gena.mjs', 'layouta.mjs', 'genn.mjs', 'gen.mjs', 'ctx.mjs', 'lib/asm.mjs', 'lib/slp.mjs'].map((f) => ({file: `stark/plonky3-batch/onchain/${f}`, sha256: sha256(readFileSync(join(here, f)))})),
  inputs: [{file: `stark/statements/private-spend/vk/${SET}.json`, sha256: sha256(readFileSync(vkPath))}, {file: 'stark/statements/private-spend/tree.json', sha256: sha256(readFileSync(treePath))}],
  root: tree.root,
  ...(category ? {threadCategory: category, threadCategoryNote: 'test constant: ' + hex(CATEGORY) + ' in the order the script sees'} : {}),
  code: code.map(([name, , bytes]) => ({name, bytes: bytes.length, sha256: sha256(bytes)})),
  defineBytes: pg.defineBytes,
  lib: libFiles.map((f) => ({file: relative(stark, f), sha256: sha256(readFileSync(f))})),
}));

// ---- write or compare ----
function existing(dir, base = dir, out = new Map()) {
  if (!existsSync(dir)) return out;
  for (const n of readdirSync(dir).sort()) {
    const p = join(dir, n);
    if (statSync(p).isDirectory()) existing(p, base, out); else out.set(relative(base, p), readFileSync(p));
  }
  return out;
}
// files the scorer writes into an entry directory are not the exporter's
const SCORER_FILES = new Set(['score.json', 'fail.json', 'node-check.json']);
if (args.includes('--check')) {
  const have = existing(outDir);
  const diff = [];
  for (const [p, b] of files) if (!have.has(p)) diff.push(`missing ${p}`); else if (!have.get(p).equals(b)) diff.push(`differs ${p}`);
  for (const p of have.keys()) if (!files.has(p) && !SCORER_FILES.has(p)) diff.push(`extra ${p}`);
  console.log(diff.length ? diff.join('\n') : `${outDir}: ${files.size} files identical`);
  process.exit(diff.length ? 1 : 0);
}
for (const p of existing(outDir).keys()) if (!SCORER_FILES.has(p)) rmSync(join(outDir, p));
for (const [p, b] of files) { mkdirSync(dirname(join(outDir, p)), {recursive: true}); writeFileSync(join(outDir, p), b); }
const total = [...files.values()].reduce((a, b) => a + b.length, 0);
console.log(`${outDir}`);
console.log(`  ${id}: R ${pg.redeem.length} B, blobs ${pg.code.map((c) => c.length).join(' + ')} B, OP_DEFINE bodies ${pg.defineBytes} B, ${funding.length} funding outputs, ${txs.length} transaction(s) with ${pg.inCount.join(' + ')} inputs`);
console.log(`  ${files.size} files, ${total} B`);
