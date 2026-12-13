#!/usr/bin/env node
// export-entry-x.mjs: write a build of the layout experiment (genx.mjs, layoutx.mjs, --opt) under any registered
// parameter set as an entry directory for the STARK leaderboard of zk-verifier-bench (stark/RULES.md §3, schema
// stark-plan-v1). It is ../export-entry.mjs with three differences: the generator is layout-x (options), the set is
// an argument, and only the one-transaction plan is written (opt.pub refuses two transactions).
// ../export-entry.mjs is unchanged and still writes the baseline entry.
//
//   node export-entry-x.mjs <zk-verifier-bench checkout> --set <set> --opt <options> --id <id> [--vk <file>] [--out <dir>] [--check]
//
//   --set    a set of the bench's benchmark.json; its vk file is read from the statement package.
//            Or a declared set (bench RULES §2.3), with --vk.
//   --vk     the stark-vk-v1 file of a declared set, as the bench's scorer makes it with the pinned prover:
//            <bench>/.cache/stark/sets/<prover source hash>/<set>/vk/<set>.json (pnpm stark:vectors --declared <set>)
//   --opt    layout options (NOTES.md §3), e.g. ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50
//   --id     entry id (the directory name)
//   --out    parent directory of the entry (default <bench>/stark/submission/<board>)
//   --check  write nothing; compare what would be written with the directory that exists (exit 1 on a difference)
//
// Output: plan.json, code/R.hex, code/blob1.hex, code/blob2.hex, encode.mjs (layout-x/entry/encode.mjs), layout.json,
// vk.json, lib/ (the model files the encoder imports, byte-identical), claims.json, ARGUMENT.md
// (layout-x/entry/ARGUMENT.md), SOURCE.json. A function of the inputs and of this repository's files.
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {vkxA} from '../modela.mjs';
import {makePlanA, programA, allParts, parseOpt} from './layoutx.mjs';

const args = process.argv.slice(2);
const opt = (name) => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
const VALUE_FLAGS = ['--set', '--opt', '--id', '--out', '--vk'];
const benchArg = args.find((a, i) => !a.startsWith('--') && !VALUE_FLAGS.includes(args[i - 1] ?? ''));
const SET = opt('--set'), OPTSTR = opt('--opt') ?? '', id = opt('--id');
if (!benchArg || !SET || !id) { console.error('usage: export-entry-x.mjs <zk-verifier-bench checkout> --set <set> --opt <options> --id <id> [--vk <file>] [--out <dir>] [--check]'); process.exit(2); }

const here = dirname(fileURLToPath(import.meta.url));       // .../onchain/layout-x
const onchain = resolve(here, '..');
const stark = resolve(here, '../../..');                    // bch-zk-verifiers/stark
const benchStark = resolve(benchArg, 'stark');
const pkg = join(benchStark, 'statements/private-spend');
const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const outDir = join(resolve(opt('--out') ?? join(benchStark, 'submission', BOARD)), id);

const sha256 = (b) => createHash('sha256').update(b).digest('hex');
const hex = (b) => Buffer.from(b).toString('hex');
const json = (x) => JSON.stringify(x, null, 1) + '\n';
const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);

// ---- inputs ----
const bench = JSON.parse(readFileSync(join(benchStark, 'benchmark.json'), 'utf8'));
const declared = !bench.sets?.[SET];
if (declared && !opt('--vk')) throw new Error(`${SET} is not a registered set of ${benchStark}/benchmark.json: for a declared set give --vk <its stark-vk-v1 file>`);
if (!declared && opt('--vk')) throw new Error(`${SET} is a registered set: its vk file is the package's, --vk is for declared sets`);
const vkPath = declared ? resolve(opt('--vk')) : join(pkg, 'vk', SET + '.json'), treePath = join(pkg, 'tree.json');
const vkFile = JSON.parse(readFileSync(vkPath, 'utf8'), exact);
const tree = JSON.parse(readFileSync(treePath, 'utf8'));
if (vkFile.schema !== 'stark-vk-v1' || vkFile.set !== SET || vkFile.statement !== 'private-spend/M1' || vkFile.format !== 'p3b-v1') throw new Error(`${vkPath}: not the stark-vk-v1 file of ${SET}`);
if (tree.schema !== 'stark-tree-v1' || tree.tree !== 0 || tree.root.length !== 4) throw new Error(`${treePath}: not the stark-tree-v1 file of T0`);
const v = {case: 'm1', set: vkFile.params, shape: vkFile.shape, dag: vkFile.dag, preprocessed_commitment: vkFile.preprocessedCommitment};
const vk = vkxA(v);
const root = tree.root.map(BigInt);
const pis = [...root, ...Array(8).fill(0n)];   // only ROOT enters the code

// ---- code ----
const OPT = parseOpt(OPTSTR);
const groups = Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i));
const plan = makePlanA(vk, [groups], {opt: OPT});
const pg = programA(vk, pis, plan);
const code = [['R', 'code/R.hex', pg.redeem], ...pg.code.map((c, j) => [`blob${j + 1}`, `code/blob${j + 1}.hex`, c])];

// ---- funding outputs and the transaction (the values of layoutx.mjs txsA, one transaction) ----
const count = pg.inCount[0], funding = [], inputs = [];
for (let i = 0; i < count; i++) {
  inputs.push({from: `funding:${i}`});
  funding.push({code: 'R', wrap: 'p2s', valueSats: i === 0 ? 1_000_000 : 2000, ...(i === 0 ? {statementTokens: true} : {})});
}
const txs = [{inputs, verdict: true}];

// ---- files ----
const files = new Map();
const put = (path, content) => files.set(path, Buffer.from(content));
for (const [, file, bytes] of code) put(file, hex(bytes) + '\n');
put('plan.json', json({
  schema: 'stark-plan-v1', id, board: BOARD, set: SET, licence: 'MIT',
  code: code.map(([name, file, bytes]) => ({name, file, sha256: sha256(bytes)})),
  funding, txs,
}));
put('layout.json', json({
  source: `bch-zk-verifiers stark/plonky3-batch/onchain/layout-x (genx.mjs, layoutx.mjs), options ${OPTSTR || 'none'}, plan 1tx, set ${SET}, ROOT of tree T0`,
  locking: 'code/R.hex', blobs: pg.code.map((_, j) => `code/blob${j + 1}.hex`),
  opt: OPT, nc: plan.nc, parts: plan.parts, allParts: allParts(plan), txs: plan.txs, hItems: pg.hItems.map(([k]) => k),
  pub: !!pg.pub, ...(pg.pub ? {perOrder: pg.perOrder} : {}), ...(pg.pert ? {pert: true} : {}), ...(pg.mfin ? {mfin: true} : {}), ...(pg.flat ? {flat: true} : {}),
}));
put('vk.json', JSON.stringify({set: vkFile.params, shape: vkFile.shape, dag: vkFile.dag, preprocessed_commitment: vkFile.preprocessedCommitment}) + '\n');
put('encode.mjs', readFileSync(join(here, 'entry/encode.mjs')));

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
const libFiles = closure(join(onchain, 'modela.mjs'));
for (const f of libFiles) put(join('lib', relative(stark, f)), readFileSync(f));

const premises = [
  'ROOT of the benchmark tree T0 is a constant of the code. The code verifies statements of that tree only.',
  `Every input of the verdict transaction is locked by R (code/R.hex, bare script). R holds the SHA-256 of ${pg.code.length === 1 ? 'the code blob' : 'both code blobs'}.`,
  'M1 is not a pool: nothing here prevents a second transaction with the same proof (RULES §10).',
  'The code does not look at tokens on its inputs. A token the statement pays out is carried by the coin of input 0 (plan.json statementTokens).',
];
const changedFiles = ['plan.json', ...code.map(([, file]) => file), 'encode.mjs', 'layout.json', 'vk.json', 'claims.json', 'ARGUMENT.md', 'SOURCE.json'];
put('claims.json', json({schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [], deploymentPremises: premises, baseline: {id: 'layout-a-1tx-cap5', changedFiles}}));
put('ARGUMENT.md', readFileSync(join(here, 'entry/ARGUMENT.md')));
const gen = [['layout-x/genx.mjs'], ['layout-x/layoutx.mjs'], ['layout-x/compact.mjs'], ['layout-x/exec-profile.json'], ['genn.mjs'], ['gen.mjs'], ['ctx.mjs'], ['lib/asm.mjs'], ['lib/slp.mjs']];
put('SOURCE.json', json({
  note: 'Written by bch-zk-verifiers stark/plonky3-batch/onchain/layout-x/export-entry-x.mjs. Hashes are SHA-256.',
  repo: 'bch-zk-verifiers', exporter: 'stark/plonky3-batch/onchain/layout-x/export-entry-x.mjs', plan: '1tx', options: OPTSTR,
  differences: 'stark/plonky3-batch/CANDIDATE.md',
  generator: gen.map(([f]) => ({file: `stark/plonky3-batch/onchain/${f}`, sha256: sha256(readFileSync(join(onchain, f)))})),
  inputs: [
    declared
      ? {file: `<cache>/sets/${vkFile.prover.srcSha256.slice(0, 16)}/${SET}/vk/${SET}.json`, note: 'a declared set (RULES §2.3): the vk file the pinned prover and the pinned calculator write; not committed', sha256: sha256(readFileSync(vkPath))}
      : {file: `stark/statements/private-spend/vk/${SET}.json`, sha256: sha256(readFileSync(vkPath))},
    {file: 'stark/statements/private-spend/tree.json', sha256: sha256(readFileSync(treePath))},
  ],
  root: tree.root,
  code: code.map(([name, , bytes]) => ({name, bytes: bytes.length, sha256: sha256(bytes)})),
  defineBytes: pg.defineBytes, functions: pg.table.length,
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
console.log(`  ${id}: R ${pg.redeem.length} B, blobs ${pg.code.map((c) => c.length).join(' + ')} B, ${pg.table.length} functions, OP_DEFINE bodies ${pg.defineBytes} B, ${funding.length} funding outputs, 1 transaction with ${count} inputs`);
console.log(`  ${files.size} files, ${total} B`);
