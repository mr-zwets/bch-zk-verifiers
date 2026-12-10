#!/usr/bin/env node
// t0-vectors.mjs: turn stark-vector-v1 files of the bench's statement package (tree T0, any output profile) into the
// older prover-vector form that grade-x.mjs and test-x.mjs read (FORMAT.md "Vector JSON" fields that vkxA and the
// graders use, plus s4_outputs). No proof is made or changed: proof bytes and public values are copied.
//
//   node t0-vectors.mjs <vk file of the set (stark-vk-v1)> <out dir> <stark-vector-v1 file>...
//
// s4_outputs keeps the token of an output (category in libauth's order, as in the vector file).
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {basename, join} from 'node:path';

const [vkPath, outDir, ...files] = process.argv.slice(2);
if (!vkPath || !outDir || !files.length) { console.error('usage: t0-vectors.mjs <vk file> <out dir> <vector>...'); process.exit(2); }
const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const vk = JSON.parse(readFileSync(vkPath, 'utf8'), exact);
if (vk.schema !== 'stark-vk-v1') throw new Error(`${vkPath}: not a stark-vk-v1 file`);
mkdirSync(outDir, {recursive: true});
for (const f of files) {
  const v = JSON.parse(readFileSync(f, 'utf8'));
  if (v.schema !== 'stark-vector-v1' || v.set !== vk.set) throw new Error(`${f}: not a stark-vector-v1 file of ${vk.set}`);
  const pv = v.publicValues;
  const out = {
    case: 'm1', set: vk.params, shape: vk.shape, dag: vk.dag, preprocessed_commitment: vk.preprocessedCommitment,
    public_values: [pv.map(String)],   // one table, 12 values as decimal strings (as the prover writes them)
    proof_hex: v.proofHex,
    s4_outputs: v.outputs, s4_ctx: v.ctx,
    t0: {source: basename(f), set: v.set, index: v.index, gen: v.gen, proofSha256: v.proofSha256},
  };
  const name = `t0-${String(v.index ?? basename(f, '.json')).padStart(2, '0')}-${v.set.replace(/\+/g, '_').replace(/=/g, '')}.json`;
  writeFileSync(join(outDir, name), JSON.stringify(out) + '\n');
}
console.log(`${files.length} vectors written to ${outDir}`);
