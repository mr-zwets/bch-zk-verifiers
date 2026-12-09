#!/usr/bin/env node
// bench-ctx-check.mjs: the `ctx` of stark-vector-v1 files against ../onchain/ctx.mjs, the JS definition
// that the on-chain CTX block is tested against (test-ctx.mjs). Needs libauth in the repo-root node_modules.
//   node bench-ctx-check.mjs VECTOR.json...
// `toLibauthOutputs` is the mapping from the vector's `outputs` to libauth outputs.
import {readFileSync} from 'node:fs';
import {ctxOf} from '../onchain/ctx.mjs';

const bin = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
export const toLibauthOutputs = (outputs) => outputs.map((o) => ({
  lockingBytecode: bin(o.lockingBytecode),
  valueSatoshis: BigInt(o.valueSatoshis),
  ...(o.token ? {token: {
    category: bin(o.token.category),
    amount: BigInt(o.token.amount ?? '0'),
    ...(o.token.capability !== undefined ? {nft: {capability: o.token.capability, commitment: bin(o.token.commitment ?? '')}} : {}),
  }} : {}),
}));

let bad = 0;
for (const f of process.argv.slice(2)) {
  const v = JSON.parse(readFileSync(f, 'utf8'));
  const c = ctxOf(toLibauthOutputs(v.outputs));
  const ok = c.hex === v.ctx && c.lanes.every((x, k) => x === BigInt(v.publicValues[8 + k]));
  if (!ok) bad++;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${f}: ${v.outputs.length} outputs, ${v.outputs.filter((o) => o.token).length} with a token, ctx ${v.ctx.slice(0, 16)}..`);
}
console.log(`bench-ctx-check: ${process.argv.length - 2} vectors, ${bad} different`);
process.exit(bad ? 1 : 0);
