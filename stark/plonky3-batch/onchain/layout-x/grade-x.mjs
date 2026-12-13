#!/usr/bin/env node
// grade-x.mjs: grade-a.mjs for the layout experiment (genx.mjs, layoutx.mjs). Same measurements: every input on
// libauth BCH 2026 standard and consensus and bch-spec standard, whole-transaction verification, sizes, op-cost
// (libauth and BCHN-adjusted = + the OP_DEFINE body bytes the input executes).
// usage: node grade-x.mjs [--opt a,b] [--plan 1tx|2tx|both] [--per N] [--out FILE] VECTOR.json...
//   --opt   experiment options (plan.opt, see NOTES.md); none = the baseline generator (must give grade-a's numbers)
//   --out   result file (default: none written)
import {writeFileSync} from 'node:fs';
import {readVector} from '../layoutn.mjs';
import {vkxA} from '../modela.mjs';
import {makePlanA, spendA, evaluateTxA, verifyTxA, parseOpt} from './layoutx.mjs';

const args = process.argv.slice(2);
const argOf = (k, d) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : d; };
const files = args.filter((a, i) => !a.startsWith('--') && !['--opt', '--plan', '--out', '--per'].includes(args[i - 1]));
const OPT = parseOpt(argOf('--opt', '')), WHICH = argOf('--plan', '1tx'), PER = +argOf('--per', 3), outFile = argOf('--out', null);
const per = (vk) => Array.from({length: Math.ceil(vk.Q / PER)}, (_, i) => Math.min(PER, vk.Q - PER * i));
const allPlans = {
  '1tx': (vk) => [per(vk)],
  '2tx': (vk) => { const p = per(vk); return [p.slice(0, -1), p.slice(-1)]; },
};
const plans = Object.fromEntries(Object.entries(allPlans).filter(([k]) => WHICH === 'both' || k === WHICH));
export const roleOf = (plan, i) => (i === 0 ? (plan.opt?.mfin ? 'HEAD+FIN' : 'HEAD') : i <= plan.nc ? `CODE${i}` : (!plan.opt?.mfin && i === plan.nc + 1) ? 'FIN' : 'QRY');
const rows = [];
for (const path of files) {
  const v = readVector(path); const vk = vkxA(v); const pis = v.public_values.flat().map(BigInt);
  // a token of a statement output (T0 vectors of output profile 3, t0-vectors.mjs) is kept; libauth's category order
  const tok = (t) => ({amount: BigInt(t.amount ?? '0'), category: Uint8Array.from(Buffer.from(t.category, 'hex')), ...(t.capability !== undefined ? {nft: {capability: t.capability, commitment: Uint8Array.from(Buffer.from(t.commitment ?? '', 'hex'))}} : {})});
  const outputs = v.s4_outputs.map((o) => ({lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? {token: tok(o.token)} : {})}));
  for (const [pname, counts] of Object.entries(plans)) {
    const plan = makePlanA(vk, counts(vk), {opt: OPT});
    const sp = spendA(vk, plan, Buffer.from(v.proof_hex, 'hex'), pis, outputs);
    const txs = sp.txs.map((tx, t) => {
      const std = evaluateTxA(tx, 'bchStd'), cons = evaluateTxA(tx, 'bchCons'), spec = evaluateTxA(tx, 'specStd');
      const whole = verifyTxA(tx, 'bchStd');
      const inputs = std.map((r, i) => ({role: roleOf(plan, i), std: r.accepted, cons: cons[i].accepted, spec: spec[i].accepted, err: r.error ?? cons[i].error ?? null,
        unlocking: r.unlocking, opCost: r.opCost, opBchnAdjusted: r.opCost + sp.pg.defineBytes, budget: r.budget, pct: +(100 * (r.opCost + sp.pg.defineBytes) / r.budget).toFixed(2),
        bchnWithinBudget: Math.max(r.opCost, cons[i].opCost) + sp.pg.defineBytes <= r.budget,
        hashIters: r.iters, iterLimit: Math.floor((41 + r.unlocking) / 2)}));
      return {tx: t, bytes: tx.txBytes, inputs: inputs.length, whole: whole === true ? true : String(whole), allStd: inputs.every((x) => x.std && x.cons && x.bchnWithinBudget), allSpec: inputs.every((x) => x.spec), detail: inputs};
    });
    const row = {vector: path.split('/').pop(), plan: pname, txs: txs.length, inputs: txs.reduce((a, t) => a + t.inputs, 0), totalBytes: txs.reduce((a, t) => a + t.bytes, 0),
      accepted: txs.every((t) => t.allStd && t.whole === true && t.bytes <= 100_000), proofBytes: v.proof_hex.length / 2,
      code: sp.pg.code.map((c) => c.length), redeem: sp.pg.redeem.length, defineBytes: sp.pg.defineBytes, functions: sp.pg.table.length,
      opTotalBchnAdjusted: txs.reduce((a, t) => a + t.detail.reduce((b, x) => b + x.opBchnAdjusted, 0), 0),
      maxPct: Math.max(...txs.flatMap((t) => t.detail.map((x) => x.pct))), txsDetail: txs};
    rows.push(row);
    console.log(`${row.vector} ${pname}${Object.keys(OPT).length ? ' [' + argOf('--opt', '') + ']' : ''}: ${row.accepted ? 'ACCEPTED' : 'NOT ACCEPTED'} ${row.txs} tx, ${row.inputs} inputs, code ${row.code.join('+')} B (${row.functions} functions), ${txs.map((t) => t.bytes).join(' + ')} B, whole-tx ${txs.map((t) => t.whole).join('/')}, max ${row.maxPct}% of an input's budget, op-cost (BCHN-adj.) ${row.opTotalBchnAdjusted}, spec ${txs.every((t) => t.allSpec)}`);
    for (const t of txs) for (const [i, x] of t.detail.entries()) if (!(x.std && x.cons)) console.log(`   tx${t.tx} in${i} ${x.role}: ${x.err}`);
  }
}
const sum = {};
for (const p of Object.keys(plans)) {
  const r = rows.filter((x) => x.plan === p); if (!r.length) continue;
  const mm = (f) => [Math.min(...r.map(f)), Math.max(...r.map(f))];
  const per = {};
  for (const x of r) for (const t of x.txsDetail) for (const d of t.detail) { const k = d.role; (per[k] ??= []).push(d); }
  sum[p] = {statements: r.length, accepted: r.filter((x) => x.accepted).length, txs: r[0].txs, inputs: r[0].inputs, txBytes: r[0].txsDetail.map((_, t) => mm((x) => x.txsDetail[t].bytes)),
    totalBytes: mm((x) => x.totalBytes), opTotalBchnAdjusted: mm((x) => x.opTotalBchnAdjusted), maxPct: mm((x) => x.maxPct),
    perRole: Object.fromEntries(Object.entries(per).map(([k, ds]) => [k, {unlocking: [Math.min(...ds.map((d) => d.unlocking)), Math.max(...ds.map((d) => d.unlocking))], opBchnAdjusted: [Math.min(...ds.map((d) => d.opBchnAdjusted)), Math.max(...ds.map((d) => d.opBchnAdjusted))], pct: [Math.min(...ds.map((d) => d.pct)), Math.max(...ds.map((d) => d.pct))], hashIters: Math.max(...ds.map((d) => d.hashIters))}]))};
  console.log(`grade-x ${p}: ${sum[p].accepted}/${sum[p].statements} accepted; ${sum[p].txs} tx, ${sum[p].inputs} inputs; tx bytes ${JSON.stringify(sum[p].txBytes)}; total ${JSON.stringify(sum[p].totalBytes)}; op-cost BCHN-adj. total ${JSON.stringify(sum[p].opTotalBchnAdjusted)}; max input ${JSON.stringify(sum[p].maxPct)}%`);
  for (const [k, x] of Object.entries(sum[p].perRole)) console.log(`   ${k}: unlocking ${x.unlocking.join('-')} B, op (BCHN-adj.) ${x.opBchnAdjusted.join('-')}, ${x.pct.join('-')}% of budget, hash iterations <= ${x.hashIters}`);
}
if (outFile) writeFileSync(outFile, JSON.stringify({opt: OPT, summary: sum, rows}, null, 1) + '\n');
