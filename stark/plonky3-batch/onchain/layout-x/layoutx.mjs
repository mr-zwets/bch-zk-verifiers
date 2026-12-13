// Layout a' (Track 8 S7): plans, witnesses and transactions for gena.mjs (today's standard rules).
//   plan  {txs: [{qry: [[lo, hi], ...]}], nc, parts, thread?}: transaction t holds HEAD, nc CODE inputs, FIN and its
//         QRY inputs; T > 1 transactions are linked by the NFT thread (kind 0 mints, kind k > 0 burns)
//   CTX   is the final transaction's outputs (the statement outputs); the other transactions carry the thread
import {encodeTransaction, hash256} from '@bitauth/libauth';
import {buildA, threadCommit} from './genx.mjs';
import {encodeA, partsOf} from '../modela.mjs';
import {pushes, VMS, evaluate} from '../vm.mjs';

export const CATEGORY = Buffer.from(hash256(Uint8Array.from(Buffer.from('pq-stark-batch/thread category (test genesis outpoint)'))));
const M64 = (1n << 64n) - 1n;
const u64s = (xs) => Buffer.concat(xs.map((x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(((x % (1n << 64n)) + (1n << 64n)) & M64); return b; }));

// counts: per transaction, the number of queries of each QRY input, e.g. [[3, 3, 3, 3, 3, 3, 3], [3]]
export function makePlanA(vk, counts, {nc, ctx, opt} = {}) {
  nc ??= opt?.nc ?? 2;
  let q = 0;
  const txs = counts.map((cs) => ({qry: cs.map((n) => { const r = [q, q + n]; q += n; return r; })}));
  if (q !== vk.Q) throw new Error(`plan covers ${q} of ${vk.Q} queries`);
  // opt.hpart = f (percent): HEAD evaluates the last constraint range, about f % of the DAG work
  // opt.hpart = 'a:b' (nc = 2) or 'a:' (nc = 1): explicit cuts
  const cuts = typeof opt?.hpart === 'string' ? opt.hpart.split(':').filter(Boolean).map(Number) : null;
  if (cuts && cuts.length !== nc) throw new Error('opt.hpart: one cut per CODE input');
  const ranges = cuts ? [...cuts, vk.C].map((hi, i, a) => [i ? a[i - 1] : 0, hi]) : opt?.hpart ? partsW(vk, [...Array(nc).fill((100 - opt.hpart) / nc), opt.hpart]) : partsOf(vk, nc);
  return {txs, nc, parts: ranges.slice(0, nc), ...(opt?.hpart ? {hpart: ranges[nc]} : {}), ...(txs.length > 1 ? {thread: {category: CATEGORY}} : {}), ...(ctx ? {ctx} : {}), ...(opt && Object.keys(opt).length ? {opt} : {})};
}
// constraint ranges in order with the given weights. The load of a range is the number of distinct DAG nodes its
// constraints reach (a proxy for the interpreter steps); the split minimizes the largest load / weight.
export function partsW(vk, weights) {
  const I = vk.inst[0], C = I.dag.constraints.length, n = weights.length;
  const load = (lo, hi) => { const seen = new Set(); const st = I.dag.constraints.slice(lo, hi).map((c) => c.node); while (st.length) { const k = st.pop(); if (seen.has(k)) continue; seen.add(k); const nd = I.dag.nodes[k]; if (nd.a !== undefined) st.push(nd.a); if (nd.b !== undefined) st.push(nd.b); } return seen.size; };
  let best = null;
  const rec = (lo, k, cuts, worst) => {
    if (k === n - 1) { const w = Math.max(worst, load(lo, C) / weights[k]); if (!best || w < best.w) best = {w, cuts: [...cuts, C]}; return; }
    for (let hi = lo + 1; hi <= C - (n - 1 - k); hi++) { const w = Math.max(worst, load(lo, hi) / weights[k]); if (best && w >= best.w) break; rec(hi, k + 1, [...cuts, hi], w); }
  };
  rec(0, 0, [], 0);
  let lo = 0; return best.cuts.map((hi) => { const r = [lo, hi]; lo = hi; return r; });
}
// all constraint ranges of a plan: the CODE inputs' ranges, then HEAD's own (opt.hpart)
export const allParts = (plan) => (plan.hpart ? [...plan.parts, plan.hpart] : plan.parts);

const cache = new Map();
export function programA(vk, pis, plan, opts = {}) {
  // the key names every parameter of the set that the generator compiles into the scripts (as layouta.mjs since
  // wip/exp-params): two sets that differ only in the rate, the FRI shape or one PoW bit count must not share a program
  const fri = [vk.logBlowup, vk.logArities, vk.logFinal, vk.L, vk.bpow, vk.cpow, vk.opow, vk.lpow];
  const key = JSON.stringify([vk.SO.batch.toString('hex'), vk.Q, vk.qpow, vk.capHeight, fri, pis.slice(0, 4).map(String), plan.txs, plan.nc, plan.parts, plan.ctx ?? 'tx', opts, plan.opt ?? null, plan.hpart ?? null]);
  if (!cache.has(key)) cache.set(key, buildA(vk, pis, plan, opts));
  return cache.get(key);
}

// opt.pub: PER, the periodic columns at zeta (modela airPartsN's evaluation), lane by lane in the order of the packed
// rows: for c in 0..2, for k in perOrder: 8 bytes LE. Computed from the proof's zeta whatever the model's verdict.
export function perBytes(vk, enc, perOrder, pert = false) {
  const F = vk.F, I = vk.inst[0];
  const per = I.periodic.map(({lm, coef}) => {
    const y = F.pow(enc.c.zeta, 1n << BigInt(I.logN - lm));
    let acc = F.zero(); for (let k = coef.length - 1; k >= 0; k--) acc = F.add(F.mul(acc, y), F.lift(coef[k]));
    return acc;
  });
  const le = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };
  return Buffer.concat(pert ? perOrder.flatMap((k) => [0, 1, 2].map((c) => le(per[k][c]))) : [0, 1, 2].flatMap((c) => perOrder.map((k) => le(per[k][c]))));
}
// witnesses: per transaction, per input, the pushed items (bottom first)
export function witnessesA(vk, plan, pg, enc, pis) {
  const nf = u64s(pis.slice(4, 8)), ctx = u64s(pis.slice(8, 12));
  return plan.txs.map((tx, t) => {
    const hRaw = pg.hItems.map(([k]) => (k === 'NF' ? nf : k === 'CTXW' ? ctx : k === 'TBL' ? enc.TBL : enc.PT[k]));
    return [
      pg.flat ? [Buffer.concat(hRaw)] : hRaw,
      ...pg.code.map((c, j) => (t === 0 ? [c, ...(pg.pub && j === 0 ? [perBytes(vk, enc, pg.perOrder, pg.pert)] : []), enc.ACC[j]] : [c])),
      ...(pg.mfin ? [] : [[enc.PT.FIN, enc.TBL]]),
      ...tx.qry.map(([lo, hi]) => { const it = []; for (let q = lo; q < hi; q++) if (pg.flat) it.push(Buffer.concat([enc.L[q], enc.PTH[q]])); else it.push(enc.L[q], enc.PTH[q]); return it; }),
    ];
  });
}

// transactions: every input locked by R; values are test fixtures (the note of 1,000,000 sat sits in the final
// transaction; the fee is about 1 sat/B)
export function txsA(plan, pg, wit, G, outputs, {commitments} = {}) {
  const T = plan.txs.length, CAT = plan.thread?.category;
  // libauth's token.category is in user-facing (reversed) order; the VM pushes the internal order (= CAT)
  const tok = (capability, commitment = new Uint8Array(0)) => ({amount: 0n, category: Uint8Array.from(CAT).reverse(), nft: {capability, commitment: Uint8Array.from(commitment)}});
  return wit.map((inputs, t) => {
    const unl = inputs.map((items) => pushes(items));
    const final = t === T - 1;
    const sourceOutputs = unl.map((_, i) => {
      let value = 2_000n;
      if (final && i === (T > 1 ? 1 : 0)) value = 1_000_000n;
      if (!final && i === 0) value = 200_000n;
      if (T > 1 && final && i === 0) value = 5_000n;
      // without a thread: a token that the statement pays out sits on the coin of input 0 (as the bench's
      // statementTokens funding output); the scripts do not read input tokens
      const stmtTok = !CAT && final && i === 0 ? outputs.find((o) => o.token)?.token : undefined;
      const token = CAT && i === 0 ? (t === 0 ? tok('minting') : tok('none', commitments?.[t] ?? threadCommit(G, t))) : stmtTok;
      return {lockingBytecode: pg.redeem, valueSatoshis: value, ...(token ? {token} : {})};
    });
    const outs = final ? outputs
      : [{lockingBytecode: pg.redeem, valueSatoshis: 5_000n, token: tok('minting')}, ...Array.from({length: T - 1}, (_, k) => ({lockingBytecode: pg.redeem, valueSatoshis: 5_000n, token: tok('none', commitments?.[k + 1] ?? threadCommit(G, k + 1))}))];
    const transaction = {version: 2, locktime: 0, inputs: unl.map((u, i) => ({outpointTransactionHash: new Uint8Array(32).fill(0x70 + t), outpointIndex: i, sequenceNumber: 0, unlockingBytecode: u})), outputs: outs};
    return {transaction, sourceOutputs, unl, txBytes: encodeTransaction(transaction).length};
  });
}

// one proof: encode, witnesses, transactions
export function spendA(vk, plan, proof, pis, outputs, opts = {}, mutate) {
  const pg = programA(vk, pis, plan, opts.gen ?? {});
  const enc = encodeA(vk, proof, pis, allParts(plan));
  let wit = witnessesA(vk, plan, pg, enc, pis);
  if (mutate) wit = mutate(wit, enc, pg) ?? wit;
  const txs = txsA(plan, pg, wit, opts.G ?? enc.G, outputs, opts);
  return {pg, enc, wit, txs};
}

// every input of a transaction on a VM; stopAtReject: stop at the first rejecting input
export function evaluateTxA(tx, vmName, {stopAtReject = false} = {}) {
  const out = [];
  for (let i = 0; i < tx.transaction.inputs.length; i++) {
    const u = tx.transaction.inputs[i].unlockingBytecode.length;
    const r = evaluate(vmName, null, null, {inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
    out.push({...r, unlocking: u, budget: (41 + u) * 800});
    if (stopAtReject && !r.accepted) break;
  }
  return out;
}
export const verifyTxA = (tx, vmName) => VMS[vmName].verify({transaction: tx.transaction, sourceOutputs: tx.sourceOutputs});

// --opt a,b=1,c=x:y  ->  {a: true, b: 1, c: 'x:y'}
export function parseOpt(str) {
  const o = {};
  for (const kv of (str ?? '').split(',').filter(Boolean)) { const [k, v] = kv.split('='); o[k] = v === undefined ? true : /^\d+$/.test(v) ? +v : v; }
  return o;
}
