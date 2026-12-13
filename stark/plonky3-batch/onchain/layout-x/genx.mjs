// Track 8 S7: layout a' (DESIGN-T8 §5 a'): M1 (Z128, Merkle cap 5) under today's standard rules: every input's
// unlocking <= 10,000 B, every stack item and function body <= 10,000 B, P2S locking <= 201 B, every transaction
// <= 100,000 B, op-cost budget (41 + unlocking) * 800 per input.
//
// Every input has the same P2S locking R (~120 B). R reads the code blobs from the CODE inputs' unlocking (first push,
// push header checked), checks each blob's SHA-256, defines it and invokes it; a blob defines its functions; the last
// blob then pins the input graph (input count per transaction kind; every input's locking = R) and invokes the role
// of (kind, input index). Inputs of one transaction (bottom first = push order):
//   0          HEAD  ROOTS (trace, quotient, random caps) OOD BPOW FROOTS (FRI cap) CPOW QPOW NF CTXW
//                    statement (NF lanes < p; CTXW = CTX of this transaction's outputs in the final transaction,
//                    canonical otherwise), transcript with every PoW check; kind 0: combines the CODE inputs'
//                    partial accumulators with the quotient: sum_j ACC_j alpha^(C - hi_j) = q zh Dd^maxScale;
//                    NFT thread (multi-transaction plans)
//   1 .. nc    CODE  BLOB_j [ACC_j]: kind 0: re-derives the transcript from HEAD's and FIN's pushes, evaluates the
//                    constraint range j of the AIR at zeta (periodic columns, selectors, DAG interpreter) and checks
//                    its own ACC_j push
//   nc + 1     FIN   FIN TBL: re-derives the transcript, computes the DEEP constants and checks its own TBL push
//                    (query indices, alpha', beta, point constants, A sums)
//   nc + 2 ..  QRY   L_q PTH_q per query q in [lo, hi): reads HEAD's caps and FIN's FIN and TBL; alpha' ladder and
//                    row keys, fold columns, tables, the final polynomial; per query: DEEP, fold, final polynomial
//                    (S5 query function), then the full path of every tree up to its cap entry
// Values cross inputs only as pushes that their own input checks (ACC by CODE, TBL by FIN, CTXW by the final HEAD);
// every reader parses them with checked push headers from OP_INPUTBYTECODE.
// Plans of T > 1 transactions are linked by Track 5's NFT thread: kind 0's input 0 holds the minting baton (returned
// to R in output 0) and mints one immutable NFT per later transaction k with commitment k ‖ SHA256(tag ‖ G ‖ k)
// (G: the final transcript digest, which binds the whole proof and the statement ROOT, NF, CTX); transaction k spends
// it in input 0 and burns it. CTX is the final transaction's outputs.
import {asm, Stk} from '../lib/asm.mjs';
import {compileSlp, V, K, op, chk, add, sub, mul, modp, sum, ex} from '../lib/slp.mjs';
import {PB, SB, mulU} from '../gen.mjs';
import {makeGenN} from '../genn.mjs';
import {P, inv, g2, sha, pw, md, OPS} from '../modeln.mjs';
import {ctxCode} from '../ctx.mjs';
import {encodeDataPush} from '@bitauth/libauth';
import {readFileSync} from 'node:fs';
import {compactTable, tokens} from './compact.mjs';
const PROFILE_FILE = new URL('./exec-profile.json', import.meta.url).pathname;
const profileKey = (opt = {}) => Object.entries(opt).filter(([k]) => !/^(compact|l[hcfq]|maxN|c2p)$/.test(k)).sort().map(([k, v]) => `${k}=${v}`).join(',') || 'base';
const unrle = (r) => r.flatMap(([x, n]) => Array(n).fill(x));
let profiles = null;

export const ROLE_BASE = 1000, ID_CODE = 990;
// opt.compact: functions that run inside loops keep their bodies (an outlined call costs 201 op-cost each time)
const HOT_RE = /^(MM|MULE|SQE|MULF|ADDE|SUBE|POP8|POPB|PKL|PAIRK|COLSK|ENC|RDV|PW|HG|F\d+|D_.*|PER.*|AS\d.*|KR_.*)$/;
export const TTAG = Buffer.from('pq-stark-batch/thread');
export const threadCommit = (G, k) => Buffer.concat([Buffer.from([k]), sha(TTAG, G, Uint8Array.of(k))]);
export const pushPrefix = (len) => Buffer.from(encodeDataPush(new Uint8Array(len))).subarray(0, -len || undefined);
export const pushLen = (len) => pushPrefix(len).length + len;
const B0 = Uint8Array.of(0);
const R = (x) => modp(x, P);
const names = (b, n) => Array.from({length: n}, (_, i) => b + i);
void ex; void sum;

function localFn(args, build) {
  const s = new Stk(args);
  const outs = build(s);
  const extra = s.st.filter((x) => !outs.includes(x));
  if (extra.length || s.st.length !== outs.length) throw new Error('local function leaves ' + (extra.join(',') || s.st.join(',')));
  s.arrange(outs);
  return s.bytes();
}

// plan: {txs: [{qry: [[lo, hi], ...]}], nc (code inputs), parts, thread?: {category (32 B, internal order)},
//        ctx?: 'witness' (harness: the final HEAD takes CTXW as a witness item instead of the outputs' CTX)}
export function buildA(vk, pis, plan, opts = {}) {
  { let next = 0;
    for (const tx of plan.txs) for (const r of tx.qry) {
      if (!Array.isArray(r) || r.length !== 2 || r[0] !== next || !(r[1] > r[0])) throw new Error(`plan: query ranges must partition [0, ${vk.Q}) in order; got ${JSON.stringify(r)} at ${next}`);
      next = r[1];
    }
    if (next !== vk.Q) throw new Error(`plan: query ranges cover [0, ${next})`); }
  const T = plan.txs.length, thread = plan.thread, nc = plan.nc;
  const X = plan.opt ?? {};   // layout experiment options (NOTES.md); none = the baseline generator
  // opt.pub: CODE 1 publishes PER, the periodic columns at zeta (push between its blob and ACC), and checks it; the
  // other inputs that evaluate constraints (CODE j > 1, HEAD with opt.hpart) read PER instead of recomputing it
  const PUB = !!X.pub, PERT = !!X.pert, MFIN = !!X.mfin, HPER = !!X.hper, DDF = !!X.ddf, R50 = !!X.r50, FLAT = !!X.flat;
  if (PUB && T > 1) throw new Error('opt.pub: one-transaction plans only');
  if (MFIN && T > 1) throw new Error('opt.mfin: one-transaction plans only');
  if (FLAT && !MFIN) throw new Error('opt.flat: requires opt.mfin');
  if (R50 && nc !== 1) throw new Error('opt.r50: nc=1 only');
  let perOrder = null;   // periodic column indices in the order of the packed rows (set when AIRPRE is built)
  if (T > 1 && !thread) throw new Error('plan: several transactions need the NFT thread');
  const parts = plan.parts;
  if (parts.length !== nc) throw new Error('plan: one constraint range per CODE input');
  // opt.hpart: HEAD evaluates the last constraint range itself (plan.hpart = [lo, C)); the ranges of the CODE inputs
  // and HEAD's range must partition [0, C) in order
  const hpart = X.hpart ? plan.hpart : null;
  { const all = hpart ? [...parts, hpart] : parts; let next = 0;
    for (const r of all) { if (!Array.isArray(r) || r.length !== 2 || !r.every(Number.isInteger) || r[0] !== next || !(r[1] > r[0])) throw new Error(`plan: constraint ranges must partition [0, ${vk.C}) in order; got ${JSON.stringify(all)}`); next = r[1]; }
    if (next !== vk.C) throw new Error(`plan: constraint ranges cover [0, ${next}) of ${vk.C}`); }
  const stmt = {mode: 'pool', root: pis.slice(0, 4), ctx: 'witness'};
  // opt.dagChunk: bytes per pushed chunk of the constraint program (genn default 40; a generator option)
  // opt.dag1b: 1-byte triple stack indices (0..127 -> 3*q) and 1-byte LDB/CK1/MK1 operands
  // opt.soz: zero-run/LZ77 compression of vk.SO transcript separators and 0 <n> NUM2BIN for zero buffers / BIAS
  // opt.qloop: looped row-unpack (F.RDV), looped DEEP dot product, and looped QROLE row-key assembly
  const g = makeGenN(vk, stmt, {...opts, keepG: true, ...(X.dagChunk ? {dagChunk: X.dagChunk} : {}), ...(X.dag1b ? {dag1b: true} : {}), ...(X.dagfast ? {dagfast: true} : {}), ...(X.foldloop ? {foldloop: true} : {}), ...(X.qdeep ? {qdeep: true} : {}), ...(X.pack18 ? {pack18: true} : {}), ...(X.qtrim ? {qtrim: true} : {}), ...(X.soz ? {soz: true} : {}), ...(X.qloop ? {qloop: true} : {})});
  const {D, h, Q, F, fns, defFn, mark, tblFn} = g;
  const I = vk.inst[0], e8 = 8 * D, NR = vk.logArities.length;
  const zeta = names('ze', D), alpha = names('al', D);
  const FIN_IN = MFIN ? 0 : nc + 1, QRY0 = MFIN ? nc + 1 : nc + 2;

  // ---------------- item layouts ----------------
  // opt.mfin: HEAD and FIN merge on input 0; largest items first so PARSE_H shrinks the remaining bytecode immediately
  const hItems = MFIN
    ? [...vk.ptItems, ['TBL', vk.tblB], ['NF', 32], ['CTXW', 32]].sort((a, b) => b[1] - a[1])
    : [...vk.ptItems.filter(([k]) => k !== 'FIN'), ['NF', 32], ['CTXW', 32]];
  const fItems = MFIN ? [] : [['FIN', vk.L * e8], ['TBL', vk.tblB]];
  const hNames = hItems.map(([k]) => k);
  const tRegion = [...vk.ptItems.map(([k]) => k), 'NF', 'CTXW'];
  const cleanup = (S) => { if (!S.st.length) S.push(0, 'z'); S.raw(['BEGIN', 'DROP', 'DEPTH', 'NOT', 'UNTIL'], S.st.length); S.push(1); };
  const dropAllBut = (S, keep) => { for (const x of [...S.st]) if (!keep.some((k) => (k instanceof RegExp ? k.test(x) : k === x))) S.drop(x); };
  // a shared function over a region (names on top of the stack, moved into canonical order first)
  const shared = (S, key, region, body) => {
    for (const x of region) S.roll(x);
    if (!g[key]) { const s = new Stk(region); body(s); g[key] = {id: defFn(key, s.bytes()), outs: [...s.st]}; }
    S.raw([g[key].id, 'INVOKE'], region.length, g[key].outs);
  };
  // parse another input's unlocking bytecode: checked push headers, nothing after the last item
  const parser = (key, index, items) => {
    if (F[key]) return F[key];
    const s = new Stk([]);
    s.raw([index, 'INPUTBYTECODE'], 0, ['U']);
    const big = items.filter(([, len]) => len >= 256 && len <= 65535);
    const small = items.filter(([, len]) => len >= 2 && len <= 75);
    if (X.qtrim && MFIN && key === 'PARSE_H' && big.length + small.length === items.length && items.slice(0, big.length).every(([, l]) => l >= 256)) {
      const bigLens = Buffer.concat(big.map(([, l]) => Buffer.from([l & 255, l >> 8])));
      const smallLens = Buffer.from(small.map(([, l]) => l));
      s.code.push(...asm(bigLens, 'BEGIN', 2, 'SPLIT', 'SWAP', 'DUP', Uint8Array.of(0x4d), 'SWAP', 'CAT', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'ROT', 3, 'SPLIT', 'SWAP', 'FROMALTSTACK', 'EQUALVERIFY', 'SWAP', 'SPLIT', 'ROT', 'SIZE', 'NOT', 'UNTIL', 'DROP'));
      s.code.push(...asm(smallLens, 'BEGIN', 1, 'SPLIT', 'SWAP', 'DUP', 'TOALTSTACK', B0, 'CAT', 'BIN2NUM', 'ROT', 1, 'SPLIT', 'SWAP', 'FROMALTSTACK', 'EQUALVERIFY', 'SWAP', 'SPLIT', 'ROT', 'SIZE', 'NOT', 'UNTIL', 'DROP'));
      s.st.splice(s.st.length - 1, 1, ...items.map(([x]) => x), 'U');
    } else {
      for (const [x, len] of items) { const pf = pushPrefix(len); s.raw([pf.length, 'SPLIT', 'SWAP', Uint8Array.from(pf), 'EQUALVERIFY', len, 'SPLIT'], 1, [x, 'U']); }
    }
    s.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
    return (F[key] = defFn(key, s.bytes()));
  };
  const hTotalLen = hItems.reduce((a, [, l]) => a + l, 0);
  if (FLAT && hTotalLen > 10_000) throw new Error(`opt.flat: HEAD blob ${hTotalLen} B > 10000`);
  const splitHead = (S) => {
    if (!F.SPLIT_H) {
      const s = new Stk(['HB']);
      for (let i = 0; i < hItems.length - 1; i++) s.raw([hItems[i][1], 'SPLIT'], 1, [hItems[i][0], 'HB']);
      s.rename('HB', hItems[hItems.length - 1][0]);
      F.SPLIT_H = defFn('SPLIT_H', s.bytes());
    }
    S.raw([F.SPLIT_H, 'INVOKE'], 1, hNames);
  };
  const parseHead = (S) => {
    if (FLAT) {
      if (!F.PARSE_H) {
        const pf = pushPrefix(hTotalLen), s = new Stk([]);
        s.raw([0, 'INPUTBYTECODE', pf.length, 'SPLIT', 'SWAP', Uint8Array.from(pf), 'EQUALVERIFY', hTotalLen, 'SPLIT', new Uint8Array(0), 'EQUALVERIFY'], 0, ['HB']);
        splitHead(s);
        F.PARSE_H = defFn('PARSE_H', s.bytes());
      }
      S.raw([F.PARSE_H, 'INVOKE'], 0, hNames);
    } else S.raw([parser('PARSE_H', 0, hItems), 'INVOKE'], 0, hNames);
  };
  // opt.pub: PER from CODE 1's unlocking. CODE 1 pins DEPTH 3 and the sizes of PER and ACC, so its unlocking ends
  // with the PER push and the ACC push (25 B); both push headers are checked here
  const parsePer = (S) => {
    if (!F.PARSE_P) {
      const pf = pushPrefix(perB), s = new Stk([]);
      s.raw([1, 'INPUTBYTECODE', 'SIZE', pf.length + perB + 25, 'SUB', 'SPLIT', 'NIP', pf.length, 'SPLIT', 'SWAP', Uint8Array.from(pf), 'EQUALVERIFY', perB, 'SPLIT', 1, 'SPLIT', 'DROP', Uint8Array.of(0x18), 'EQUALVERIFY'], 0, ['PERB']);
      F.PARSE_P = defFn('PARSE_P', s.bytes());
    }
    S.raw([F.PARSE_P, 'INVOKE'], 0, ['PERB']);
  };
  const parseFin = (S) => S.raw([parser('PARSE_F', FIN_IN, fItems), 'INVOKE'], 0, ['FIN', 'TBL']);
  // transcript: NF lanes (< p), CTX lanes (< 2^56), then the S5 transcript (keeps ROOTS OOD FROOTS FIN; G kept)
  const trn = (S) => shared(S, 'TRN', tRegion, (s) => {
    s.pick('NF'); s.raw(['BEGIN', 8, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 'DUP', P, 'LESSTHAN', 'VERIFY', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP'], 1, names('nf', 4));
    s.roll('CTXW');
    if (X.dp1) s.raw(['SIZE', 32, 'NUMEQUALVERIFY', 'DUP', 'BEGIN', 7, 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', B0, 'EQUALVERIFY', 'SIZE', 'NOT', 'UNTIL', 'DROP'], 1, ['CTXB']);
    else s.raw(['SIZE', 32, 'NUMEQUALVERIFY', ...[0, 1, 2, 3].map((k) => ['DUP', 8 * k + 7, 'SPLIT', 'NIP', 1, 'SPLIT', 'DROP', B0, 'EQUALVERIFY']).flat()], 1, ['CTXB']);
    g.transcript(s);
  });
  const extractVals = (S, k, n, base) => {
    S.pick('OOD'); S.raw([...(k ? [k * e8, 'SPLIT', 'NIP'] : []), n * e8, 'SPLIT', 'DROP', F.RDV, 'INVOKE'], 1, Array.from({length: n * D}, (_, i) => `${base}${Math.floor(i / D)}_${i % D}`));
    return Array.from({length: n}, (_, j) => names(`${base}${j}_`, D));
  };
  const subBase = (b, A, c) => [b.red(add(sub(ex(A[0]), K(c)), K(P))), ...A.slice(1)];
  const nonzero = (b, A) => b.chk(chk('VERIFY', A.slice(1).reduce((acc, x) => op('BOOLOR', acc, ex(x)), ex(A[0]))));
  const pow2Fn = () => (F.POW2 ??= defFn('POW2', asm('BEGIN', 'TOALTSTACK', F.SQE, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP')));

  // ---------------- AIR, CODE side: everything the DAG reads (shared by the CODE roles) ----------------
  // region [OOD al ze nf0..3] -> [al nf.. Dd sel.. periodic.. opened values]
  const perNames = I.periodic.map((_, k) => names(`pa${k}_`, D));
  const used = new Set(I.dag.nodes.map((nd) => `${nd.op}:${nd.row ?? ''}`));
  const perB = I.periodic.length * e8;
  const perItems = () => { if (!perOrder) throw new Error('opt.pub: AIRPRE must be built first'); return PERT ? perOrder.flatMap((k) => perNames[k]) : Array.from({length: D}, (_, c) => perOrder.map((k) => perNames[k][c])).flat(); };
  const airPreBody = (s, {read = false, needSel = true} = {}) => {
    const needZ = new Set([...(needSel ? [I.logN] : []), ...(read ? [] : I.periodic.map((pc) => I.logN - pc.lm))]);
    const zp = {0: zeta};
    let D1;
    if (X.floop) {
      let cur = zeta, curP = 0;
      for (const target of [...needZ].sort((a, b) => a - b)) {
        for (const x of cur) s.pick(x);
        const out = names(`zp${target}_`, D);
        s.raw([target - curP, pow2Fn(), 'INVOKE'], D, out);
        zp[target] = out; cur = out; curP = target;
      }
      const b = new PB(D, F);
      D1 = subBase(b, zeta, 1n);
      compileSlp(s, b.prog, {keep: [...s.st, ...D1]});
    } else {
      const b = new PB(D, F);
      let cur = zeta;
      for (let i = 1; i <= I.logN; i++) { cur = b.sq(cur); zp[i] = cur; }
      D1 = subBase(b, zeta, 1n);
      compileSlp(s, b.prog, {keep: [...s.st, ...[...needZ].flatMap((k) => zp[k]), ...D1]});
    }
    const bi = new PB(D, F);
    const zh = needSel ? subBase(bi, zp[I.logN], 1n) : null;
    const D2 = subBase(bi, zeta, inv(I.gN));
    const Dd = bi.mul(D1, D2, names('Dd', D));
    if (needSel) {
      bi.mul(zh, D2, names('sf', D)); bi.mul(zh, D1, names('sl', D)); bi.mul(Dd, D2, names('st', D));
    }
    compileSlp(s, bi.prog, {keep: [...s.st, ...Dd, ...(needSel ? [...names('sf', D), ...names('sl', D), ...names('st', D)] : [])]});
    // keep only what the periodic columns still need (zeta^(n / period)); D1 shares ze1, ze2 with zeta
    const perZ = new Set(read ? [] : I.periodic.map((pc) => I.logN - pc.lm));
    if (s.has(D1[0])) s.drop(D1[0]);
    for (const k of Object.keys(zp)) if (!perZ.has(+k)) for (const x of zp[k]) if (s.has(x)) s.drop(x);
    // periodic columns (genn: a loop over the period with run-time packed coefficients)
    const lms = [...new Set(I.periodic.map((c) => c.lm))];
    if (PUB && lms.length !== 1) throw new Error('opt.pub: one period only');
    // opt.pub, reader: PERB (CODE 1's PER push, 8-byte lanes; CODE 1 checked that they are the canonical values)
    if (read) { s.roll('PERB'); s.raw([F.RDV, 'INVOKE'], 1, perItems()); } else
    if (X.per || X.perb) for (const lm of lms) {
      // opt.per: the periodic columns of period m = 2^lm in the Lagrange basis of the order-m subgroup (NOTES.md).
      //   g_c(y) = sum_r w_{c,r} N_r(y),  N_r(y) = prod_{j != r} (y - om^j),  w_{c,r} = g_c(om^r) om^r / m
      // opt.perb: boolean periodic columns (values in {0,1} on the subgroup, mutually exclusive) are stripped from
      // the stored rows and synthesized from wj = om^r in LAG using a 2-bit/row mask; p0 starts at 1/m so all columns
      // (stored and synthesized) get the 1/m factor once with no extra multiplication.
      const m = 1 << lm, y = zp[I.logN - lm];
      const om = pw(I.gN, BigInt(1 << (I.logN - lm))), omInv = inv(om), mInv = inv(BigInt(m));
      if (pw(om, BigInt(m)) !== 1n || pw(om, BigInt(m / 2)) !== P - 1n) throw new Error('opt.per: om is not a primitive m-th root of unity');
      const horner = (coef, x) => { let a = 0n; for (let k = coef.length - 1; k >= 0; k--) a = md(a * x + BigInt(coef[k])); return a; };
      const all = I.periodic.map((c, k) => [c, k]).filter(([c]) => c.lm === lm);
      const valOf = new Map(all.map(([c, k]) => [k, Array.from({length: m}, (_, r) => horner(c.coef, pw(om, BigInt(r))))]));
      const boolAll = X.perb ? all.filter(([, k]) => valOf.get(k).every((v) => v === 0n || v === 1n) && valOf.get(k).some((v) => v === 1n))
        .sort(([, a], [, b]) => valOf.get(b).filter((x) => x).length - valOf.get(a).filter((x) => x).length || a - b) : [];
      const mutex = boolAll.length > 0 && boolAll.length <= 3 && Array.from({length: m}, (_, r) => boolAll.filter(([, k]) => valOf.get(k)[r] === 1n).length <= 1).every(Boolean);
      const usePerb = !!X.perb && mutex;
      const boolSet = new Set(usePerb ? boolAll.map(([, k]) => k) : []);
      const valAll = all.filter(([, k]) => !boolSet.has(k));
      const wScale = usePerb ? 1n : mInv;
      const wOf = new Map(all.map(([c, k]) => [k, Array.from({length: m}, (_, r) => md(valOf.get(k)[r] * pw(om, BigInt(r)) % P * wScale))]));
      let bm = 0n;
      const slotOf = Array.from({length: m}, (_, r) => {
        if (!usePerb) return 0;
        const bi = boolAll.findIndex(([, k]) => valOf.get(k)[r] === 1n);
        if (bi >= 0) bm += BigInt(bi + 1) << BigInt(2 * r);
        return bi + 1;
      });
      // the identity, checked at 2m points (two polynomials of degree < m that agree on more than m points are equal)
      for (let t = 0; t < 2 * m; t++) {
        const x = md(1234567n + 7919n * BigInt(t) * BigInt(t) + BigInt(t));
        const N = Array.from({length: m}, (_, r) => { let a = usePerb ? mInv : 1n; for (let j = 0; j < m; j++) if (j !== r) a = md(a * md(x - pw(om, BigInt(j)) + P)); return a; });
        for (const [c, k] of all) {
          let a = 0n;
          const bi = usePerb ? boolAll.findIndex(([, bk]) => bk === k) : -1;
          for (let r = 0; r < m; r++) {
            const w = bi >= 0 ? (slotOf[r] === bi + 1 ? pw(om, BigInt(r)) : 0n) : wOf.get(k)[r];
            a = md(a + w * N[r]);
          }
          if (a !== horner(c.coef, x)) throw new Error('opt.per: Lagrange form differs from the coefficient form');
        }
      }
      // column order in the packed rows: trailing zero columns of a row are not stored; a deterministic local search
      const rowLen = (order, r) => { let n = order.length; while (n > 0 && wOf.get(order[n - 1])[r] === 0n) n--; return usePerb ? n : Math.max(n, 1); };
      const costOf = (order) => { let t = 0; for (let r = 0; r < m; r++) { const n = 8 * rowLen(order, r); t += n + (n === 0 ? 1 : n <= 75 ? 1 : 2); } return t; };
      let valOrder = valAll.map(([, k]) => k).sort((a, b) => wOf.get(b).filter((x) => x).length - wOf.get(a).filter((x) => x).length || a - b);
      for (let better = true; better;) {
        better = false;
        for (let i = 0; i < valOrder.length && !better; i++) for (let j = 0; j < valOrder.length && !better; j++) {
          if (i === j) continue;
          const o2 = [...valOrder]; const [x] = o2.splice(i, 1); o2.splice(j, 0, x);
          if (costOf(o2) < costOf(valOrder)) { valOrder = o2; better = true; }
        }
      }
      const nBool = usePerb ? boolAll.length : 0;
      const splitBool = !!(X.pertree && usePerb && X.pack18 && nBool >= 2);
      const order = splitBool
        ? [boolAll[0][1], ...valOrder, ...boolAll.slice(1).map(([, k]) => k)]
        : [...(usePerb ? boolAll.map(([, k]) => k) : []), ...valOrder];
      const cols = order.map((k) => [I.periodic[k], k]), nC = cols.length;
      perOrder = order;
      const SP = (X.pertree || X.per17) && usePerb ? 17 : SB;
      if (SP !== SB && BigInt(m) * (P - 1n) * (P - 1n) >= (1n << BigInt(8 * SP - 1))) throw new Error('opt.per17: SP slot overflow');
      if (X.pertree && usePerb) {
        if (BigInt(m) * (P - 1n) * (P - 1n) >= (1n << BigInt(8 * SP - 1))) throw new Error('opt.pertree: SP slot overflow');
        // Verify 30-MULE binary-tree Lagrange basis L_r(y) = m^-1 * prod_{j=0}^{lm-1} (1 + om^{-2^j r} y^{2^j}) on 2*m points
        for (let t = 0; t < 2 * m; t++) {
          const x = md(1234567n + 7919n * BigInt(t) * BigInt(t) + BigInt(t));
          const ys = [x]; for (let j = 1; j < lm; j++) ys.push(md(ys[j - 1] * ys[j - 1]));
          let nodes = [md(mInv * md(1n + ys[lm - 1])), md(mInv * md(1n - ys[lm - 1] + P))];
          for (let lv = 1; lv < lm; lv++) {
            const j = lm - 1 - lv, step = 1 << lv, nxt = new Array(2 * step);
            for (let r = 0; r < step; r++) {
              const rot = pw(om, BigInt((m - ((r << j) % m)) % m));
              const T = md(nodes[r] * md(rot * ys[j]));
              nxt[r] = md(nodes[r] + T); nxt[r + step] = md(nodes[r] - T + P);
            }
            nodes = nxt;
          }
          for (const [c, k] of all) {
            let a = 0n; for (let r = 0; r < m; r++) a = md(a + valOf.get(k)[r] * nodes[r]);
            if (a !== horner(c.coef, x)) throw new Error('opt.pertree: tree Lagrange form differs from coefficient form');
          }
        }
        // Build y, y^2, ..., y^(2^(lm-1))
        y.forEach((x, c) => s.pick(x, 'ty0_' + c));
        for (let j = 1; j < lm; j++) {
          for (const x of names(`ty${j - 1}_`, D)) s.pick(x);
          s.raw([F.SQE, 'INVOKE'], D, names(`ty${j}_`, D));
        }
        // Level 0 (j = lm - 1): A0 = mInv * (1 + y^(m/2)), A1 = mInv * (1 - y^(m/2))
        {
          const bb = new PB(D, F);
          const tm = bb.mulF(names(`ty${lm - 1}_`, D), K(mInv));
          bb.red(add(K(mInv), V(tm[0])), 'nd0_0'); bb.let(V(tm[1]), 'nd0_1'); bb.let(V(tm[2]), 'nd0_2');
          bb.red(add(sub(K(mInv), V(tm[0])), K(P)), 'nd1_0');
          bb.red(sub(K(P), V(tm[1])), 'nd1_1'); bb.red(sub(K(P), V(tm[2])), 'nd1_2');
          compileSlp(s, bb.prog, {keep: [...s.st.filter((x) => !x.startsWith(`ty${lm - 1}_`)), ...names('nd0_', D), ...names('nd1_', D)]});
        }
        // Levels 1 .. lm - 2 via reusable PT_STEP: [X_0..X_{step-1}, yj(3), rot=1, rotStep, step, n=step] -> [C_0..C_{2*step-1}]
        if (!F.PT_STEP) {
          F.PT_STEP = defFn('PT_STEP', asm(
            'BEGIN',
            'OVER', 3, 'MUL', 6, 'ADD', 'DUP', '1ADD', 'ROLL', 'OVER', '1ADD', 'ROLL', 'ROT', 'ROLL',
            2, 'PICK', 2, 'PICK', 2, 'PICK', 12, 'PICK', 12, 'PICK', 12, 'PICK', F.MULE, 'INVOKE',
            9, 'PICK', F.MULF, 'INVOKE',
            5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', 5, 'PICK', F.SUBE, 'INVOKE',
            'TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK',
            F.ADDE, 'INVOKE',
            9, 'ROLL', 9, 'ROLL', 9, 'ROLL',
            9, 'ROLL', 9, 'PICK', F.MM, 'INVOKE',
            9, 'ROLL', 9, 'ROLL', 9, 'ROLL', '1SUB', 'DUP', 'NOT', 'UNTIL',
            'DROP', 'TOALTSTACK', '2DROP', '2DROP', 'DROP', 'FROMALTSTACK',
            'DUP', 'BEGIN', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 4, 'ROLL', 4, 'ROLL', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP',
            1, 'BEGIN', 'DUP', 3, 'MUL', 4, 'ADD', 'DUP', '1ADD', 'ROLL', 'OVER', '1ADD', 'ROLL', 'ROT', 'ROLL', 4, 'ROLL', 4, 'ROLL', '1ADD', '2DUP', 'NUMEQUAL', 'UNTIL', '2DROP'
          ));
        }
        for (let lv = 1; lv < lm - 1; lv++) {
          const j = lm - 1 - lv, step = 1 << lv, rotStep = pw(om, BigInt(m - (1 << j)));
          for (const x of names(`ty${j}_`, D)) s.roll(x);
          s.push(1, 'rt'); s.push(rotStep, 'rs'); s.push(step, 'st'); s.push(step, 'nn');
          const ins = [...Array.from({length: step}, (_, r) => names(`nd${r}_`, D)).flat(), ...names(`ty${j}_`, D), 'rt', 'rs', 'st', 'nn'];
          const outs = Array.from({length: 2 * step}, (_, r) => names(`nd${r}_`, D)).flat();
          s.raw([F.PT_STEP, 'INVOKE'], ins.length, outs);
        }
        // Level lm - 1 (step = m/2, j = 0): consume D_0..D_{m/2-1} in reverse (r = m/2-1 .. 0) and accumulate into pk0..2
        const half = m >> 1;
        const valRowLen = (r) => { let n = valOrder.length; while (n > 0 && valOf.get(valOrder[n - 1])[r] === 0n) n--; return n; };
        const cksParts = [];
        let bm0 = 0n, bm1 = 0n;
        for (let i = 0; i < half; i++) {
          const r0 = half - 1 - i, r1 = m - 1 - i;
          for (const rr of [r1, r0]) {
            const d = Buffer.concat(valOrder.slice(0, valRowLen(rr)).map((k) => le8b(valOf.get(k)[rr])));
            cksParts.push(Buffer.from([d.length]), d);
          }
          bm0 += BigInt(slotOf[r0]) << BigInt(2 * i);
          bm1 += BigInt(slotOf[r1]) << BigInt(2 * i);
        }
        const cksBuf = Buffer.concat(cksParts);
        for (const x of names('ty0_', D)) s.roll(x);
        s.push(cksBuf, 'cks');
        for (let c = 0; c < D; c++) s.push(0, 'pk' + c);
        s.push(pw(om, BigInt(m - (half - 1))), 'rot');
        s.push(bm0, 'bm0'); s.push(bm1, 'bm1');
        const stLeaf = [...names('ty0_', D), 'cks', ...names('pk', D), 'rot', 'bm0', 'bm1'];
        const ZSP = (X.soz && !X.pack18) ? [0, SP - 8, 'NUM2BIN'] : [new Uint8Array(SP - 8)];
        if (!F.ACC_ROW) F.ACC_ROW = defFn('ACC_ROW', localFn(['cks', ...names('pk', D), 'bm', ...names('L', D)], (t) => {
          t.roll('cks');
          t.raw([1, 'SPLIT', 'SWAP', 'BIN2NUM', 'SPLIT'], 1, ['row', 'cks']);
          t.roll('row');
          const preZ = splitBool ? SP : nBool * SP;
          t.raw(['SIZE', 'IF', 0, preZ, 'NUM2BIN', 'SWAP', 'BEGIN', 8, 'SPLIT', 'SWAP', ...ZSP, 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP', 'BIN2NUM', 'ELSE', 'DROP', 0, 'ENDIF'], 1, ['K']);
          t.roll('bm'); t.raw(['DUP', 4, 'MOD', 'SWAP', 2, 'RSHIFTNUM', 'SWAP'], 1, ['bm', 'bs']);
          if (splitBool) {
            t.roll('K'); t.roll('bs');
            t.raw(['DUP', 'IF', 'DUP', 1, 'NUMEQUAL', 'IF', 'DROP', '1ADD', 'ELSE', valOrder.length - 1, 'ADD', 8 * SP, 'MUL', 1, 'SWAP', 'LSHIFTNUM', 'ADD', 'ENDIF', 'ELSE', 'DROP', 'ENDIF'], 2, ['K']);
          } else {
            t.roll('K'); t.push(1, 'one'); t.roll('bs');
            t.raw(['DUP', 'IF', '1SUB', 8 * SP, 'MUL', 'LSHIFTNUM', 'ADD', 'ELSE', '2DROP', 'ENDIF'], 3, ['K']);
          }
          for (let c = 0; c < D; c++) { t.roll('L' + c); t.pick('K'); t.raw(['MUL'], 2, ['t']); t.roll('pk' + c); t.raw(['ADD'], 2, ['pk' + c]); }
          t.drop('K');
          t.arrange(['cks', ...names('pk', D), 'bm']);
          return ['cks', ...names('pk', D), 'bm'];
        }));
        if (!F.PT_LEAF) F.PT_LEAF = defFn('PT_LEAF', localFn([...names('d', D), ...stLeaf, 'n'], (t) => {
          {
            const bb = new PB(D, F);
            const u = bb.mul(names('d', D), names('ty0_', D));
            const T = bb.mulF(u, 'rot');
            bb.add(names('d', D), T, names('Lp', D));
            bb.sub(names('d', D), T, names('Lm', D));
            bb.mm('rot', K(om), 'rn');
            compileSlp(t, bb.prog, {keep: [...names('ty0_', D), 'cks', ...names('pk', D), 'bm0', 'bm1', 'n']});
            t.rename('rn', 'rot');
          }
          // accumulate Lm with bm1 (r + 16), then Lp with bm0 (r)
          for (const x of ['cks', ...names('pk', D), 'bm1', ...names('Lm', D)]) t.roll(x);
          t.raw([F.ACC_ROW, 'INVOKE'], 5 + D, ['cks', ...names('pk', D), 'bm1']);
          for (const x of ['cks', ...names('pk', D), 'bm0', ...names('Lp', D)]) t.roll(x);
          t.raw([F.ACC_ROW, 'INVOKE'], 5 + D, ['cks', ...names('pk', D), 'bm0']);
          t.roll('n'); t.raw(['1SUB'], 1, ['n']);
          t.arrange([...stLeaf, 'n']);
          return [...stLeaf, 'n'];
        }));
        s.raw([half, 'BEGIN', F.PT_LEAF, 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], half * D + stLeaf.length, stLeaf);
        s.roll('cks'); s.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
        for (const x of [...names('ty0_', D), 'rot', 'bm0', 'bm1']) s.drop(x);
      } else {
      for (let r = m - 1; r >= 0; r--) s.push(Buffer.concat(valOrder.slice(0, rowLen(valOrder, r)).map((k) => le8b(wOf.get(k)[r]))), `ck${lm}_${r}`);
      // pass 1: suffix products to the alternate stack
      s.push(1, 's0'); s.push(0, 's1'); s.push(0, 's2'); s.push(pw(om, BigInt(m - 1)), 'wj');
      y.forEach((x, c) => s.pick(x, 'py' + c));
      const st1 = [...names('s', D), 'wj', ...names('py', D)];
      const dOf = (bb) => [bb.red(add(sub(V('py0'), V('wj')), K(P)), 'd0'), ...names('py', D).slice(1)];
      const k1 = `SUF${lm}`;
      if (!F[k1]) F[k1] = defFn(k1, localFn([...st1, 'n'], (t) => {
        for (const x of names('s', D)) { t.pick(x); t.raw(['TOALTSTACK'], 1); }
        const bb = new PB(D, F);
        bb.mul(names('s', D), dOf(bb), names('sn', D)); bb.mm('wj', K(omInv), 'wn');
        compileSlp(t, bb.prog, {keep: names('py', D)});
        names('sn', D).forEach((x, c) => t.rename(x, 's' + c)); t.rename('wn', 'wj');
        t.roll('n'); t.raw(['1SUB'], 1, ['n']);
        t.arrange([...st1, 'n']);
        return [...st1, 'n'];
      }));
      s.raw([m - 1, 'BEGIN', F[k1], 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], st1.length, st1);
      for (const x of names('s', D)) { s.roll(x); s.raw(['TOALTSTACK'], 1); }
      s.drop('wj');
      // pass 2: N_r = pre_r suf_r, pk_c += N_r[c] * (row r packed in SB-byte slots)
      for (let c = 0; c < D; c++) s.push(0, 'pk' + c);
      s.push(usePerb ? mInv : 1, 'p0'); s.push(0, 'p1'); s.push(0, 'p2'); s.push(1, 'wj');
      if (usePerb) s.push(bm, 'bm');
      const st2 = [...names('py', D), ...names('pk', D), ...names('p', D), 'wj', ...(usePerb ? ['bm'] : [])];
      const k2 = `LAG${lm}`;
      if (!F[k2]) F[k2] = defFn(k2, localFn(['ck', ...st2, 'n'], (t) => {
        t.raw(['FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK'], 0, ['u2', 'u1', 'u0']);
        { const bb = new PB(D, F); bb.mul(names('p', D), names('u', D), names('N', D)); compileSlp(t, bb.prog, {keep: [...names('p', D), ...names('py', D), 'wj', ...(usePerb ? ['bm'] : [])]}); }
        t.roll('ck');
        const ZSB = X.soz ? [0, SP - 8, 'NUM2BIN'] : [new Uint8Array(SP - 8)];
        if (usePerb) {
          t.raw(['SIZE', 'IF', 0, nBool * SP, 'NUM2BIN', 'SWAP', 'BEGIN', 8, 'SPLIT', 'SWAP', ...ZSB, 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP', 'BIN2NUM', 'ELSE', 'DROP', 0, 'ENDIF'], 1, ['K']);
          t.roll('bm'); t.raw(['DUP', 4, 'MOD', 'SWAP', 2, 'RSHIFTNUM', 'SWAP'], 1, ['bm', 'bs']);
          t.roll('K'); t.pick('wj'); t.roll('bs');
          t.raw(['DUP', 'IF', '1SUB', 8 * SP, 'MUL', 'LSHIFTNUM', 'ADD', 'ELSE', '2DROP', 'ENDIF'], 3, ['K']);
        } else {
          t.raw([new Uint8Array(0), 'SWAP', 'BEGIN', 8, 'SPLIT', 'SWAP', ...ZSB, 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP', 'BIN2NUM'], 1, ['K']);
        }
        for (let c = 0; c < D; c++) { t.roll('N' + c); t.pick('K'); t.raw(['MUL'], 2, ['t']); t.roll('pk' + c); t.raw(['ADD'], 2, ['pk' + c]); }
        t.drop('K');
        const bb = new PB(D, F);
        bb.mul(names('p', D), dOf(bb), names('pn', D)); bb.mm('wj', K(om), 'wn');
        compileSlp(t, bb.prog, {keep: [...names('py', D), ...(usePerb ? ['bm'] : [])]});
        names('pn', D).forEach((x, c) => t.rename(x, 'p' + c)); t.rename('wn', 'wj');
        t.roll('n'); t.raw(['1SUB'], 1, ['n']);
        t.arrange([...st2, 'n']);
        return [...st2, 'n'];
      }));
      s.raw([m, 'BEGIN', F[k2], 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], m + st2.length, st2);
      for (const x of [...names('p', D), 'wj', ...(usePerb ? ['bm'] : []), ...names('py', D)]) s.drop(x);
      }
      if (PERT) {
        const uk = `UPK3_${lm}_${nC}`;
        if (!F[uk]) {
          const step = ['ROT', SP, 'SPLIT', 'TOALTSTACK', 'BIN2NUM', P, 'MOD'];
          F[uk] = defFn(uk, asm(SP * nC, 'NUM2BIN', 'ROT', SP * nC, 'NUM2BIN', 'ROT', SP * nC, 'NUM2BIN', 'ROT',
            'BEGIN', ...step, ...step, ...step, 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK', 'SWAP', 'ROT', 'SIZE', 'NOT', 'UNTIL', '2DROP', 'DROP'));
        }
        for (let c = 0; c < D; c++) s.roll('pk' + c);
        s.raw([F[uk], 'INVOKE'], D, cols.flatMap(([, k]) => perNames[k]));
      } else if (X.floop) {
        const uk = `UPK${lm}_${nC}`;
        if (!F[uk]) F[uk] = defFn(uk, asm(SP * nC, 'NUM2BIN', 'BEGIN', SP, 'SPLIT', 'SWAP', 'BIN2NUM', P, 'MOD', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP'));
        for (let c = 0; c < D; c++) { s.roll('pk' + c); s.raw([F[uk], 'INVOKE'], 1, cols.map(([, k]) => perNames[k][c])); }
      } else {
        for (let c = 0; c < D; c++) {
          s.roll('pk' + c);
          s.raw([SP * nC, 'NUM2BIN', ...Array(nC - 1).fill([SP, 'SPLIT']).flat()], 1, cols.map((_, j) => `ps${j}`));
          cols.forEach(([, k], j) => { s.roll(`ps${j}`); s.raw(['BIN2NUM', P, 'MOD'], 1, [perNames[k][c]]); });
        }
      }
    } else
    for (const lm of lms) {
      const cols = I.periodic.map((c, k) => [c, k]).filter(([c]) => c.lm === lm);
      const m = 1 << lm, nC = cols.length, y = zp[I.logN - lm];
      perOrder = cols.map(([, k]) => k);
      for (let k = m - 1; k >= 0; k--) s.push(Buffer.concat(cols.map(([c]) => le8b(c.coef[k]))), `ck${lm}_${k}`);
      for (let c = 0; c < D; c++) s.push(0, 'pk' + c);
      s.push(1, 'pc0'); s.push(0, 'pc1'); s.push(0, 'pc2');
      y.forEach((x, c) => s.pick(x, 'py' + c));
      const state = [...names('pk', D), ...names('pc', D), ...names('py', D)];
      const key = `PER${lm}_${nC}`;
      if (!F[key]) {
        F[key] = defFn(key, localFn(['ck', ...state], (t) => {
          t.roll('ck');
          t.raw([new Uint8Array(0), 'SWAP', ...Array.from({length: nC}, () => [8, 'SPLIT', 'SWAP', new Uint8Array(SB - 8), 'CAT', 'ROT', 'SWAP', 'CAT', 'SWAP']).flat(), 'DROP', 'BIN2NUM'], 1, ['K']);
          for (let c = 0; c < D; c++) { t.pick('pc' + c); t.pick('K'); t.raw(['MUL'], 2, ['t']); t.roll('pk' + c); t.raw(['ADD'], 2, ['pk' + c]); }
          t.drop('K');
          const bb = new PB(D, F); bb.mul(names('pc', D), names('py', D), names('pn', D)); compileSlp(t, bb.prog, {keep: names('py', D)});
          names('pn', D).forEach((x, c) => t.rename(x, 'pc' + c));
          t.arrange(state);
          return state;
        }));
      }
      s.raw([m, 'TOALTSTACK', 'BEGIN', F[key], 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'TOALTSTACK', 'NOT', 'UNTIL', 'FROMALTSTACK', 'DROP'], m + state.length, state);
      for (const x of [...names('pc', D), ...names('py', D)]) s.drop(x);
      for (let c = 0; c < D; c++) {
        s.roll('pk' + c);
        s.raw([SB * nC, 'NUM2BIN', ...Array(nC - 1).fill([SB, 'SPLIT']).flat()], 1, cols.map((_, j) => `ps${j}`));
        cols.forEach(([, k], j) => { s.roll(`ps${j}`); s.raw(['BIN2NUM', P, 'MOD'], 1, [perNames[k][c]]); });
      }
    }
    for (const k of Object.keys(zp)) for (const x of zp[k]) if (s.has(x) && !alpha.includes(x)) s.drop(x);
    if (used.has('main:0')) extractVals(s, I.ov.tl, I.width, 'tl');
    if (used.has('main:1')) extractVals(s, I.ov.tn, I.width, 'tn');
    s.drop('OOD');
  };
  const airPre = (S, read = false) => shared(S, read ? 'AIRPRE2' : 'AIRPRE', ['OOD', ...alpha, ...zeta, ...names('nf', 4), ...(read ? ['PERB'] : [])], (s) => airPreBody(s, {read}));
  const leafOf = (nd) => {
    switch (nd.op) {
      case 'main': return {ext: names(`${nd.row === 0 ? 'tl' : 'tn'}${nd.col}_`, D)};
      case 'periodic': return {ext: perNames[nd.col]};
      case 'is_first_row': return {ext: names('sf', D)};
      case 'is_last_row': return {ext: names('sl', D)};
      case 'is_transition': return {ext: names('st', D)};
      case 'public': {
        const j = I.pubOff + nd.col;
        if (j < 4) return {k: stmt.root[j]};
        if (j < 8) return {base: `nf${j - 4}`};
        throw new Error('DAG reads CTX');
      }
      case 'const': return {k: BigInt(nd.v)};
      default: return null;
    }
  };

  // rangeInfo: exact reachability & scale summary for a constraint range [lo, hi)
  const rangeInfo = ([lo, hi]) => {
    const reach = new Set(), cons = I.dag.constraints.slice(lo, hi);
    const st = cons.map((c) => c.node);
    while (st.length) { const k = st.pop(); if (reach.has(k)) continue; reach.add(k); const nd = I.dag.nodes[k]; if (nd.a !== undefined) st.push(nd.a); if (nd.b !== undefined) st.push(nd.b); }
    const ops = new Set([...reach].map((k) => I.dag.nodes[k].op));
    const pers = [...new Set([...reach].filter((k) => I.dag.nodes[k].op === 'periodic').map((k) => I.dag.nodes[k].col))].sort((a, b) => a - b);
    const maxSc = Math.max(...cons.map((c) => I.scale[c.node]));
    const maxNodeSc = Math.max(...[...reach].map((k) => I.scale[k]));
    return {pers, maxSc, maxNodeSc, needSel: ops.has('is_first_row') || ops.has('is_last_row') || ops.has('is_transition'), needPub: ops.has('public')};
  };
  // opt.hper: closed-form single-row indicator periodic column g(y) = m^-1 * prod_{j=0}^{lm-1} (1 + (rot * y)^(2^j))
  const emitClosedPer = (s, y, colIdx) => {
    const pc = I.periodic[colIdx], lm = pc.lm, m = 1 << lm;
    const om = pw(I.gN, BigInt(1 << (I.logN - lm))), mInv = inv(BigInt(m));
    const horner = (coef, x) => { let a = 0n; for (let k = coef.length - 1; k >= 0; k--) a = md(a * x + BigInt(coef[k])); return a; };
    const vals = Array.from({length: m}, (_, r) => horner(pc.coef, pw(om, BigInt(r))));
    const ones = vals.map((v, r) => (v === 1n ? r : v === 0n ? -1 : -2));
    if (ones.some((x) => x === -2) || ones.filter((x) => x >= 0).length !== 1) throw new Error(`opt.hper: periodic[${colIdx}] is not a single-row indicator`);
    const r0 = ones.find((x) => x >= 0), rot = pw(om, BigInt((m - r0) % m));
    for (let t = 0; t < 2 * m; t++) {
      const x = md(1234567n + 7919n * BigInt(t) * BigInt(t) + BigInt(t));
      let u = md(rot * x), acc = mInv;
      for (let j = 0; j < lm; j++) { acc = md(acc * md(1n + u)); u = md(u * u); }
      if (acc !== horner(pc.coef, x)) throw new Error(`opt.hper: closed-form mismatch for periodic[${colIdx}]`);
    }
    const uNames = names('hu', D), aNames = perNames[colIdx];
    for (const x of y) s.pick(x);
    if (rot !== 1n) s.raw([rot, F.MULF, 'INVOKE'], D, uNames); else uNames.forEach((u, c) => s.rename(s.st[s.st.length - D + c], u));
    s.push(mInv, aNames[0]); s.push(0, aNames[1]); s.push(0, aNames[2]);
    // state on stack: [u0, u1, u2, a0, a1, a2] -> loop lm times: a *= (u + 1), u = u^2
    if (!F.HPER_STEP) F.HPER_STEP = defFn('HPER_STEP', localFn([...names('u', D), ...names('a', D), 'n'], (t) => {
      const bb = new PB(D, F);
      const u1 = [bb.red(add(V('u0'), K(1))), 'u1', 'u2'];
      bb.mul(names('a', D), u1, names('an', D));
      bb.sq(names('u', D), names('un', D));
      compileSlp(t, bb.prog, {keep: []});
      names('un', D).forEach((x, c) => t.rename(x, 'u' + c));
      names('an', D).forEach((x, c) => t.rename(x, 'a' + c));
      t.roll('n'); t.raw(['1SUB'], 1, ['n']);
      t.arrange([...names('u', D), ...names('a', D), 'n']);
      return [...names('u', D), ...names('a', D), 'n'];
    }));
    s.raw([lm, 'BEGIN', F.HPER_STEP, 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], 2 * D, [...uNames, ...aNames]);
    for (const x of uNames) s.drop(x);
  };
  // FIN checks (shared between finRole and mfin headRole): DEEP point constants, A sums, TBL serialize + EQUALVERIFY
  const finChecks = (S, {keepZeta = false} = {}) => {
    // DEEP point constants (genn consts, first block)
    if (X.floop) {
      if (!F.DEEP_PT) {
        if (X.dp1 && !F.DET2) {
          const bd = new PB(D, F);
          const p1 = bd.mm('a', 'b'), p2 = bd.mm('c', 'd');
          bd.red(add(sub(V(p1), V(p2)), K(P)), 'o');
          F.DET2 = defFn('DET2', localFn(['a', 'b', 'c', 'd'], (t) => { compileSlp(t, bd.prog, {keep: ['o']}); return ['o']; }));
        }
        F.DEEP_PT = defFn('DEEP_PT', localFn(names('z', D), (t) => {
          const b = new PB(D, F);
          const z = names('z', D);
          const cols = [z]; for (let k = 1; k < D; k++) cols.push(mulU(D, cols[k - 1].map(ex)).map((x) => b.red(x)));
          const M = (i, j) => V(cols[j][i]);
          const Mn = (i, j) => cols[j][i];
          b.red(add(add(M(0, 0), M(1, 1)), M(2, 2)), 'nt');
          if (X.dp1) {
            const d2 = (a, bb, c, d) => b.call(F.DET2, [Mn(a[0], a[1]), Mn(bb[0], bb[1]), Mn(c[0], c[1]), Mn(d[0], d[1])], 1)[0];
            const c01 = d2([0, 0], [1, 1], [0, 1], [1, 0]), c02 = d2([0, 0], [2, 2], [0, 2], [2, 0]), c12 = d2([1, 1], [2, 2], [1, 2], [2, 1]);
            b.red(add(add(V(c01), V(c02)), V(c12)), 'nc');
            const t0 = b.mm(Mn(0, 0), c12);
            const t2 = b.mm(Mn(0, 2), d2([1, 0], [2, 1], [1, 1], [2, 0]));
            const t1 = b.mm(Mn(0, 1), d2([1, 0], [2, 2], [1, 2], [2, 0]));
            b.red(add(sub(add(V(t0), V(t2)), V(t1)), K(P)), 'nd');
          } else {
            const m2 = (i, j) => add(mul(M(i, i), M(j, j)), K(P * P)), s2 = (i, j) => mul(M(i, j), M(j, i));
            b.red(sub(add(add(m2(0, 1), m2(0, 2)), m2(1, 2)), add(add(s2(0, 1), s2(0, 2)), s2(1, 2))), 'nc');
            const minor = (a, bb, c, d) => sub(add(mul(M(a[0], a[1]), M(bb[0], bb[1])), K(P * P)), mul(M(c[0], c[1]), M(d[0], d[1])));
            const det = sub(add(add(mul(M(0, 0), R(minor([1, 1], [2, 2], [1, 2], [2, 1]))), mul(M(0, 2), R(minor([1, 0], [2, 1], [1, 1], [2, 0])))), K(P * P)), mul(M(0, 1), R(minor([1, 0], [2, 2], [1, 2], [2, 0]))));
            b.red(det, 'nd');
          }
          b.red(add(sub(V(z[0]), V('nt')), K(P)), 'nB0'); b.let(V(z[1]), 'nB1'); b.let(V(z[2]), 'nB2');
          const z2 = b.sq(z); const tz = b.mulF(z, 'nt');
          const cc = b.sub(z2, tz);
          b.red(add(V(cc[0]), V('nc')), 'nC0'); b.let(V(cc[1]), 'nC1'); b.let(V(cc[2]), 'nC2');
          const outs = ['nt', 'nc', 'nd', ...names('nB', D), ...names('nC', D)];
          compileSlp(t, b.prog, {keep: outs});
          return outs;
        }));
      }
      vk.points.forEach((pt, pi) => {
        for (const x of zeta) S.pick(x);
        if (pt.logN !== null) S.raw([g2(pt.logN), F.MULF, 'INVOKE'], D, names('zp', D));
        S.raw([F.DEEP_PT, 'INVOKE'], D, [`nt${pi}`, `nc${pi}`, `nd${pi}`, ...names(`nB${pi}_`, D), ...names(`nC${pi}_`, D)]);
      });
    } else {
      const b = new PB(D, F);
      vk.points.forEach((pt, pi) => {
        const z = pt.logN === null ? zeta : b.mulF(zeta, K(g2(pt.logN)));
        const cols = [z]; for (let k = 1; k < D; k++) cols.push(mulU(D, cols[k - 1].map(ex)).map((x) => b.red(x)));
        const M = (i, j) => V(cols[j][i]);
        b.red(add(add(M(0, 0), M(1, 1)), M(2, 2)), `nt${pi}`);
        const m2 = (i, j) => add(mul(M(i, i), M(j, j)), K(P * P)), s2 = (i, j) => mul(M(i, j), M(j, i));
        b.red(sub(add(add(m2(0, 1), m2(0, 2)), m2(1, 2)), add(add(s2(0, 1), s2(0, 2)), s2(1, 2))), `nc${pi}`);
        const minor = (a, bb, c, d) => sub(add(mul(M(a[0], a[1]), M(bb[0], bb[1])), K(P * P)), mul(M(c[0], c[1]), M(d[0], d[1])));
        const det = sub(add(add(mul(M(0, 0), R(minor([1, 1], [2, 2], [1, 2], [2, 1]))), mul(M(0, 2), R(minor([1, 0], [2, 1], [1, 1], [2, 0])))), K(P * P)), mul(M(0, 1), R(minor([1, 0], [2, 2], [1, 2], [2, 0]))));
        b.red(det, `nd${pi}`);
        b.red(add(sub(V(z[0]), V(`nt${pi}`)), K(P)), `nB${pi}_0`); b.let(V(z[1]), `nB${pi}_1`); b.let(V(z[2]), `nB${pi}_2`);
        const z2 = b.sq(z); const tz = b.mulF(z, `nt${pi}`);
        const cc = b.sub(z2, tz);
        b.red(add(V(cc[0]), V(`nc${pi}`)), `nC${pi}_0`); b.let(V(cc[1]), `nC${pi}_1`); b.let(V(cc[2]), `nC${pi}_2`);
      });
      const keepN = vk.points.flatMap((_, pi) => [`nt${pi}`, `nc${pi}`, `nd${pi}`, ...names(`nB${pi}_`, D), ...names(`nC${pi}_`, D)]);
      compileSlp(S, b.prog, {keep: [...S.st.filter((x) => keepZeta || !zeta.includes(x)), ...keepN]});
    }
    if (!keepZeta) for (const x of zeta) if (S.has(x)) S.drop(x);
    mark(S, 'deep-points');
    // A sums per height and point: A_p = sum over the height's claims at point p of alpha'^(ladder) v
    for (const hh of vk.heights) {
      const m = vk.hp[hh].length;
      const cl = vk.claims.filter((c) => c.logH === hh);
      const ranges = []; for (const c of cl) { const l = ranges[ranges.length - 1]; if (l && l.v0 + l.n === c.v0) l.n += c.width; else ranges.push({v0: c.v0, n: c.width}); }
      ranges.forEach((rg, i) => {
        S.pick('OOD'); S.raw([...(rg.v0 ? [rg.v0 * e8, 'SPLIT', 'NIP'] : []), ...(rg.v0 + rg.n < vk.numVals ? [rg.n * e8, 'SPLIT', 'DROP'] : [])], 1, [i ? 'hz2' : 'hz']);
        if (i) S.raw(['CAT'], 2, ['hz']);
      });
      const st = [...Array.from({length: m}, (_, p) => names(`A${p}_`, D)).flat(), ...names('zq', D), ...names('za', D), 'hz'];
      S.roll('hz');
      for (let k = 0; k < m * D; k++) S.push(0, st[k]);
      S.push(1, 'zq0'); S.push(0, 'zq1'); S.push(0, 'zq2');
      names('ap', D).forEach((x, i) => S.pick(x, 'za' + i));
      S.roll('hz');
      const segs = []; cl.forEach((c) => { const l = segs[segs.length - 1]; if (l && l.ptl === c.ptl) l.n += c.width; else segs.push({ptl: c.ptl, n: c.width}); });
      for (const sg of segs) {
        const key = `AS${m}_${sg.ptl}`;
        if (!F[key]) {
          F[key] = defFn(key, localFn([...st, 'n'], (s) => {
            s.roll('hz'); s.raw([e8, 'SPLIT', 'SWAP', F.RDV, 'INVOKE'], 1, ['hz', ...names('vv', D)]);
            const bb = new PB(D, F);
            const t = bb.mul(names('zq', D), names('vv', D));
            t.forEach((x, c) => bb.let(add(V(`A${sg.ptl}_${c}`), V(x)), `A${sg.ptl}_${c}`));
            bb.mul(names('zq', D), names('za', D), names('zn', D));
            compileSlp(s, bb.prog, {keep: names('za', D)});
            names('zn', D).forEach((x, i) => s.rename(x, 'zq' + i));
            s.roll('n'); s.raw(['1SUB'], 1, ['n']);
            s.arrange([...st, 'n']);
            return [...st, 'n'];
          }));
        }
        S.raw([sg.n, 'BEGIN', F[key], 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], st.length, st);
      }
      S.roll('hz'); S.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
      for (const x of [...names('zq', D), ...names('za', D)]) S.drop(x);
      for (let p = 0; p < m; p++) names(`A${p}_`, D).forEach((x, c) => S.rename(x, `nA${hh}_${p}_${c}`));
    }
    mark(S, 'a-sums');
    // serialize in TBL order and compare with the own TBL push
    let didTblLoop = false;
    if (X.floop && vk.tblLayout[0][0] === 'idx' && vk.tblLayout.slice(1).every(([, , w]) => w === 8)) {
      const idxNames = names('idx', Q), u64Names = vk.tblLayout.slice(1).flatMap(([nm, n]) => (n === 1 && !/_$/.test(nm) ? [nm] : names(nm, n)));
      const iIdx = S.st.indexOf(idxNames[0]);
      const idxContig = iIdx >= 0 && idxNames.every((x, k) => S.st[iIdx + k] === x);
      const restAfter = S.st.filter((x) => !idxNames.includes(x));
      const u64Tail = restAfter.length >= u64Names.length && u64Names.every((x, k) => restAfter[restAfter.length - u64Names.length + k] === x);
      if (idxContig && u64Tail) {
        const aboveIdx = S.st.length - (iIdx + Q);
        const wIdx = vk.tblLayout[0][2], nU64 = u64Names.length;
        // Loop 1: serialize Q indices (idx0 .. idx_{Q-1})
        S.code.push(...asm(new Uint8Array(0), Q, 'BEGIN', 'DUP', aboveIdx + 1, 'ADD', 'ROLL', wIdx, 'NUM2BIN', 'ROT', 'SWAP', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'));
        S.st.splice(iIdx, Q);
        S.st.push('tb');
        // Loop 2: serialize nU64 canonical u64 values (now contiguous right below 'tb')
        S.code.push(...asm(nU64, 'BEGIN', 'DUP', '1ADD', 'ROLL', P, 'MOD', 9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'ROT', 'SWAP', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'));
        S.st.splice(S.st.length - 1 - nU64, nU64);
        didTblLoop = true;
      }
    }
    if (!didTblLoop) {
      S.push(new Uint8Array(0), 'tb');
      for (const [nm, n, w] of vk.tblLayout) {
        for (let i = 0; i < n; i++) {
          S.roll(n === 1 && !/_$/.test(nm) && nm !== 'idx' ? nm : `${nm}${i}`);
          S.raw(w === 8 ? [P, 'MOD', 9, 'NUM2BIN', 8, 'SPLIT', 'DROP'] : [w, 'NUM2BIN'], 1, ['v']);
          S.raw(['CAT'], 2, ['tb']);
        }
      }
    }
    S.roll('TBL'); S.raw(['EQUALVERIFY'], 2);
    mark(S, 'tbl');
  };

  // ---------------- roles ----------------
  const roles = new Map();   // `${kind}:${index}` -> body
  // HEAD
  const headRole = (kind) => {
    const S = new Stk(FLAT ? ['HB'] : [...hNames]);
    if (FLAT) {
      S.emit('DEPTH', 1, 'NUMEQUALVERIFY');
      S.raw(['SIZE', hTotalLen, 'NUMEQUALVERIFY'], 0);
      splitHead(S);
    } else {
      S.emit('DEPTH', hNames.length, 'NUMEQUALVERIFY');
      if (X.qtrim && MFIN) {
        const lens = Buffer.concat(hItems.map(([, len]) => Buffer.from([len & 255, len >> 8])));
        S.code.push(...asm(lens, hItems.length, 'BEGIN', 'SWAP', 2, 'SPLIT', 'SWAP', B0, 'CAT', 'BIN2NUM', 2, 'PICK', 2, 'ADD', 'PICK', 'SIZE', 'NIP', 'NUMEQUALVERIFY', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', '2DROP'));
      } else {
        for (const [x, len] of hItems) { S.pick(x); S.raw(['SIZE', 'NIP', len, 'NUMEQUALVERIFY'], 1); }
      }
    }
    if (kind === T - 1 && plan.ctx !== 'witness') { S.pick('CTXW'); S.raw([{raw: ctxCode()}, 'EQUALVERIFY'], 1); }
    if (!MFIN) { parseFin(S); S.drop('TBL'); }
    mark(S, 'entry');
    trn(S);
    mark(S, 'transcript');
    if (MFIN) {
      dropAllBut(S, ['TBL', 'OOD', /^nf\d$/, ...alpha, ...zeta, ...names('ap', D), /^be\d+_\d$/, /^idx\d+$/]);
      finChecks(S, {keepZeta: true});
    }
    const rkc = I.C > 2 ? md(I.kc[1] * inv(I.kc[0])) : 0n;
    const chStep = I.C > 2 ? I.ov.ch[1] - I.ov.ch[0] : 0;
    const useQch = !!X.qch && I.C > 2
      && I.kc.every((x, j) => x === md(I.kc[0] * pw(rkc, BigInt(j))))
      && I.zpConst.every((x) => x === I.zpConst[0])
      && chStep >= D && I.ov.ch.every((v, k) => v === I.ov.ch[0] + k * chStep);
    let sharedZ = false;
    if (kind === 0 && hpart) {
      if (HPER && !PUB) {
        const hi = rangeInfo(hpart);
        const needLms = [...new Set(hi.pers.map((k) => I.periodic[k].lm))];
        const needZ = new Set([I.logN, ...needLms.map((lm) => I.logN - lm)]);
        // compute zp powers, zh, Dd (shared with useQch when possible), selectors, closed-form periodic cols, tl/tn
        const zp = {0: zeta};
        let cur = zeta, curP = 0;
        for (const target of [...needZ].sort((a, b) => a - b)) {
          for (const x of cur) S.pick(x);
          const out = names(target === I.logN ? 'zn' : `zp${target}_`, D);
          S.raw([target - curP, pow2Fn(), 'INVOKE'], D, out);
          zp[target] = out; cur = out; curP = target;
        }
        const zN = zp[I.logN], zh = names('zh', D), Dd = names('qd', D);
        // align zN/zh/Dd and all subsequent triples to 0 mod 3 when dag1b
        const wantMod = X.dagfast ? 2 : 0;
        if (X.dag1b) {
          const pad = (wantMod - (S.st.length % 3) + 3) % 3;
          for (let k = 0; k < pad; k++) S.push(0, `dp${k}`);
        }
        const b0 = new PB(D, F);
        const zh0 = subBase(b0, zN, 1n); zh0.forEach((x, c) => b0.let(ex(x), zh[c]));
        if (useQch) { nonzero(b0, zh); nonzero(b0, [b0.red(add(ex(zN[0]), K(1))), ...zN.slice(1)]); }
        const D1 = subBase(b0, zeta, 1n), D2 = subBase(b0, zeta, inv(I.gN));
        b0.mul(D1, D2, Dd);
        b0.mul(zh, D2, names('sf', D)); b0.mul(zh, D1, names('sl', D)); b0.mul(Dd, D2, names('st', D));
        compileSlp(S, b0.prog, {keep: [...S.st.filter((x) => !useQch || !zeta.includes(x)), ...zh, ...Dd, ...names('sf', D), ...names('sl', D), ...names('st', D)]});
        if (useQch) { for (const x of zeta) if (S.has(x)) S.drop(x); sharedZ = true; }
        const keepAfterHpart = S.st.indexOf('sf0');
        for (const k of hi.pers) emitClosedPer(S, zp[I.logN - I.periodic[k].lm], k);
        for (const lm of needLms) for (const x of zp[I.logN - lm]) if (S.has(x)) S.drop(x);
        if (X.dag1b) {
          const pad2 = (wantMod - (S.st.length % 3) + 3) % 3;
          for (let k = 0; k < pad2; k++) S.push(0, `dp2_${k}`);
        }
        if (used.has('main:0')) extractVals(S, I.ov.tl, I.width, 'tl');
        if (used.has('main:1')) extractVals(S, I.ov.tn, I.width, 'tn');
        g.dagProgram(S, I, leafOf, {alpha, Dd}, {part: hpart});
        const nDrop = S.st.length - 3 - keepAfterHpart;
        S.raw(['TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', nDrop, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK'], nDrop + 3, names('ac0_', D));
        if (S.st.length !== keepAfterHpart + 3) throw new Error('HEAD range (hper): stack shape');
        mark(S, 'air-own');
      } else {
        // opt.hpart: HEAD's own range, on copies of OOD, alpha, zeta, NF (AIRPRE consumes its region); leaves ac0_*
        const before = S.st.length;
        if (X.dag1b) { const pad = (2 - (before % 3) + 3) % 3; for (let k = 0; k < pad; k++) S.push(0, `dp${k}`); }
        for (const x of ['OOD', ...alpha, ...zeta, ...names('nf', 4)]) S.pick(x, x);
        if (PUB) parsePer(S);
        airPre(S, PUB);
        g.dagProgram(S, I, leafOf, {alpha, Dd: names('Dd', D)}, {part: hpart});
        const nDrop = S.st.length - 3 - before;
        S.raw(['TOALTSTACK', 'TOALTSTACK', 'TOALTSTACK', nDrop, 'BEGIN', 'NIP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', 'FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK'], nDrop + 3, names('ac0_', D));
        if (S.st.length !== before + 3) throw new Error('HEAD range: stack shape');
        mark(S, 'air-own');
      }
    }
    if (kind === 0) {
      // the CODE inputs' accumulators: the last push of their unlocking (0x18 ‖ 24 bytes; they pin DEPTH, 2 or with opt.pub 3 for CODE 1, and its size)
      for (let j = 1; j <= nc; j++) S.raw([j, 'INPUTBYTECODE', 'SIZE', 25, 'SUB', 'SPLIT', 'NIP', 1, 'SPLIT', 'SWAP', Uint8Array.of(0x18), 'EQUALVERIFY', F.RDV, 'INVOKE'], 0, names(`ac${j}_`, D));
      if (useQch) {
        const zp0 = I.zpConst[0], rkcInv = inv(rkc);
        const keepBefore = T === 1 ? [] : S.st.filter((x) => !/^ac\d/.test(x));
        const zN = names('zn', D), zh = names('zh', D), Dd = names('qd', D);
        if (!sharedZ) {
          // zN = zeta^(2^I.logN) via POW2
          for (const x of zeta) S.pick(x);
          S.raw([I.logN, pow2Fn(), 'INVOKE'], D, zN);
          const b0 = new PB(D, F);
          const zh0 = subBase(b0, zN, 1n);
          zh0.forEach((x, c) => b0.let(ex(x), zh[c]));
          nonzero(b0, zh);
          nonzero(b0, [b0.red(add(ex(zN[0]), K(1))), ...zN.slice(1)]);
          const D1 = subBase(b0, zeta, 1n), D2 = subBase(b0, zeta, inv(I.gN));
          b0.mul(D1, D2, Dd);
          compileSlp(S, b0.prog, {keep: [...S.st, ...zh, ...Dd]});
        }
        // Pass 1: suffix products suf_{C-1}..suf_0 to altstack
        S.push(1, 'qs0'); S.push(0, 'qs1'); S.push(0, 'qs2'); S.push(I.kc[I.C - 1], 'qkc');
        zN.forEach((x, c) => S.pick(x, 'qz' + c));
        const st1 = [...names('qs', D), 'qkc', ...names('qz', D)];
        if (!F.QSUF) F.QSUF = defFn('QSUF', localFn([...st1, 'n'], (t) => {
          for (const x of names('qs', D)) { t.pick(x); t.raw(['TOALTSTACK'], 1); }
          const bb = new PB(D, F);
          const m = bb.mulF(names('qz', D), 'qkc');
          const Z = [bb.red(add(sub(ex(m[0]), K(1)), K(P))), ...m.slice(1)];
          bb.mul(names('qs', D), Z, names('qsn', D));
          bb.mm('qkc', K(rkcInv), 'qkcn');
          compileSlp(t, bb.prog, {keep: names('qz', D)});
          names('qsn', D).forEach((x, c) => t.rename(x, 'qs' + c)); t.rename('qkcn', 'qkc');
          t.roll('n'); t.raw(['1SUB'], 1, ['n']);
          t.arrange([...st1, 'n']);
          return [...st1, 'n'];
        }));
        S.raw([I.C - 1, 'BEGIN', F.QSUF, 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], st1.length, st1);
        for (const x of names('qs', D)) { S.roll(x); S.raw(['TOALTSTACK'], 1); }
        S.drop('qkc');
        // Pass 2: pre_k * suf_k * chN_k summed into q
        S.push(0, 'qq0'); S.push(0, 'qq1'); S.push(0, 'qq2');
        S.push(1, 'qp0'); S.push(0, 'qp1'); S.push(0, 'qp2');
        S.push(I.kc[0], 'qkc');
        const chOff = I.ov.ch[0] * e8, chTot = ((I.C - 1) * chStep + D) * e8, gapB = (chStep - D) * e8;
        S.pick('OOD'); S.raw([...(chOff ? [chOff, 'SPLIT', 'NIP'] : []), ...(I.ov.ch[0] + (I.C - 1) * chStep + D < vk.numVals ? [chTot, 'SPLIT', 'DROP'] : [])], 1, ['chb']);
        const st2 = [...names('qz', D), ...names('qq', D), ...names('qp', D), 'qkc', 'chb'];
        if (!F.QLAG) F.QLAG = defFn('QLAG', localFn([...st2, 'n'], (t) => {
          t.raw(['FROMALTSTACK', 'FROMALTSTACK', 'FROMALTSTACK'], 0, ['qu2', 'qu1', 'qu0']);
          t.roll('chb');
          t.raw([D * e8, 'SPLIT', ...(gapB ? ['SIZE', 'IF', gapB, 'SPLIT', 'NIP', 'ENDIF'] : []), 'SWAP', F.RDV, 'INVOKE'], 1, ['chb', ...Array.from({length: D * D}, (_, i) => `c${Math.floor(i / D)}_${i % D}`)]);
          const bb = new PB(D, F);
          let ch = null;
          for (let c = 0; c < D; c++) { let v = names(`c${c}_`, D).map((x) => V(x)); for (let j = 0; j < c; j++) v = mulU(D, v); ch = ch ? ch.map((x, j) => add(x, v[j])) : v; }
          const chN = ch.map((x) => bb.red(x));
          const zpk = bb.mul(names('qp', D), names('qu', D));
          const term = bb.mul(zpk, chN);
          bb.add(names('qq', D), term, names('qqn', D));
          const m = bb.mulF(names('qz', D), 'qkc');
          const Z = [bb.red(add(sub(ex(m[0]), K(1)), K(P))), ...m.slice(1)];
          bb.mul(names('qp', D), Z, names('qpn', D));
          bb.mm('qkc', K(rkc), 'qkcn');
          compileSlp(t, bb.prog, {keep: [...names('qz', D), 'chb']});
          names('qqn', D).forEach((x, c) => t.rename(x, 'qq' + c));
          names('qpn', D).forEach((x, c) => t.rename(x, 'qp' + c));
          t.rename('qkcn', 'qkc');
          t.roll('n'); t.raw(['1SUB'], 1, ['n']);
          t.arrange([...st2, 'n']);
          return [...st2, 'n'];
        }));
        S.raw([I.C, 'BEGIN', F.QLAG, 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], st2.length, st2);
        S.roll('chb'); S.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
        for (const x of [...names('qz', D), ...names('qp', D), 'qkc', ...zN]) S.drop(x);
        const b = new PB(D, F);
        let q = zp0 === 1n ? names('qq', D) : b.mulF(names('qq', D), K(zp0));
        let rhs = b.mul(q, zh);
        for (let k = 0; k < I.maxScale; k++) rhs = b.mul(rhs, Dd);
        // share alpha^(2^i) powers across all ACC terms
        const ap2 = [alpha];
        const apow = (e) => { let acc = null; for (let bit = 0; (1 << bit) <= e; bit++) { while (ap2.length <= bit) ap2.push(b.sq(ap2[ap2.length - 1])); if (e & (1 << bit)) acc = acc ? b.mul(acc, ap2[bit]) : ap2[bit]; } return acc; };
        let lhs = null;
        parts.forEach(([, hi], j) => { const e = vk.C - hi; const t = e ? b.mul(names(`ac${j + 1}_`, D), apow(e)) : names(`ac${j + 1}_`, D); lhs = lhs ? b.add(lhs, t) : t; });
        if (hpart) lhs = lhs ? b.add(lhs, names('ac0_', D)) : names('ac0_', D);
        lhs.forEach((x, c) => b.chk(chk('NUMEQUALVERIFY', V(x), V(rhs[c]))));
        compileSlp(S, b.prog, {keep: keepBefore});
      } else {
        const b = new PB(D, F);
        const zp = {0: zeta}; let cur = zeta;
        for (let i = 1; i <= I.logN; i++) { cur = b.sq(cur); zp[i] = cur; }
        const zN = zp[I.logN];
        const zh = subBase(b, zN, 1n);
        nonzero(b, zh);
        nonzero(b, [b.red(add(ex(zN[0]), K(1))), ...zN.slice(1)]);
        const D1 = subBase(b, zeta, 1n), D2 = subBase(b, zeta, inv(I.gN));
        const Dd = b.mul(D1, D2);
        const chunks = I.ov.ch.map((v0, k) => extractVals(S, v0, D, `qc${k}_`));
        const Zj = Array.from({length: I.C}, (_, j) => { const m = b.mulF(zN, K(I.kc[j])); return [b.red(add(sub(ex(m[0]), K(1)), K(P))), ...m.slice(1)]; });
        const pre = [null]; for (let k = 1; k < I.C; k++) pre.push(pre[k - 1] ? b.mul(pre[k - 1], Zj[k - 1]) : Zj[k - 1]);
        const suf = []; suf[I.C - 1] = null; for (let k = I.C - 2; k >= 0; k--) suf[k] = suf[k + 1] ? b.mul(Zj[k + 1], suf[k + 1]) : Zj[k + 1];
        let q = null;
        for (let k = 0; k < I.C; k++) {
          const zpk = pre[k] && suf[k] ? b.mul(pre[k], suf[k]) : (pre[k] ?? suf[k]);
          let ch = null;
          for (let c = 0; c < D; c++) { let t = chunks[k][c].map((x) => V(x)); for (let j = 0; j < c; j++) t = mulU(D, t); ch = ch ? ch.map((x, j) => add(x, t[j])) : t; }
          const chN = ch.map((x) => b.red(x));
          const term = zpk ? b.mulF(b.mul(zpk, chN), K(I.zpConst[k])) : (I.zpConst[k] === 1n ? chN : b.mulF(chN, K(I.zpConst[k])));
          q = q ? b.add(q, term) : term;
        }
        let rhs = b.mul(q, zh);
        for (let k = 0; k < I.maxScale; k++) rhs = b.mul(rhs, Dd);
        // lhs = sum_j ACC_j alpha^(C - hi_j)
        const apow = (e) => { let acc = null, base = alpha; while (e > 0) { if (e & 1) acc = acc ? b.mul(acc, base) : base; e >>= 1; if (e) base = b.sq(base); } return acc; };
        let lhs = null;
        parts.forEach(([, hi], j) => { const e = vk.C - hi; const t = e ? b.mul(names(`ac${j + 1}_`, D), apow(e)) : names(`ac${j + 1}_`, D); lhs = lhs ? b.add(lhs, t) : t; });
        if (hpart) lhs = lhs ? b.add(lhs, names('ac0_', D)) : names('ac0_', D);   // hpart ends at C: exponent 0
        lhs.forEach((x, c) => b.chk(chk('NUMEQUALVERIFY', V(x), V(rhs[c]))));
        compileSlp(S, b.prog, {keep: S.st.filter((x) => !/^(ac\d|qc\d)/.test(x))});
      }
      mark(S, 'air');
    }
    if (thread) {
      const CAT = thread.category;
      const commit = (k) => { S.pick('G'); S.raw([TTAG, 'SWAP', 'CAT', Uint8Array.of(k), 'CAT', 'SHA256', Uint8Array.of(k), 'SWAP', 'CAT'], 1, ['TD']); };
      if (kind === 0) {
        S.raw([0, 'UTXOTOKENCATEGORY', Buffer.concat([CAT, Uint8Array.of(2)]), 'EQUALVERIFY'], 0);
        S.raw([0, 'OUTPUTTOKENCATEGORY', Buffer.concat([CAT, Uint8Array.of(2)]), 'EQUALVERIFY', 0, 'OUTPUTBYTECODE', 'INPUTINDEX', 'UTXOBYTECODE', 'EQUALVERIFY'], 0);
        for (let k = 1; k < T; k++) {
          S.raw([k, 'OUTPUTTOKENCATEGORY', CAT, 'EQUALVERIFY', k, 'OUTPUTBYTECODE', 'INPUTINDEX', 'UTXOBYTECODE', 'EQUALVERIFY'], 0);
          commit(k); S.raw([k, 'OUTPUTTOKENCOMMITMENT', 'EQUALVERIFY'], 1);
        }
        S.raw(['TXOUTPUTCOUNT', T, 'GREATERTHAN', 'IF', 'TXOUTPUTCOUNT', '1SUB', 'BEGIN', 'DUP', 'OUTPUTTOKENCATEGORY', 0, 'EQUALVERIFY', '1SUB', 'DUP', T, 'LESSTHAN', 'UNTIL', 'DROP', 'ENDIF'], 0);
      } else {
        S.raw([0, 'UTXOTOKENCATEGORY', CAT, 'EQUALVERIFY'], 0);
        commit(kind); S.raw([0, 'UTXOTOKENCOMMITMENT', 'EQUALVERIFY'], 1);
        S.raw(['TXINPUTCOUNT', '1SUB', 'BEGIN', 'DUP', 'UTXOTOKENCATEGORY', 0, 'EQUALVERIFY', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'], 0);
        S.raw(['TXOUTPUTCOUNT', 'BEGIN', '1SUB', 'DUP', 'OUTPUTTOKENCATEGORY', 0, 'EQUALVERIFY', 'DUP', 'NOT', 'UNTIL', 'DROP'], 0);
      }
      mark(S, 'thread');
    }
    cleanup(S);
    return S.bytes();
  };
  // CODE (kind 0): constraint range j
  const codeRole = (j) => {
    const owner = PUB && j === 1, reader = PUB && j > 1;
    const S = new Stk(owner ? ['BLOB', 'PER', 'ACC'] : ['BLOB', 'ACC']);
    S.emit('DEPTH', S.st.length, 'NUMEQUALVERIFY');
    S.pick('ACC'); S.raw(['SIZE', 'NIP', 24, 'NUMEQUALVERIFY'], 1);
    if (owner) { S.pick('PER'); S.raw(['SIZE', 'NIP', perB, 'NUMEQUALVERIFY'], 1); }
    parseHead(S); if (!MFIN) parseFin(S); S.drop('TBL');
    mark(S, 'entry');
    trn(S);
    mark(S, 'transcript');
    const ci = (HPER || DDF) ? rangeInfo(parts[j - 1]) : null;
    const inlinePre = HPER && !PUB && nc === 1;
    dropAllBut(S, ['BLOB', 'PER', 'ACC', 'OOD', ...alpha, ...zeta, ...(!inlinePre || ci.needPub ? [/^nf\d$/] : [])]);
    if (reader) parsePer(S);
    if (inlinePre) {
      if (X.dag1b) {
        const wantMod = X.dagfast ? 2 : 0;
        const afterDrop = S.st.length - 1 - D; // after OOD & zeta are dropped
        const pad = (wantMod - (afterDrop % 3) + 3) % 3;
        for (let k = 0; k < pad; k++) S.push(0, `cp${k}`);
      }
      airPreBody(S, {read: false, needSel: ci.needSel});
    } else airPre(S, reader);
    if (owner) {
      // the own PER push: the 8-byte lanes of the periodic values (reduced, non-negative: BIN2NUM P MOD in AIRPRE)
      const items = perItems(), i0 = S.st.indexOf(items[0]);
      if (items.some((x, k) => S.st[i0 + k] !== x)) throw new Error('opt.pub: periodic values are not contiguous');
      const extra = S.st.length - (i0 + items.length);
      S.push(new Uint8Array(0), 'pb'); S.push(items.length, 'n');
      S.raw(['BEGIN', 'DUP', extra + 1, 'ADD', 'PICK', 9, 'NUM2BIN', 8, 'SPLIT', 'DROP', 'ROT', 'SWAP', 'CAT', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'], 2, ['pb']);
      S.roll('PER'); S.raw(['EQUALVERIFY'], 2);
    }
    mark(S, 'air-pre');
    const useDdf = DDF && ci.maxSc < I.maxScale;
    const res = g.dagProgram(S, I, leafOf, {alpha, Dd: names('Dd', D)}, {part: parts[j - 1], ...(useDdf ? {targetScale: ci.maxSc, noDd: ci.maxNodeSc === 0} : {})});
    mark(S, 'air-dag');
    if (useDdf) {
      const bd = new PB(D, F);
      let acc = res.acc;
      for (let k = ci.maxSc; k < I.maxScale; k++) acc = bd.mul(acc, names('Dd', D));
      acc.forEach((x, c) => bd.let(V(x), `df${c}`));
      compileSlp(S, bd.prog, {keep: ['ACC', ...names('df', D)]});
      for (const x of names('df', D)) S.roll(x);
    }
    S.raw([F.ENC, 'INVOKE'], D, ['ae']);
    S.roll('ACC'); S.raw(['EQUALVERIFY'], 2);
    void res;
    cleanup(S);
    return S.bytes();
  };
  // FIN: the published constants
  const finRole = () => {
    const S = new Stk(['FIN', 'TBL']);
    S.emit('DEPTH', 2, 'NUMEQUALVERIFY');
    for (const [x, len] of fItems) { S.pick(x); S.raw(['SIZE', 'NIP', len, 'NUMEQUALVERIFY'], 1); }
    parseHead(S);
    mark(S, 'entry');
    trn(S);
    mark(S, 'transcript');
    dropAllBut(S, ['TBL', 'OOD', ...zeta, ...names('ap', D), /^be\d+_\d$/, /^idx\d+$/]);
    finChecks(S);
    cleanup(S);
    return S.bytes();
  };
  // QRY: queries [lo, hi) (the role stub pushes lo hi)
  const tblNames = vk.tblLayout.flatMap(([nm, n]) => (n === 1 && !/_$/.test(nm) && nm !== 'idx' ? [nm] : names(nm, n)));
  const qryRole = () => {
    const S = new Stk(['lo', 'hi']);
    S.pick('hi'); S.pick('lo'); S.raw(FLAT ? ['SUB', 3, 'ADD', 'DEPTH', 'NUMEQUALVERIFY'] : ['SUB', 2, 'MUL', 3, 'ADD', 'DEPTH', 'NUMEQUALVERIFY'], 2);
    parseHead(S); if (!MFIN) parseFin(S);
    dropAllBut(S, ['lo', 'hi', 'ROOTS', 'FROOTS', 'FIN', 'TBL']);
    const useQmerkle = !!X.qmerkle && vk.trees.every((tr) => tr.capH === vk.capHeight && (tr.depth - tr.capH) % 2 === 0);
    if (useQmerkle) { S.roll('ROOTS'); S.roll('FROOTS'); S.raw(['CAT'], 2, ['ALLROOTS']); }
    // TBL -> numbers: Q indices (idxB bytes), then u64 values
    S.roll('TBL'); S.raw([Q * vk.idxB, 'SPLIT', 'SWAP', 'BEGIN', vk.idxB, 'SPLIT', 'SWAP', 'BIN2NUM', 'SWAP', 'SIZE', 'NOT', 'UNTIL', 'DROP'], 1, ['TB8', ...names('idx', Q)]);
    S.roll('TB8'); S.raw([F.RDV, 'INVOKE'], 1, tblNames.slice(Q));
    mark(S, 'entry');
    // alpha' ladder and the packed row keys (genn AZ loop: the row-key parts only)
    const Kname = new Map(); let kseq = 0;
    for (const hh of vk.heights) {
      const cl = vk.claims.filter((c) => c.logH === hh);
      const st = [...names('zq', D), ...names('za', D)];
      S.push(1, 'zq0'); S.push(0, 'zq1'); S.push(0, 'zq2');
      names('ap', D).forEach((x, i) => S.pick(x, 'za' + i));
      const segs = []; cl.forEach((c) => { const l = segs[segs.length - 1]; if (l && l.ptl === c.ptl) l.n += c.width; else segs.push({ptl: c.ptl, n: c.width}); });
      for (const sg of segs) {
        const key = `KR_${sg.ptl}`;
        if (!F[key]) {
          F[key] = defFn(key, localFn([...st, 'n'], (s) => {
            const bb = new PB(D, F);
            const SD = X.pack18 ? 18 : SB;
            bb.let(sum(...names('zq', D).map((x, c) => { const sh = 8 * SD * (D * sg.ptl + c); return sh ? op('LSHIFTNUM', V(x), K(sh)) : V(x); })), 'kk');
            compileSlp(s, bb.prog, {keep: names('zq', D)});
            s.roll('kk'); s.raw(['TOALTSTACK'], 1);
            const b3 = new PB(D, F); b3.mul(names('zq', D), names('za', D), names('zn', D)); compileSlp(s, b3.prog, {keep: names('za', D)});
            names('zn', D).forEach((x, i) => s.rename(x, 'zq' + i));
            s.roll('n'); s.raw(['1SUB'], 1, ['n']);
            s.arrange([...st, 'n']);
            return [...st, 'n'];
          }));
        }
        S.raw([sg.n, 'BEGIN', F[key], 'INVOKE', 'DUP', 'NOT', 'UNTIL', 'DROP'], st.length, st);
      }
      for (const x of st) S.drop(x);
      for (const c of cl) for (let j = 0; j < c.width; j++) Kname.set(`${c.ri}:${c.mi}:${c.p}:${j}`, 'K' + kseq++);
    }
    const Kn = Array.from({length: kseq}, (_, k) => 'K' + k);
    g.rowList = {};
    for (const hh of vk.heights) {
      const rl = []; vk.rounds.forEach((r, bi) => r.matrices.forEach((m, mi) => { if (m.logH === hh) for (let j = 0; j < m.width; j++) rl.push([bi, mi, j, m.points]); }));
      g.rowList[hh] = rl;
    }
    // opt.qloop: pop K keys from altstack in compact loops and sum multi-point matrices in place (reverse rowList order)
    let didLoopKeys = false;
    if (X.qloop && vk.heights.length === 1) {
      const hh = vk.heights[0], rl = g.rowList[hh];
      // Build matrix segments in reverse order and check they partition K0..K_{kseq-1} from top of altstack down
      const mats = [];
      let riEnd = rl.length;
      for (let bi = vk.rounds.length - 1; bi >= 0; bi--) {
        const ms = vk.rounds[bi].matrices;
        for (let mi = ms.length - 1; mi >= 0; mi--) {
          if (ms[mi].logH !== hh) continue;
          const w = ms[mi].width, npt = ms[mi].points;
          mats.push({bi, mi, w, npt, ri0: riEnd - w});
          riEnd -= w;
        }
      }
      let cur = kseq, okSeq = riEnd === 0;
      for (const m of mats) {
        if (m.npt !== 1 && m.npt !== 2) { okSeq = false; break; }
        for (let p = m.npt - 1; p >= 0; p--) {
          for (let j = m.w - 1; j >= 0; j--) {
            if (Kname.get(`${m.bi}:${m.mi}:${p}:${j}`) !== `K${--cur}`) okSeq = false;
          }
        }
      }
      if (okSeq && cur === 0) {
        // Merge adjacent npt === 1 matrices into one pop loop
        const ops = [];
        for (const m of mats) {
          const last = ops[ops.length - 1];
          const namesRev = Array.from({length: m.w}, (_, k) => `kr${hh}_${m.ri0 + m.w - 1 - k}`);
          if (m.npt === 1 && last?.npt === 1) { last.w += m.w; last.names.push(...namesRev); }
          else ops.push({npt: m.npt, w: m.w, names: namesRev});
        }
        for (const op of ops) {
          S.raw([op.w, 'BEGIN', 'FROMALTSTACK', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'], 0, op.names);
          if (op.npt === 2) {
            S.raw([op.w, 'BEGIN', 'FROMALTSTACK', op.w + 1, 'ROLL', 'ADD', 'SWAP', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'], op.w, op.names);
          }
        }
        didLoopKeys = true;
      }
    }
    if (!didLoopKeys) {
      S.raw(Array(kseq).fill('FROMALTSTACK'), 0, [...Kn].reverse());
      for (const hh of vk.heights) {
        g.rowList[hh].forEach(([bi, mi, j, npt], ri) => {
          const ks = Array.from({length: npt}, (_, p) => Kname.get(`${bi}:${mi}:${p}:${j}`));
          S.roll(ks[0]); for (const x of ks.slice(1)) { S.roll(x); S.raw(['ADD'], 2, [ks[0]]); }
          S.rename(ks[0], `kr${hh}_${ri}`);
        });
      }
    }
    for (const x of names('ap', D)) S.drop(x);
    mark(S, 'row-keys');
    // fold columns, tables, final polynomial (genn consts / unpack)
    {
      const b = new PB(D, F);
      for (let r = 0; r < NR; r++) {
        let be = names(`be${r}_`, D);
        for (let l = 0; l < vk.logArities[r]; l++) { if (l) be = b.sq(be); b.call(F.COLSK, be, D, names(`fc${r}_${l}_`, D)); }
        if (vk.rollIn[r] !== null) b.sq(be, names(`bpa${r}_`, D));
      }
      compileSlp(S, b.prog, {keep: []});
    }
    const la0 = vk.logArities[0], hf0 = vk.logH - la0, nT = Math.ceil(hf0 / 4);
    for (let k = 0; k < nT; k++) { const Gk = g2(vk.logH - (hf0 - 4 - 4 * k)); S.push(Gk, 'G'); S.raw([tblFn(4), 'INVOKE'], 1, names(`T${k}_`, 16)); }
    for (const la of [...new Set(vk.logArities)]) { S.push(g2(la), 'G'); S.raw([tblFn(la), 'INVOKE'], 1, names(`W${la}_`, 1 << la)); }
    g.unpack(S);
    mark(S, 'consts');
    // the query loop: q from lo to hi - 1
    S.roll('hi'); S.roll('lo'); S.rename('lo', 'q');
    const QA = S.clone();
    { QA.pick('q'); const d = QA.depth('idx' + (Q - 1)) - 1 + Q - 1; QA.raw([d, 'SWAP', 'SUB', 'PICK'], 1, ['idx']); }
    if (FLAT) {
      QA.raw(['DEPTH', '1SUB', 'ROLL', 'SIZE', vk.blob.total + vk.pathB, 'NUMEQUALVERIFY', vk.blob.total, 'SPLIT', 'TOALTSTACK'], 0, ['L']);
      g.emitQuery(QA);
      QA.raw(['FROMALTSTACK', 'FROMALTSTACK'], 0, ['kb', 'PTH']);
    } else {
      QA.raw(['DEPTH', '1SUB', 'ROLL', 'SIZE', vk.blob.total, 'NUMEQUALVERIFY'], 0, ['L']);
      g.emitQuery(QA);
      QA.raw(['FROMALTSTACK'], 0, ['kb']);
      QA.raw(['DEPTH', '1SUB', 'ROLL', 'SIZE', vk.pathB, 'NUMEQUALVERIFY'], 0, ['PTH']);
    }
    if (useQmerkle) {
      const rootsLen = vk.ptItems.find(([k]) => k === 'ROOTS')[1];
      if (!F.MCLIMB) {
        const use4 = vk.trees.every((tr) => (tr.depth - tr.capH) >= 6 && (tr.depth - tr.capH) % 4 === 2);
        F.MCLIMB = defFn('MCLIMB', localFn(['idxN', 'dgs', 'pth', 'cp', 'off', 'sh', 'd1', 'n2'], (t) => {
          t.roll('dgs'); t.raw([h, 'SPLIT'], 1, ['cur', 'dgs']);
          t.pick('idxN'); t.roll('sh'); t.raw(['RSHIFTNUM'], 2, ['k']); t.roll('d1'); t.raw(['ADD'], 2, ['k']);
          t.roll('pth'); t.pick('n2'); t.raw([2 * h, 'MUL', 'SPLIT'], 2, ['pt', 'pth']);
          t.roll('k'); t.roll('cur'); t.roll('pt'); t.roll('n2');
          if (use4) {
            // n2 = 2*n4 + 1: run F2 twice per iteration (n4 times) + one final F2 (cuts loop overhead in half)
            t.raw([1, 'RSHIFTNUM', 'BEGIN', 'TOALTSTACK', OPS.F2, 'INVOKE', OPS.F2, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP', OPS.F2, 'INVOKE'], 4, ['k', 'cur', 'pt']);
          } else {
            t.raw(['BEGIN', 'TOALTSTACK', OPS.F2, 'INVOKE', 'FROMALTSTACK', '1SUB', 'DUP', 'NOT', 'UNTIL', 'DROP'], 4, ['k', 'cur', 'pt']);
          }
          t.roll('pt'); t.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
          t.roll('cur'); t.roll('cp'); t.roll('k'); t.roll('off');
          t.raw(['SWAP', 1 << vk.capHeight, 'SUB', h, 'MUL', 'ADD', 'SPLIT', 'NIP', h, 'SPLIT', 'DROP', 'EQUALVERIFY'], 4);
          t.arrange(['idxN', 'dgs', 'pth']);
          return ['idxN', 'dgs', 'pth'];
        }));
      }
      QA.roll('kb'); QA.raw([4, 'SPLIT', 'SWAP', 'BIN2NUM', 'SWAP'], 1, ['idxN', 'dgs']);
      QA.roll('PTH'); QA.rename('PTH', 'pth');
      for (const tr of vk.trees) {
        const off = tr.kind === 'fri' ? rootsLen + vk.friOff[tr.r] : vk.capOff[tr.name];
        QA.pick('ALLROOTS', 'cp'); QA.push(off, 'off'); QA.push(tr.shift, 'sh'); QA.push(1 << tr.depth, 'd1'); QA.push((tr.depth - tr.capH) >> 1, 'n2');
        QA.raw([F.MCLIMB, 'INVOKE'], 8, ['idxN', 'dgs', 'pth']);
      }
      QA.roll('pth'); QA.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
      QA.roll('dgs'); QA.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
      QA.drop('idxN');
    } else {
      // opt.ptree: PTH (size checked above) is cut into one piece per tree first, so that a level re-pushes the rest of
      // its tree's piece only. Piece t is the same byte range of PTH that tree t's climb reads in the baseline.
      const nTr = vk.trees.length;
      if (X.ptree) QA.raw(vk.trees.slice(0, -1).flatMap((tr) => [(tr.depth - tr.capH) * h, 'SPLIT']), 1, names('PT', nTr));
      vk.trees.forEach((tr, ti) => {
        QA.pick('kb'); QA.raw([4, 'SPLIT', ...(ti ? [ti * h, 'SPLIT', 'NIP'] : []), h, 'SPLIT', 'DROP', 'SWAP', 'BIN2NUM', ...(tr.shift ? [tr.shift, 'RSHIFTNUM'] : []), 1 << tr.depth, 'ADD', 'SWAP'], 1, ['k', 'cur']);
        if (X.ptree) { QA.roll('PT' + ti); QA.rename('PT' + ti, 'PTH'); } else
        QA.roll('PTH');
        let d = tr.depth - tr.capH; const runs = [];
        for (const [len, id] of [[16, OPS.F16], [8, OPS.F8], [4, OPS.F4], [2, OPS.F2], [1, OPS.F1]]) while (d >= len) { runs.push(id); d -= len; }
        QA.raw(runs.flatMap((id) => [id, 'INVOKE', 'DROP']), 3, ['k', 'cur', 'PTH']);
        const [src, off] = tr.kind === 'fri' ? ['FROOTS', vk.friOff[tr.r]] : ['ROOTS', vk.capOff[tr.name]];
        QA.roll('cur'); QA.pick(src, 'cp'); QA.roll('k');
        QA.raw([1 << tr.capH, 'SUB', h, 'MUL', ...(off ? [off, 'ADD'] : []), 'SPLIT', 'NIP', h, 'SPLIT', 'DROP', 'EQUALVERIFY'], 3);
        // opt.ptree: every piece must be used up by its climb (the baseline checks this once, after the last tree)
        if (X.ptree && ti < nTr - 1) { QA.roll('PTH'); QA.raw([new Uint8Array(0), 'EQUALVERIFY'], 1); }
      });
      QA.roll('PTH'); QA.raw([new Uint8Array(0), 'EQUALVERIFY'], 1);
      QA.drop('kb');
    }
    if (QA.st.length !== S.st.length || !QA.st.every((x) => S.st.includes(x))) throw new Error('QRY query function changes the shape: ' + QA.st.filter((x) => !S.st.includes(x)) + ' / ' + S.st.filter((x) => !QA.st.includes(x)));
    QA.arrange(S.st);
    const idQ = defFn('QA', QA.bytes());
    S.raw(['BEGIN', idQ, 'INVOKE', '1ADD', '2DUP', 'NUMEQUAL', 'UNTIL'], 0);
    mark(S, 'queries');
    cleanup(S);
    return S.bytes();
  };
  // fresh path runs (genn merkleFns: F1 .. F16 only)
  {
    const freshLevel = ['FROMALTSTACK', 'DUP', 2, 'MOD', 'SWAP', 1, 'RSHIFTNUM', 'FROMALTSTACK', h, 'SPLIT', 'TOALTSTACK', 'SWAP', 'TOALTSTACK', 'SWAP', 'ROLL', 'CAT', 'SHA256'];
    const freshRun = (n) => asm('TOALTSTACK', 'SWAP', 'TOALTSTACK', Array.from({length: n}, () => freshLevel), 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'SWAP', 0);
    if (X.qmerkle && vk.trees.every((tr) => tr.capH === vk.capHeight && (tr.depth - tr.capH) % 2 === 0)) {
      defFn('F2', asm('TOALTSTACK', 'SWAP', 'TOALTSTACK', Array.from({length: 2}, () => freshLevel), 'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'SWAP'), OPS.F2);
    } else {
      defFn('F1', freshRun(1), OPS.F1); defFn('F2', freshRun(2), OPS.F2);
      defFn('F4', X.floop ? asm(OPS.F2, 'INVOKE', 'DROP', OPS.F2, 'INVOKE') : freshRun(4), OPS.F4);
      defFn('F8', asm(OPS.F4, 'INVOKE', 'DROP', OPS.F4, 'INVOKE'), OPS.F8);
      defFn('F16', asm(OPS.F8, 'INVOKE', 'DROP', OPS.F8, 'INVOKE'), OPS.F16);
    }
  }
  const roleFn = (kind, index, body) => { fns.set(`ROLE${kind}_${index}`, {id: ROLE_BASE + 100 * kind + index, body: Uint8Array.from(body)}); };
  const idFIN = MFIN ? null : defFn('FINR', finRole());
  const idQRY = defFn('QROLE', qryRole());
  const codeBodies = MFIN ? parts.map((_, j) => codeRole(j + 1)) : null;
  const codeRoles = MFIN ? null : parts.map((_, j) => defFn('CODE' + (j + 1), codeRole(j + 1)));
  plan.txs.forEach((tx, kind) => {
    roleFn(kind, 0, headRole(kind));
    for (let i = 1; i <= nc; i++) roleFn(kind, i, MFIN ? codeBodies[i - 1] : (kind === 0 ? asm(codeRoles[i - 1], 'INVOKE') : asm('DEPTH', 1, 'NUMEQUALVERIFY', 'DROP', 1)));
    if (!MFIN) roleFn(kind, FIN_IN, asm(idFIN, 'INVOKE'));
    tx.qry.forEach(([lo, hi], j) => roleFn(kind, QRY0 + j, asm(lo, hi, idQRY, 'INVOKE')));
  });
  // ---------------- code blobs and R ----------------
  const kindCode = T === 1 ? asm(0) : asm(0, 'UTXOTOKENCATEGORY', 'SIZE', 'NIP', 33, 'NUMEQUAL', 'IF', 0, 'ELSE', 0, 'UTXOTOKENCOMMITMENT', 1, 'SPLIT', 'DROP', 'BIN2NUM', 'ENDIF');
  const inCount = plan.txs.map((tx) => QRY0 + tx.qry.length);
  const dispatch = MFIN
    ? asm(inCount[0], 'TXINPUTCOUNT', 'NUMEQUALVERIFY',
      'INPUTINDEX', 'UTXOBYTECODE', inCount[0] - 1,
      'BEGIN', 'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY', '1SUB', 'DUP', 0, 'LESSTHAN', 'UNTIL', '2DROP',
      'INPUTINDEX', ROLE_BASE, 'ADD', 'INVOKE')
    : asm({raw: kindCode},
      ...(T === 1 ? [inCount[0]] : [...[...inCount].reverse(), T, 'PICK', 'PICK', 'TOALTSTACK', ...Array(T).fill('DROP'), 'FROMALTSTACK']),
      'TXINPUTCOUNT', 'NUMEQUALVERIFY',
      'INPUTINDEX', 'UTXOBYTECODE', 'TXINPUTCOUNT', '1SUB',
      'BEGIN', 'DUP', 'UTXOBYTECODE', 2, 'PICK', 'EQUALVERIFY', '1SUB', 'DUP', 0, 'LESSTHAN', 'UNTIL', '2DROP',
      100, 'MUL', 'INPUTINDEX', 'ADD', ROLE_BASE, 'ADD', 'INVOKE');
  // opt.compact: the function table is rewritten by compact.mjs (outlined helpers, renumbered identifiers). The role
  // identifiers (computed by the dispatch) and the DAG op identifiers (bytes of the constraint program, invoked by
  // D_RUN) keep their values. compactTable checks that inlining the helpers gives this table back, byte for byte.
  let table = [...fns.entries()].map(([name, f]) => ({name, id: f.id, body: f.body}));
  if (X.compact) {
    // the dispatch is not in the table: it must not call a table function by a literal identifier (it would not be
    // renumbered); its one OP_INVOKE is the computed role call
    { const dt = tokens(dispatch); if (dt.some((t) => t.call !== undefined) || dt.filter((t) => t.computed).length !== 1) throw new Error('opt.compact: unexpected call in the dispatch'); }
    const co = typeof X.compact === 'object' ? {...X.compact} : {};
    if (X.maxN) co.maxN = X.maxN;
    if (X.c2p) co.c2p = true;
    if (X.compact === 'prof') {
      // priced outlining: an outlined call costs 201 op-cost per execution; role r is charged l<r> percent of the
      // bytes that op-cost would cost as padding, in every input of the role (lh HEAD, lc CODE, lf FIN, lq QRY)
      profiles ??= JSON.parse(readFileSync(PROFILE_FILE, 'utf8'));
      const pr = profiles[profileKey(X)];
      if (!pr) throw new Error(`opt.compact=prof: no execution profile for [${profileKey(X)}]; run profile-exec.mjs --opt ${profileKey(X)} VECTOR`);
      co.execs = Object.fromEntries(Object.entries(pr.bodies).map(([n, r]) => [n, Object.fromEntries(Object.entries(r).map(([role, c]) => [role, unrle(c)]))]));
      const unit = 201 / 800, nQ = Math.max(...plan.txs.map((tx) => tx.qry.length));
      co.price = {HEAD: (X.lh ?? 0) / 100 * unit, CODE1: (X.lc ?? 0) / 100 * unit, CODE2: (X.lc ?? 0) / 100 * unit, FIN: (X.lf ?? 0) / 100 * unit, QRY: (X.lq ?? 0) / 100 * unit * nQ};
      co.hotRe = '';
    }
    const hotRe = co.hotRe === undefined ? HOT_RE : co.hotRe && new RegExp(co.hotRe);
    delete co.hotRe;
    table = compactTable(table, {fixed: table.filter((f) => /^(ROLE\d|D_(?!RUN))/.test(f.name)).map((f) => f.name), computed: ['D_RUN'],
      reserved: [[100, 113], [ID_CODE, ID_CODE + nc]], hot: hotRe ? table.filter((f) => hotRe.test(f.name)).map((f) => f.name) : [], ...co});
  }
  const defs = table.map((f) => ({name: f.name, bytes: asm(f.body, f.id, 'DEFINE')}));
  const LIM = opts.looseBlob ? 65_000 : 10_000 - 3 - 25 - (PUB ? pushLen(perB) : 0);   // a CODE input's unlocking: the blob push, (kind 0) its 25-byte ACC push, (opt.pub) PER
  const total = defs.reduce((a, d) => a + d.bytes.length, 0) + dispatch.length;
  const target = Math.min(LIM, Math.ceil(total / nc) + (opts.blobSlack ?? 200));
  const blobs = Array.from({length: nc}, () => []);
  let bi = 0, usedB = 0;
  // largest first into the emptiest blob (first fit by size), dispatch in the last blob
  const order = [...defs].sort((x, y) => y.bytes.length - x.bytes.length);
  const sizes = Array(nc).fill(0); sizes[nc - 1] = dispatch.length;
  for (const d of order) {
    let best = -1; for (let i = 0; i < nc; i++) if (sizes[i] + d.bytes.length <= (i === nc - 1 ? LIM : target) && (best < 0 || sizes[i] < sizes[best])) best = i;
    if (best < 0) for (let i = 0; i < nc; i++) if (sizes[i] + d.bytes.length <= LIM && (best < 0 || sizes[i] < sizes[best])) best = i;
    if (best < 0) throw new Error(`code does not fit ${nc} blob(s) of ${LIM} B (total ${total} B)`);
    blobs[best].push(d); sizes[best] += d.bytes.length;
  }
  void bi; void usedB;
  const code = blobs.map((b, i) => Uint8Array.from([...b.flatMap((x) => [...x.bytes]), ...(i === nc - 1 ? dispatch : [])]));
  const redeem = R50
    ? (() => { const c = code[0], hd = pushPrefix(c.length); return asm(1, 'INPUTBYTECODE', hd.length + c.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', sha(Uint8Array.from([...hd, ...c])), 'EQUALVERIFY', hd.length, 'SPLIT', 'NIP', -1, 'DEFINE', -1, 'INVOKE'); })()
    : asm(
      code.map((c, i) => { const hd = pushPrefix(c.length); return [i + 1, 'INPUTBYTECODE', hd.length, 'SPLIT', 'SWAP', Uint8Array.from(hd), 'EQUALVERIFY', c.length, 'SPLIT', 'DROP', 'DUP', 'SHA256', sha(c), 'EQUALVERIFY', ID_CODE + i + 1, 'DEFINE']; }),
      code.map((_, i) => [ID_CODE + i + 1, 'INVOKE']));
  if (redeem.length > 201) throw new Error(`R is ${redeem.length} B > 201 (P2S)`);
  const defineBytes = code.reduce((a, c) => a + c.length, 0) + table.reduce((a, f) => a + f.body.length, 0);
  return {code, redeem, fns, table, dispatch, g, nc, parts, pub: PUB, pert: PERT, mfin: MFIN, r50: R50, flat: FLAT, perOrder, hItems, fItems, inCount, FIN_IN, QRY0, codeTotal: total, defineBytes,
    fnSizes: table.map((f) => [f.name, f.body.length]).sort((a, b) => b[1] - a[1])};
}
const le8b = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b; };
