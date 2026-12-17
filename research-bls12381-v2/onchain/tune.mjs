// Fit placement and zero fillers of a v2 layout on the real patched libauth VM (standard mode).
import {writeFileSync, readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';

const MARGIN = Number(process.env.MARGIN ?? 0.062);
const WIT = process.env.WIT ?? 'forced:44,forced:44:0,forced:44:1,forced:44d3,forced:44d3:0,forced:44d3:1,forced:44d3:2,forced:44d3:3,forced:45,forced:46,all15,all15:0,all15:1,all15:2,all15:3,dense,random:1,random:2,random:3';
const L = JSON.parse(process.argv[2] ?? readFileSync(new URL('./layout.json', import.meta.url), 'utf8'));
L.place.fill = L.place.fill ?? [0, 0, 0, 0];
L.bc = L.bc ?? false;
L.p2s = L.p2s ?? true;
L.modes = L.modes ?? ['l', 'l', 'l', 'l'];

for (let it = 0; it < 8; it++) {
  const env = {
    ...process.env,
    USE_BC: L.bc ? '1' : '0',
    USE_P2S: L.p2s ? '1' : '0',
    NATIVE_MODES: L.modes.join(','),
    NATIVE_CUTS: L.cuts.join(','),
    NATIVE_PLACE: JSON.stringify(L.place),
    WIT,
  };
  const out = execFileSync('node', ['--input-type=module', '-e', `
    const {buildAll} = await import('./script.mjs');
    const {txPushes, PLACE, USE_P2S} = await import('./protocol.mjs');
    const {witnessFor} = await import('./measure.mjs');
    const {lockingFor, txOf, unlockingsFor, evalTxUnlimited, scoreOf} = await import('./vm.mjs');
    const {FIXTURES} = await import('./math.mjs');
    const {prove} = await import('./protocol.mjs');
    const b = buildAll();
    const res = [];
    for (const spec of process.env.WIT.split(',')) {
      const w = await witnessFor(spec);
      const un = unlockingsFor(txPushes(w, b.blob), b.R, USE_P2S);
      const ctx = txOf(un, un.map(() => lockingFor(b.R, USE_P2S)));
      const rs = evalTxUnlimited(ctx, 'standard');
      res.push({spec, nq: w.nq, rs: rs.map((x) => ({ok: x.ok, op: x.op, U: x.bytes}))});
    }
    const wc = prove(FIXTURES.committed);
    const unc = unlockingsFor(txPushes(wc, b.blob), b.R, USE_P2S);
    const ctxc = txOf(unc, unc.map(() => lockingFor(b.R, USE_P2S)));
    console.log(JSON.stringify({blob: b.blob.length, R: b.R.length, score: scoreOf(ctxc), K: PLACE.K, res}));
  `], {env, cwd: new URL('.', import.meta.url).pathname, maxBuffer: 1 << 26}).toString();
  const m = JSON.parse(out.trim().split('\n').at(-1));
  L.place.K = m.K;
  if (m.res.some((x) => x.rs.some((y) => !y.ok))) {
    throw new Error('a witness is rejected: ' + JSON.stringify(m.res.map((x) => [x.spec, x.rs.map((y) => y.ok)])));
  }
  const slack = [0, 1, 2, 3].map((i) => Math.min(...m.res.map((x) => {
    const r = x.rs[i];
    return r.U - (Math.ceil(r.op / (800 * (1 - MARGIN))) - 41);
  })));
  const maxU = [0, 1, 2, 3].map((i) => Math.max(...m.res.map((x) => x.rs[i].U)));
  const roomCap = maxU.map((u) => 10000 - u);
  let changed = false;
  const fill = L.place.fill.slice();
  for (let i = 0; i < 4; i++) if (fill[i] > 0 && slack[i] > 0) {
    const d = Math.min(fill[i], slack[i]); fill[i] -= d; slack[i] -= d;
    if (fill[i] === 0) slack[i] += 3;
    changed = true;
  }
  const edges = [];
  if (L.place.blob.length === 2) {
    edges.push({
      a: L.place.blob[0], b: L.place.blob[1],
      move: (from, t) => { L.place.blobLens[0] += from === L.place.blob[0] ? -t : t; },
      room: (from, to) => Math.min(from === L.place.blob[0] ? L.place.blobLens[0] - 500 : (m.blob - L.place.blobLens[0] - 500), roomCap[to]),
    });
  }
  L.place.K.forEach((pcs) => {
    for (let x = 0; x < pcs.length; x++) for (let y = x + 1; y < pcs.length; y++) {
      const px = pcs[x], py = pcs[y];
      edges.push({
        a: px[0], b: py[0],
        move: (from, t) => { if (from === px[0]) { px[1] -= t; py[1] += t; } else { py[1] -= t; px[1] += t; } },
        room: (from, to) => Math.min(from === px[0] ? px[1] - 48 : py[1] - 48, roomCap[to]),
      });
    }
  });
  for (let pass = 0; pass < 8; pass++) for (const e of edges) {
    const [rich, poor] = slack[e.a] > slack[e.b] ? [e.a, e.b] : [e.b, e.a];
    let t = Math.floor((slack[rich] - slack[poor]) / 2);
    if (slack[poor] >= 0) t = Math.min(t, Math.max(0, slack[rich]));
    t = Math.min(t, e.room(rich, poor));
    if (t >= 8) { e.move(rich, t); slack[rich] -= t; slack[poor] += t; roomCap[poor] -= t; roomCap[rich] += t; changed = true; }
  }
  for (let i = 0; i < 4; i++) if (slack[i] < 0) {
    fill[i] += -slack[i] + (fill[i] === 0 ? 3 : 0);
    changed = true;
  }
  console.log(`iter ${it}: score=${m.score} R=${m.R} blob=${m.blob} slack=${slack.join(',')} maxU=${maxU.join(',')} fill->${fill.join(',')}`);
  L.place.fill = fill;
  if (!changed) break;
}

writeFileSync(new URL('./layout.json', import.meta.url), JSON.stringify({
  note: `v2 layout tuned at MARGIN=${MARGIN}`,
  bc: L.bc,
  p2s: L.p2s,
  modes: L.modes,
  cuts: L.cuts,
  place: L.place,
}, null, 1) + '\n');
console.log('wrote layout.json');
