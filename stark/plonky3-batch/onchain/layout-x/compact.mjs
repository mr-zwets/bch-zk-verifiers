// compact.mjs: byte-level code compaction of a function table (layout experiment, see NOTES.md).
//
// Input: the function table of the a' generator, [{name, id, body}], and the code that is not in the table (the
// dispatch at the end of the last blob). Output: a table with the same named functions plus helper functions.
// Two rewrites, both mechanical:
//   outline   a repeated instruction sequence X is moved into a helper function h; every occurrence becomes
//             <h> OP_INVOKE. X never contains control flow (IF/NOTIF/ELSE/ENDIF/BEGIN/UNTIL), OP_DEFINE, a computed
//             OP_INVOKE, or an opcode that reads the active bytecode or a signature. OP_INVOKE runs the body on the
//             same stack and alternate stack, so <h> OP_INVOKE acts as X does in place.
//   renumber  function identifiers are reassigned so that the most used ones are one byte (OP_1 .. OP_16).
//             Identifiers that are computed at run time keep their value (`fixed`).
// `expandTable` is the inverse: it inlines every helper and maps identifiers back. `compactTable` asserts that the
// expansion equals the input table byte for byte, so the compacted code runs the same instruction sequence as the
// baseline apart from the <h> OP_INVOKE pairs and the identifier values.
import {bigIntToVmNumber, encodeDataPush, vmNumberToBigInt} from '@bitauth/libauth';

const OP_INVOKE = 0x8a, OP_DEFINE = 0x89;
// opcodes a helper body may not contain
const BARRED = new Set([0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x6a, OP_DEFINE, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xba, 0xbb, 0xc1, 0x61]);
const hex = (b) => Buffer.from(b).toString('hex');
const pushNum = (n) => encodeDataPush(bigIntToVmNumber(BigInt(n)));

// instructions of a bytecode: {bytes, push?: item bytes, op?: opcode}
export function decode(b) {
  const out = []; let i = 0;
  while (i < b.length) {
    const o = b[i]; let n = -1, h = 1;
    if (o >= 1 && o <= 75) n = o; else if (o === 0x4c) { n = b[i + 1]; h = 2; } else if (o === 0x4d) { n = b[i + 1] | (b[i + 2] << 8); h = 3; } else if (o === 0x4e) throw new Error('PUSHDATA4');
    if (n >= 0) { if (i + h + n > b.length) throw new Error('truncated push'); out.push({bytes: b.subarray(i, i + h + n), push: b.subarray(i + h, i + h + n)}); i += h + n; continue; }
    if (o === 0x00) out.push({bytes: b.subarray(i, i + 1), push: new Uint8Array(0)});
    else if (o === 0x4f) out.push({bytes: b.subarray(i, i + 1), push: Uint8Array.of(0x81)});
    else if (o >= 0x51 && o <= 0x60) out.push({bytes: b.subarray(i, i + 1), push: Uint8Array.of(o - 0x50)});
    else out.push({bytes: b.subarray(i, i + 1), op: o});
    i++;
  }
  return out;
}
// tokens: a push directly followed by OP_INVOKE is one token {call: id (hex of the pushed item)}; other instructions
// are {raw: hex}. An OP_INVOKE that is not directly preceded by a push is a computed call: {raw, computed: true}.
export function tokens(body) {
  const ins = decode(body), out = [];
  for (let i = 0; i < ins.length; i++) {
    const x = ins[i], nx = ins[i + 1];
    if (x.push !== undefined && nx && nx.op === OP_INVOKE) { out.push({call: hex(x.push), ii: i}); i++; continue; }
    if (x.op === OP_INVOKE) { out.push({raw: hex(x.bytes), computed: true, barred: true, ii: i}); continue; }
    out.push({raw: hex(x.bytes), barred: x.op !== undefined && BARRED.has(x.op), ii: i});
  }
  out.nInstr = ins.length;
  return out;
}
const idHexOf = (n) => hex(bigIntToVmNumber(BigInt(n)));
const idNumOf = (h) => Number(vmNumberToBigInt(Uint8Array.from(Buffer.from(h, 'hex')), {requireMinimalEncoding: false}));
const callBytes = (n) => Uint8Array.from([...pushNum(n), OP_INVOKE]);
// bytes of a token list; idMap: id hex -> number (identity when absent)
function encode(toks, idMap) {
  const parts = [];
  for (const t of toks) {
    if (t.call !== undefined) { const n = idMap ? idMap.get(t.call) : idNumOf(t.call); if (n === undefined) throw new Error('call to an unknown function ' + t.call); parts.push(callBytes(n)); }
    else parts.push(Buffer.from(t.raw, 'hex'));
  }
  return Uint8Array.from(Buffer.concat(parts));
}
const defLen = (bodyLen, idLen) => bodyLen + (bodyLen <= 75 ? 1 : bodyLen <= 255 ? 2 : 3) + idLen + 1;
const idPushLen = (n) => pushNum(n).length;

// table: [{name, id, body}]; opts: {hot: names of functions whose bodies are left as they are, fixed: names whose
// identifier is computed at run time (kept), computed: names of the bodies that hold a computed OP_INVOKE,
// reserved: identifier ranges not to hand out, maxN, minSave, outline (default true), renumber (default true),
// execs + price: op-cost pricing of an outlined call. execs: name -> {role: executions per instruction index} (from
// profile-exec.mjs), price: {role: bytes charged per execution of an outlined call}. A sequence is outlined only if
// the bytes it saves exceed the charge. Pricing changes which sequences are chosen, never what a rewrite is.}
export function compactTable(table, opts = {}) {
  const hot = new Set(opts.hot ?? []), fixed = new Set(opts.fixed ?? []);
  const maxN = opts.maxN ?? 16;
  const fns = table.map((f) => ({name: f.name, id: f.id, key: idHexOf(f.id), toks: tokens(f.body), frozen: hot.has(f.name), helper: false}));
  const roles = Object.keys(opts.price ?? {}), priceV = roles.map((r) => opts.price[r]);
  const charge = (t) => { let c = 0; for (let k = 0; k < priceV.length; k++) c += priceV[k] * t.e[k]; return c; };
  for (const f of fns) {
    const ex = opts.execs?.[f.name];
    if (opts.execs && !ex) throw new Error(`compactTable: no execution profile for ${f.name} (run profile-exec.mjs for these options)`);
    // a body whose instruction count differs from the profiled one (a statement constant of another length, e.g. a
    // ROOT lane below 128) is priced at its highest profiled count throughout: fewer sequences are outlined there
    const flat = roles.map((r) => (ex?.[r] && ex[r].length !== f.toks.nInstr ? Math.max(...ex[r]) : null));
    for (const t of f.toks) t.e = roles.map((r, k) => flat[k] ?? ex?.[r]?.[t.ii] ?? 0);
  }
  { const seen = new Set(); for (const f of fns) { if (seen.has(f.key)) throw new Error('duplicate function id ' + f.id); seen.add(f.key); } }
  // every computed OP_INVOKE must be declared: opts.computed = names of the bodies that contain one
  const computedIn = new Set(opts.computed ?? []);
  for (const f of fns) if (f.toks.some((t) => t.computed) !== computedIn.has(f.name)) throw new Error(`computed OP_INVOKE: ${f.name} ${computedIn.has(f.name) ? 'has none' : 'is not declared'}`);
  for (const f of fns) for (const t of f.toks) if (t.call !== undefined && !fns.some((x) => x.key === t.call)) throw new Error(`${f.name} calls an undefined function ${t.call}`);
  const tokLen = (t) => (t.call !== undefined ? callLenOf(t.call) : t.raw.length / 2);
  // during the search every call is costed at CALL bytes (helper calls included); the final sizes come from encode()
  const CALL = opts.callCost ?? 3;
  const c2p = !!opts.c2p;
  let hotCalls = new Set(), thresh1B = Infinity;
  const callLenOf = (key) => (c2p && hotCalls.has(key) ? 2 : CALL);
  const n1B = c2p ? 17 : 16; // 0 + 1..16 when c2p
  let hseq = 0;
  if (opts.outline ?? true) {
    for (;;) {
      if (c2p) {
        const cc = new Map(fns.map((f) => [f.key, 0]));
        for (const f of fns) for (const t of f.toks) if (t.call !== undefined) cc.set(t.call, cc.get(t.call) + 1);
        const nf = fns.filter((f) => f.helper || !fixed.has(f.name)).sort((a, b) => cc.get(b.key) - cc.get(a.key) || a.name.localeCompare(b.name));
        hotCalls = new Set(nf.slice(0, n1B).map((f) => f.key));
        thresh1B = nf.length >= n1B ? cc.get(nf[n1B - 1].key) : 0;
      }
      // count the non-overlapping occurrences of every barred-free n-gram in the unfrozen bodies
      const cand = new Map();
      for (const f of fns) {
        if (f.frozen) continue;
        const T = f.toks, keys = T.map((t) => (t.call !== undefined ? 'c' + t.call : t.raw));
        for (let i = 0; i < T.length; i++) {
          let k = '', len = 0;
          for (let n = 1; n <= maxN && i + n <= T.length; n++) {
            const t = T[i + n - 1]; if (t.barred) break;
            k += keys[i + n - 1] + ' '; len += tokLen(t);
            if (len < (c2p ? 3 : CALL + 1)) continue;
            let c = cand.get(k); if (!c) { c = {n, len, count: 0, last: null, lastEnd: -1, cost: 0}; cand.set(k, c); }
            if (c.last === f && i < c.lastEnd) continue;   // overlaps the previous occurrence
            c.count++; c.last = f; c.lastEnd = i + n; if (priceV.length) c.cost += charge(T[i]);
          }
        }
      }
      let best = null, bestSave = opts.minSave ?? 1, bestKey = null;
      for (const [k, c] of cand) {
        if (c.count < 2) continue;
        const save3 = c.count * (c.len - CALL) - defLen(c.len, 2) - c.cost;
        const save2 = c2p && c.count > thresh1B ? c.count * (c.len - 2) - defLen(c.len, 1) - (thresh1B + 1) - c.cost : -Infinity;
        const save = save2 > save3 ? save2 : save3;
        if (save > bestSave || (save === bestSave && best && c.len > best.len)) { best = c; bestSave = save; bestKey = k; }
      }
      if (!best) break;
      // replace
      const id = `h${hseq++}`;
      let body = null;
      for (const f of fns) {
        if (f.frozen) continue;
        const T = f.toks, keys = T.map((t) => (t.call !== undefined ? 'c' + t.call : t.raw)), out = [];
        for (let i = 0; i < T.length;) {
          let hit = i + best.n <= T.length;
          if (hit) { let k = ''; for (let j = 0; j < best.n; j++) { if (T[i + j].barred) { hit = false; break; } k += keys[i + j] + ' '; } hit = hit && k === bestKey; }
          if (hit) {
            if (!body) body = T.slice(i, i + best.n).map((t) => ({...t, e: [...t.e]})); else for (let j = 0; j < best.n; j++) for (let k = 0; k < priceV.length; k++) body[j].e[k] += T[i + j].e[k];
            out.push({call: id, e: T[i].e}); i += best.n;
          } else out.push(T[i++]);
        }
        f.toks = out;
      }
      fns.push({name: `H${hseq - 1}`, id: null, key: id, toks: body, frozen: false, helper: true});
    }
  }
  // ---- identifiers: static call counts, most used first ----
  const count = new Map(fns.map((f) => [f.key, 0]));
  for (const f of fns) for (const t of f.toks) if (t.call !== undefined) count.set(t.call, count.get(t.call) + 1);
  const assignIds = () => {
    const map = new Map(), taken = new Set();
    for (const f of fns) if (!f.gone && !f.helper && (fixed.has(f.name) || !(opts.renumber ?? true))) { map.set(f.key, f.id); taken.add(f.id); }
    const free = (function* () { for (let n = c2p ? 0 : 1; ; n++) if (!taken.has(n) && !(opts.reserved ?? []).some(([a, b]) => n >= a && n <= b)) yield n; })();
    const order = fns.filter((f) => !f.gone && !map.has(f.key)).sort((a, b) => count.get(b.key) - count.get(a.key) || a.name.localeCompare(b.name));
    for (const f of order) map.set(f.key, free.next().value);
    return map;
  };
  let idMap = assignIds();
  // ---- inline back the helpers that do not pay with their final identifier ----
  for (let changed = true; changed;) {
    changed = false;
    for (const hlp of fns.filter((f) => f.helper && !f.gone)) {
      const n = idMap.get(hlp.key), k = count.get(hlp.key);
      const L = encode(hlp.toks, idMap).length;
      if (k * (L - callBytes(n).length) - defLen(L, idPushLen(n)) >= 0) continue;
      for (const f of fns) { if (f.gone || !f.toks.some((t) => t.call === hlp.key)) continue; f.toks = f.toks.flatMap((t) => (t.call === hlp.key ? hlp.toks : [t])); }
      for (const t of hlp.toks) if (t.call !== undefined) count.set(t.call, count.get(t.call) + k - 1);
      hlp.gone = true; changed = true;
    }
    if (changed && c2p) idMap = assignIds();
  }
  const live = fns.filter((f) => !f.gone);
  const out = live.map((f) => ({name: f.name, id: idMap.get(f.key), body: encode(f.toks, idMap), helper: f.helper, calls: count.get(f.key)}));
  // ---- the inverse must give the input back ----
  const back = expandTable(out, new Map(table.map((f) => [f.name, f.id])));
  for (const f of table) {
    const b = back.get(f.name);
    if (!b || !Buffer.from(b).equals(Buffer.from(f.body))) throw new Error(`compactTable: ${f.name} does not expand to its baseline body`);
  }
  if (back.size !== table.length) throw new Error('compactTable: function count');
  return out;
}

// inline every helper of a compacted table and map the identifiers of the named functions to `ids` (name -> id)
export function expandTable(ctable, ids) {
  const byKey = new Map(ctable.map((f) => [idHexOf(f.id), f]));
  const inv = new Map();
  for (const f of ctable) if (!f.helper) { if (!ids.has(f.name)) throw new Error('expandTable: no baseline id for ' + f.name); inv.set(idHexOf(f.id), ids.get(f.name)); }
  const memo = new Map();
  const flat = (f, depth = 0) => {
    if (memo.has(f.name)) return memo.get(f.name);
    if (depth > 50) throw new Error('expandTable: helper recursion');
    const out = [];
    for (const t of tokens(f.body)) {
      if (t.call !== undefined) {
        const g = byKey.get(t.call); if (!g) throw new Error('expandTable: call to an undefined function');
        if (g.helper) { out.push(flat(g, depth + 1)); continue; }
        out.push(callBytes(inv.get(t.call))); continue;
      }
      out.push(Buffer.from(t.raw, 'hex'));
    }
    const b = Uint8Array.from(Buffer.concat(out)); memo.set(f.name, b); return b;
  };
  return new Map(ctable.filter((f) => !f.helper).map((f) => [f.name, flat(f)]));
}
