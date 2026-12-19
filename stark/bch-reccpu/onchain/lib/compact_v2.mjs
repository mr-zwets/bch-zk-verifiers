// CashVM (BCH-2026) Op-Aware Bytecode Compactor v2 (`compact_v2.mjs`):
//   1. Exact CashVM instruction tokenizer (never splits pushdata operands; safe ScriptNum decoding)
//   2. Fixes `compact.mjs:280` `origId < 0` sentinel bug via explicit `isOutlined` flag (supports
//      arbitrary negative original function IDs including `-1`, `-2`, `-1000`, etc.)
//   3. Hierarchical 1-byte `OP_DEFINE` ID allocator (`OP_0..OP_16`; `-1`/`OP_1NEGATE` reserved):
//        - Tier 0: Global hot kernels (`globalIds`, e.g., `0..9` from `blob1`/`CODE_CORE`, pinned)
//        - Tier 1: Per-blob local hot kernels (`localOneBytePool`, e.g., `10..16`, 7 free 1-byte IDs)
//        - Tier 2: 2-byte IDs (`17..127`, `-2..-127`)
//        - Tier 3: 3-byte IDs (`128..511`, `-128..-511`)
//      Includes 1-byte slot-displacement pricing during greedy outlining & `OP_0`-first tie-breaking.
//   4. Op-cost-aware outlining respecting BCH-2026's `800 ops/B` density law (`bchStdPatched` / BCHN v29.1.0):
//        - `mode: 'size'`    : Maximum byte reduction (for cold / proof-dominated inputs like `IN 1`)
//        - `mode: 'density'` : Rejects outlines violating `netMarginDelta = 800 * savedBytes - deltaOps >= 0`
//                              or `deltaOps / savedBytes > maxOpDeltaPerByte` (for tight op-cost inputs like
//                              `IN 2` `GKR4` and `IN 3` `BCH_RecCPU_AIR`)
//        - Automatic static call-graph + loop-depth execution weighting AND optional exact dynamic
//          profiling from `vm.debug()` (`profileFromDebugTrace` / `profileProgram`)!
//   5. 100% exact static round-trip equivalence verification (expanding all outlines & remapped IDs
//      matches original tokenized bodies & dispatch tail byte-for-byte).
import {encodeDataPush, bigIntToVmNumber} from '@bitauth/libauth';
import {OP, asm, pushPrefix} from '../../../recursive-rv32im/onchain/lib/asm.mjs';

const OP_INVOKE = OP.INVOKE;
const OP_DEFINE = OP.DEFINE;
const OP_IF = OP.IF, OP_NOTIF = OP.NOTIF, OP_ELSE = OP.ELSE, OP_ENDIF = OP.ENDIF;
const OP_BEGIN = OP.BEGIN, OP_UNTIL = OP.UNTIL;

export const BCH_OPS_PER_BYTE = 800;
export const GLOBAL_ONE_BYTE_IDS = Object.freeze([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
export const LOCAL_ONE_BYTE_POOL = Object.freeze([10, 11, 12, 13, 14, 15, 16]);

export function tokenize(buf) {
  const toks = [];
  let i = 0;
  while (i < buf.length) {
    const start = i;
    const op = buf[i++];
    let pushVal = null;
    if (op >= 1 && op <= 75) {
      pushVal = buf.subarray(i, i + op);
      i += op;
    } else if (op === 0x4c) {
      const len = buf[i++];
      pushVal = buf.subarray(i, i + len);
      i += len;
    } else if (op === 0x4d) {
      const len = buf[i] | (buf[i + 1] << 8);
      i += 2;
      pushVal = buf.subarray(i, i + len);
      i += len;
    } else if (op === 0x4e) {
      const len = (buf[i] | (buf[i + 1] << 8) | (buf[i + 2] << 16) | (buf[i + 3] << 24)) >>> 0;
      i += 4;
      pushVal = buf.subarray(i, i + len);
      i += len;
    } else if (op === 0x00) {
      pushVal = new Uint8Array(0);
    } else if (op === 0x4f) {
      pushVal = Uint8Array.of(0x81);
    } else if (op >= 0x51 && op <= 0x60) {
      pushVal = Uint8Array.of(op - 0x50);
    }
    toks.push({bytes: buf.subarray(start, i), op, pushVal});
  }
  return toks;
}

/**
 * Decode a CashVM minimally-encoded small integer ScriptNum (`<= 6` bytes).
 * Returns `null` if `b` is null or larger than 6 bytes (e.g., hash/field element push).
 */
export function vmBytesToInt(b) {
  if (!b || b.length > 6) return null;
  if (b.length === 0) return 0;
  const neg = (b[b.length - 1] & 0x80) !== 0;
  let v = 0;
  for (let i = b.length - 1; i >= 0; i--) {
    const byte = i === b.length - 1 ? (b[i] & 0x7f) : b[i];
    v = v * 256 + byte;
  }
  const out = neg ? -v : v;
  return out === 0 ? 0 : out; // normalize -0 -> 0
}

export function idPushBytes(id) {
  return Uint8Array.from(encodeDataPush(bigIntToVmNumber(BigInt(id))));
}

/** Stack byte-length pushed by `push(id)` (`0` for OP_0, `1` for ±1..±127, `2` for ±128..±32767). */
export function idValBytes(id) {
  return bigIntToVmNumber(BigInt(id)).length;
}

export function parseProgramDefs(buf) {
  const toks = tokenize(buf);
  const defs = [];
  let i = 0;
  while (i + 2 < toks.length && toks[i].pushVal !== null && toks[i + 1].pushVal !== null && toks[i + 2].op === OP_DEFINE) {
    const id = vmBytesToInt(toks[i + 1].pushVal);
    if (id === null) break;
    defs.push({id, body: tokenize(toks[i].pushVal)});
    i += 3;
  }
  const tail = toks.slice(i);
  return {defs, tail};
}

const tokKey = (t) => Buffer.from(t.bytes).toString('hex');

function concatToks(toks) {
  let n = 0;
  for (const t of toks) n += t.bytes.length;
  const out = new Uint8Array(n);
  let p = 0;
  for (const t of toks) { out.set(t.bytes, p); p += t.bytes.length; }
  return out;
}

function isSafeOutlineSlice(toks, start, len) {
  if (len < 1) return false;
  if (toks[start].op === OP_INVOKE || toks[start].op === OP_DEFINE) return false;
  if (start + len < toks.length && toks[start + len].op === OP_INVOKE) return false;
  if (start + len < toks.length && toks[start + len].op === OP_DEFINE) return false;
  let ifDepth = 0, loopDepth = 0;
  for (let k = 0; k < len; k++) {
    const op = toks[start + k].op;
    if (op === OP_DEFINE) return false;
    if (op === OP_IF || op === OP_NOTIF) ifDepth++;
    else if (op === OP_ELSE) { if (ifDepth <= 0) return false; }
    else if (op === OP_ENDIF) { if (ifDepth <= 0) return false; ifDepth--; }
    else if (op === OP_BEGIN) loopDepth++;
    else if (op === OP_UNTIL) { if (loopDepth <= 0) return false; loopDepth--; }
  }
  return ifDepth === 0 && loopDepth === 0;
}

function computeLoopDepths(toks) {
  const ld = new Int32Array(toks.length);
  let d = 0;
  for (let i = 0; i < toks.length; i++) {
    if (toks[i].op === OP_UNTIL && d > 0) d--;
    ld[i] = d;
    if (toks[i].op === OP_BEGIN) d++;
  }
  return ld;
}

/**
 * Rewrite `OP_DEFINE` and `OP_INVOKE` function IDs in a serialized CashVM program buffer
 * according to `idMap` (`Map<oldId, newId>` or plain object `{[oldId]: newId}`).
 * Useful for relocating `blob1` (`CODE_CORE`) hot kernels into `globalIds = 0..9`
 * and updating all caller blobs to match.
 */
export function remapExternalCalls(buf, idMap) {
  const map = idMap instanceof Map
    ? idMap
    : new Map(Object.entries(idMap).map(([k, v]) => [Number(k), Number(v)]));
  const {defs, tail} = parseProgramDefs(buf);

  const rewrite = (toks) => {
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      if (i + 1 < toks.length && toks[i].pushVal !== null && (toks[i + 1].op === OP_INVOKE || toks[i + 1].op === OP_DEFINE)) {
        const oldId = vmBytesToInt(toks[i].pushVal);
        if (oldId !== null && map.has(oldId)) {
          out.push(tokenize(idPushBytes(map.get(oldId)))[0], toks[i + 1]);
          i++;
          continue;
        }
      }
      out.push(toks[i]);
    }
    return out;
  };

  const parts = [];
  for (const d of defs) {
    const newId = map.has(d.id) ? map.get(d.id) : d.id;
    parts.push(asm(concatToks(rewrite(d.body)), newId, 'DEFINE'));
  }
  parts.push(concatToks(rewrite(tail)));
  return Uint8Array.from(parts.flatMap((p) => [...p]));
}

/**
 * Extract exact dynamic per-function and per-instruction execution counts from a `libauth`
 * `vm.debug(program)` state trace!
 *
 * Returns:
 *   - `fnInvokeCounts`: `Map<fnId, number>` — dynamic invocation count for every `OP_INVOKE`d ID
 *   - `fnInstrCounts`: `Map<fnId, Map<ip, number>>` — dynamic execution count of every executed
 *     instruction index `ip` inside each `fnId` (excluding untaken `IF`/`ELSE` branches!)
 *   - `totalOps`: final `operationCost` from the trace
 */
export function profileFromDebugTrace(debugStates) {
  const fnInvokeCounts = new Map();
  const fnInstrCounts = new Map();
  const callStack = [];

  const invokeDepth = (st) => {
    const cs = st?.controlStack;
    if (!cs) return 0;
    let n = 0;
    for (let k = 0; k < cs.length; k++) {
      if (typeof cs[k] === 'object' && cs[k] !== null) n++;
    }
    return n;
  };

  // True iff no `false` IF-branch flag sits above the top OP_INVOKE frame on controlStack.
  const isExecuting = (st) => {
    const cs = st?.controlStack;
    if (!cs) return true;
    for (let k = cs.length - 1; k >= 0; k--) {
      const f = cs[k];
      if (typeof f === 'object' && f !== null) break;
      if (f === false) return false;
    }
    return true;
  };

  for (let i = 0; i < debugStates.length; i++) {
    const st = debugStates[i];
    const depth = invokeDepth(st);
    while (callStack.length > depth) callStack.pop();

    const instrs = st.instructions;
    if (!instrs || st.ip >= instrs.length) continue;

    const executing = isExecuting(st);
    const op = instrs[st.ip].opcode;

    if (executing && callStack.length > 0) {
      const curFn = callStack[callStack.length - 1];
      let ipMap = fnInstrCounts.get(curFn);
      if (!ipMap) {
        ipMap = new Map();
        fnInstrCounts.set(curFn, ipMap);
      }
      ipMap.set(st.ip, (ipMap.get(st.ip) ?? 0) + 1);
    }

    if (executing && op === OP_INVOKE && st.stack.length > 0) {
      const calleeId = vmBytesToInt(st.stack[st.stack.length - 1]);
      if (calleeId !== null) {
        fnInvokeCounts.set(calleeId, (fnInvokeCounts.get(calleeId) ?? 0) + 1);
        const nextSt = debugStates[i + 1];
        if (nextSt && invokeDepth(nextSt) === depth + 1) {
          callStack.push(calleeId);
        }
      }
    }
  }

  const last = debugStates[debugStates.length - 1];
  return {
    fnInvokeCounts,
    fnInstrCounts,
    totalOps: last?.metrics?.operationCost ?? 0,
  };
}

/**
 * Convenience wrapper: runs `vm.debug(program)` and returns a dynamic execution profile
 * ready to pass into `compactProgramV2(rawBuf, { mode: 'density', profile })`.
 */
export function profileProgram(vm, program) {
  return profileFromDebugTrace(vm.debug(program));
}

/**
 * Build prioritized ID pools enforcing the hierarchical 1-byte tier model:
 *   - Tier 1 (`1 B` push): free IDs in `localOneBytePool` (`OP_0` first if free, saving 1 op/call!)
 *   - Tier 2 (`2 B` push): `17..127`, then `-2..-127`
 *   - Tier 3 (`3 B` push): `128..511`, then `-128..-511`
 * Never allocates any ID in `allPinned` (or `-1` when `reserveNegOne` is true).
 */
function buildTieredIdPools(allPinned, localOneBytePool, reserveNegOne) {
  const blocked = new Set(allPinned);
  if (reserveNegOne) blocked.add(-1);

  const oneByte = [];
  if (localOneBytePool !== null && localOneBytePool !== undefined) {
    const seen = new Set();
    for (const x of localOneBytePool) {
      if (!Number.isInteger(x) || x < 0 || x > 16) {
        throw new Error(`compactProgramV2: localOneBytePool entry ${x} must be an integer in 0..16`);
      }
      if (!blocked.has(x) && !seen.has(x)) {
        seen.add(x);
        oneByte.push(x);
      }
    }
  } else {
    for (let x = 0; x <= 16; x++) {
      if (!blocked.has(x)) oneByte.push(x);
    }
  }
  // Put `0` first if free (`idValBytes(0) === 0` -> 200 ops/call vs 201 ops/call for 1..16), else ascending.
  oneByte.sort((a, b) => (a === 0 ? -1 : b === 0 ? 1 : a - b));

  const twoByte = [];
  for (let x = 17; x <= 127; x++) if (!blocked.has(x)) twoByte.push(x);
  for (let x = -2; x >= -127; x--) if (!blocked.has(x)) twoByte.push(x);

  const threeByte = [];
  for (let x = 128; x <= 511; x++) if (!blocked.has(x)) threeByte.push(x);
  for (let x = -128; x >= -511; x--) if (!blocked.has(x)) threeByte.push(x);

  return {
    oneByte,
    twoByte,
    threeByte,
    all: [...oneByte, ...twoByte, ...threeByte],
  };
}

/**
 * Detect external `OP_INVOKE` targets (not defined in `defs`) and runtime `OP_DEFINE` targets
 * inside function bodies / dispatch tail so the compactor never collides with them.
 */
function detectImplicitPinnedIds(defs, tail) {
  const localIds = new Set(defs.map((d) => d.id));
  const implicit = new Set();
  const scan = (toks) => {
    for (let i = 0; i + 1 < toks.length; i++) {
      if (toks[i].pushVal !== null) {
        const op = toks[i + 1].op;
        if (op === OP_DEFINE) {
          const id = vmBytesToInt(toks[i].pushVal);
          if (id !== null) implicit.add(id);
        } else if (op === OP_INVOKE) {
          const id = vmBytesToInt(toks[i].pushVal);
          if (id !== null && !localIds.has(id)) implicit.add(id);
        }
      }
    }
  };
  for (const d of defs) scan(d.body);
  scan(tail);
  return implicit;
}

/**
 * Compute per-token execution counts for every original def:
 *   - Uses exact `profile.fnInstrCounts` / `profile.fnInvokeCounts` if provided,
 *   - Otherwise propagates static call-graph weights across `defs` & `tail` with `loopWeight^ld`.
 */
function initExecCounts(defs, tail, {profile, fnWeights, hotSet, hotWeight, loopWeight}) {
  const byId = new Map(defs.map((d) => [d.id, d]));
  const explicitW = fnWeights instanceof Map
    ? fnWeights
    : new Map(Object.entries(fnWeights || {}).map(([k, v]) => [Number(k), Number(v)]));

  // Static call-graph weight propagation (bounded fixed-point to guard against recursive cycles)
  const baseWeight = new Map();
  for (const d of defs) {
    if (profile?.fnInvokeCounts?.has(d.origId)) {
      baseWeight.set(d.id, profile.fnInvokeCounts.get(d.origId));
    } else if (explicitW.has(d.origId)) {
      baseWeight.set(d.id, explicitW.get(d.origId));
    } else if (hotSet.has(d.origId)) {
      baseWeight.set(d.id, hotWeight);
    } else {
      baseWeight.set(d.id, 1);
    }
  }

  // Only propagate statically when no dynamic profile covers the functions.
  if (!profile?.fnInvokeCounts) {
    const incoming = new Map(defs.map((d) => [d.id, []]));
    for (const d of defs) {
      const ld = computeLoopDepths(d.body);
      for (let i = 0; i + 1 < d.body.length; i++) {
        if (d.body[i].pushVal !== null && d.body[i + 1].op === OP_INVOKE) {
          const callee = vmBytesToInt(d.body[i].pushVal);
          if (callee !== null && byId.has(callee) && callee !== d.id) {
            incoming.get(callee).push({caller: d.id, mult: Math.pow(loopWeight, ld[i])});
          }
        }
      }
    }
    const tailLd = computeLoopDepths(tail);
    for (let i = 0; i + 1 < tail.length; i++) {
      if (tail[i].pushVal !== null && tail[i + 1].op === OP_INVOKE) {
        const callee = vmBytesToInt(tail[i].pushVal);
        if (callee !== null && byId.has(callee)) {
          incoming.get(callee).push({caller: null, mult: Math.pow(loopWeight, tailLd[i])});
        }
      }
    }

    const MAX_STATIC_W = 1e6;
    const maxIters = Math.min(defs.length + 2, 16);
    for (let iter = 0; iter < maxIters; iter++) {
      let changed = false;
      for (const d of defs) {
        if (explicitW.has(d.origId)) continue;
        const edges = incoming.get(d.id);
        if (edges.length === 0) continue;
        let sum = 0;
        for (const e of edges) {
          const cw = e.caller === null ? 1 : (baseWeight.get(e.caller) ?? 1);
          sum += cw * e.mult;
        }
        const nextW = Math.min(MAX_STATIC_W, Math.max(baseWeight.get(d.id), sum));
        if (nextW > baseWeight.get(d.id) + 1e-9) {
          baseWeight.set(d.id, nextW);
          changed = true;
        }
      }
      if (!changed) break;
    }
  }

  for (const d of defs) {
    const n = d.body.length;
    const arr = new Float64Array(n);
    const ipMap = profile?.fnInstrCounts?.get(d.origId);
    if (ipMap) {
      for (let i = 0; i < n; i++) arr[i] = ipMap.get(i) ?? 0;
    } else {
      const ld = computeLoopDepths(d.body);
      const w = baseWeight.get(d.id) ?? 1;
      for (let i = 0; i < n; i++) arr[i] = w * Math.pow(loopWeight, ld[i]);
    }
    d.execCounts = arr;
  }
}

function assignOptimalIds(defs, tail, allPinned, pools) {
  const staticCounts = new Map();
  const dynCounts = new Map();
  for (const d of defs) {
    staticCounts.set(d.id, 0);
    dynCounts.set(d.id, 0);
  }
  const scan = (toks, execCounts = null) => {
    for (let i = 0; i + 1 < toks.length; i++) {
      if (toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
        const id = vmBytesToInt(toks[i].pushVal);
        if (id !== null && staticCounts.has(id)) {
          staticCounts.set(id, staticCounts.get(id) + 1);
          dynCounts.set(id, dynCounts.get(id) + (execCounts ? execCounts[i] : 1));
        }
      }
    }
  };
  for (const d of defs) scan(d.body, d.execCounts);
  scan(tail, null);

  const remap = new Map();
  for (const id of allPinned) remap.set(id, id);

  const movable = defs.filter((d) => !allPinned.has(d.id));
  movable.sort((a, b) => {
    const scDiff = (staticCounts.get(b.id) ?? 0) - (staticCounts.get(a.id) ?? 0);
    if (scDiff !== 0) return scDiff;
    const dcDiff = (dynCounts.get(b.id) ?? 0) - (dynCounts.get(a.id) ?? 0);
    if (dcDiff !== 0) return dcDiff;
    return (a.isOutlined ? 1 : 0) - (b.isOutlined ? 1 : 0) || (a.origId ?? a.outlineIdx) - (b.origId ?? b.outlineIdx);
  });

  if (movable.length > pools.all.length) {
    throw new Error(`compactProgramV2: need ${movable.length} IDs, only ${pools.all.length} available in pools`);
  }
  const oneByteSet = new Set(pools.oneByte);
  const oneByteAssigned = [];
  let pi = 0;
  for (const d of movable) {
    const newId = pools.all[pi++];
    remap.set(d.id, newId);
    if (oneByteSet.has(newId)) {
      oneByteAssigned.push({
        id: newId,
        origId: d.origId,
        isOutlined: d.isOutlined,
        staticCalls: staticCounts.get(d.id) ?? 0,
        dynCalls: Math.round(dynCounts.get(d.id) ?? 0),
      });
    }
  }

  const rewrite = (toks) => {
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      if (i + 1 < toks.length && toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
        const oldId = vmBytesToInt(toks[i].pushVal);
        if (oldId !== null && remap.has(oldId)) {
          out.push(tokenize(idPushBytes(remap.get(oldId)))[0], toks[i + 1]);
          i++;
          continue;
        }
      }
      out.push(toks[i]);
    }
    return out;
  };

  return {
    defs: defs.map((d) => ({
      ...d,
      id: remap.get(d.id),
      body: rewrite(d.body),
    })),
    tail: rewrite(tail),
    remap,
    staticCounts,
    oneByteAssigned,
  };
}

/**
 * Compact a CashVM (BCH-2026) `OP_DEFINE` program buffer.
 *
 * Modes:
 *   - `mode: 'size'` (default unless `opAware: true`): maximizes byte reduction
 *   - `mode: 'density'` (or `opAware: true`): op-cost-aware outlining respecting BCH-2026's
 *     `800 ops/B` budget law (`netMarginDelta = 800 * savedBytes - deltaOps >= minNetMargin`
 *     and `deltaOps / savedBytes <= maxOpDeltaPerByte`).
 */
export function compactProgramV2(rawBuf, opts = {}) {
  const {
    pinnedIds = new Set(),
    globalIds = new Set(),
    localOneBytePool = null,
    reserveNegOne = true,
    hotOrigIds = new Set(),
    hotFnIds = new Set(),
    frozenOrigIds = new Set(),
    fnWeights = null,
    profile = null,
    opAware = false,
    mode = opAware ? 'density' : 'size',
    maxOpDeltaPerByte = opts.maxOpsPerByte ?? (mode === 'density' ? BCH_OPS_PER_BYTE : Infinity),
    minNetMargin = 0,
    maxTotalOpDelta = Infinity,
    loopWeight = 16,
    hotWeight = 16,
    loaderOpFactor = 2,
    maxOutlines = 180,
    minSave = 6,
    hotMinBytes = 12,
    hotMinTokens = 5,
    maxLen = 40,
    skipLoops = true,
    verifyEquiv = true,
  } = opts;

  if (mode !== 'size' && mode !== 'density') {
    throw new Error(`compactProgramV2: unknown mode '${mode}' (expected 'size' or 'density')`);
  }

  let {defs: rawDefs, tail} = parseProgramDefs(rawBuf);

  // Clone caller sets so we never mutate inputs!
  const hotSet = new Set([...hotOrigIds, ...hotFnIds]);
  const frozenSet = new Set(frozenOrigIds);
  const implicitPinned = detectImplicitPinnedIds(rawDefs, tail);
  const allPinned = new Set([...pinnedIds, ...globalIds, ...implicitPinned]);
  if (reserveNegOne) allPinned.add(-1);

  const pools = buildTieredIdPools(allPinned, localOneBytePool, reserveNegOne);
  const oneBytePoolSet = new Set(pools.oneByte);

  let defs = rawDefs.map((d) => ({
    id: d.id,
    origId: d.id,
    isOutlined: false,
    outlineIdx: -1,
    frozen: frozenSet.has(d.id),
    hot: hotSet.has(d.id),
    body: d.body,
    execCounts: null,
  }));

  initExecCounts(defs, tail, {profile, fnWeights, hotSet, hotWeight, loopWeight});

  // Pass 1: Assign optimal tiered IDs before outlining.
  ({defs, tail} = assignOptimalIds(defs, tail, allPinned, pools));

  const allocNextId = () => {
    const used = new Set([...allPinned, ...defs.map((d) => d.id)]);
    for (const x of pools.all) if (!used.has(x)) return x;
    return null;
  };

  // Compute current 1-byte pool occupancy so candidate pricing accurately reflects 1-byte promotion!
  const computeOneByteState = () => {
    if (pools.oneByte.length === 0) return {hasFree: false, minCalls: Infinity, freeId: null};
    const usedIds = new Set(defs.map((d) => d.id));
    for (const x of pools.oneByte) {
      if (!usedIds.has(x)) return {hasFree: true, minCalls: 0, freeId: x};
    }
    const sc = new Map();
    for (const d of defs) if (oneBytePoolSet.has(d.id) && !allPinned.has(d.id)) sc.set(d.id, 0);
    const scan = (toks) => {
      for (let i = 0; i + 1 < toks.length; i++) {
        if (toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
          const id = vmBytesToInt(toks[i].pushVal);
          if (id !== null && sc.has(id)) sc.set(id, sc.get(id) + 1);
        }
      }
    };
    for (const d of defs) scan(d.body);
    scan(tail);
    let minCalls = Infinity;
    for (const c of sc.values()) if (c < minCalls) minCalls = c;
    return {hasFree: false, minCalls, freeId: null};
  };

  const outlines = [];
  let cumulativeOpDelta = 0;
  const densityCap = mode === 'density' ? Math.min(BCH_OPS_PER_BYTE, maxOpDeltaPerByte) : Infinity;

  for (let round = 0; round < maxOutlines; round++) {
    const nextId = allocNextId();
    if (nextId === null) break;

    const candMap = new Map();

    for (const d of defs) {
      if (d.frozen) continue;
      const toks = d.body;
      const isHot = d.hot;
      const keys = toks.map(tokKey);
      const ld = skipLoops ? computeLoopDepths(toks) : null;
      const ec = d.execCounts;
      const lastEnd = new Map();
      for (let start = 0; start < toks.length; start++) {
        if (ld && ld[start] > 0) continue;
        let key = '';
        let seqBytes = 0;
        for (let len = 1; len <= maxLen && start + len <= toks.length; len++) {
          if (ld && ld[start + len - 1] > 0) break;
          key = len === 1 ? keys[start] : key + '|' + keys[start + len - 1];
          seqBytes += toks[start + len - 1].bytes.length;
          if (seqBytes < 4) continue;
          if (mode === 'size' && isHot && (seqBytes < hotMinBytes || len < hotMinTokens)) continue;
          if (!isSafeOutlineSlice(toks, start, len)) continue;
          const prevEnd = lastEnd.get(key) ?? -1;
          if (start < prevEnd) continue;
          lastEnd.set(key, start + len);
          let entry = candMap.get(key);
          if (!entry) {
            entry = {
              toks: toks.slice(start, start + len),
              bytes: seqBytes,
              count: 0,
              dynCalls: 0,
              hotHits: 0,
            };
            candMap.set(key, entry);
          }
          entry.count++;
          entry.dynCalls += ec ? ec[start] : 1;
          if (isHot) entry.hotHits++;
        }
      }
    }

    const oneByteState = computeOneByteState();
    const fallbackCallLen = idPushBytes(nextId).length + 1;
    const fallbackValBytes = idValBytes(nextId);

    let best = null;
    let bestScore = -Infinity;
    let bestMeta = null;

    for (const entry of candMap.values()) {
      if (entry.count < 2) continue;
      if (entry.toks.length === 2 && entry.toks[0].pushVal !== null && entry.toks[1].op === OP_INVOKE) continue;

      // Price call-site & define length accurately including 1-byte pool promotion / displacement!
      let callLen = fallbackCallLen;
      let valBytes = fallbackValBytes;
      let displacementCost = 0;
      if (oneByteState.hasFree) {
        callLen = 2;
        valBytes = idValBytes(oneByteState.freeId);
      } else if (entry.count > oneByteState.minCalls && fallbackCallLen > 2) {
        callLen = 2;
        valBytes = 1;
        displacementCost = oneByteState.minCalls + 1; // displaced 1-byte fn grows +1 B at each call + DEFINE
      }

      const defLen = pushPrefix(entry.bytes).length + entry.bytes + callLen;
      const savedBytes = entry.count * (entry.bytes - callLen) - defLen - displacementCost;
      if (savedBytes < minSave) continue;

      // Exact BCH-2026 (`bchStdPatched` / BCHN v29.1.0) runtime op-cost delta:
      //   OP_DEFINE: 300 + 2*bodyLen + idValBytes
      //   OP_INVOKE: dynCalls * (200 + idValBytes)
      //   Outer blob load savings: -loaderOpFactor * savedBytes
      const defOps = 300 + 2 * entry.bytes + valBytes;
      const callOps = entry.dynCalls * (200 + valBytes);
      const deltaOps = Math.max(0, defOps + callOps - loaderOpFactor * savedBytes);
      const opsPerByte = deltaOps / savedBytes;
      const netMarginDelta = BCH_OPS_PER_BYTE * savedBytes - deltaOps;

      if (mode === 'density') {
        if (netMarginDelta < minNetMargin) continue;
        if (opsPerByte > densityCap) continue;
        if (cumulativeOpDelta + deltaOps > maxTotalOpDelta) continue;
      } else if (maxOpDeltaPerByte < Infinity && opsPerByte > maxOpDeltaPerByte) {
        continue;
      }

      const score = mode === 'density'
        ? (densityCap * savedBytes - deltaOps)
        : (savedBytes * 1e6 - deltaOps);

      if (score > bestScore) {
        bestScore = score;
        best = entry;
        bestMeta = {savedBytes, deltaOps, opsPerByte, netMarginDelta, dynCalls: entry.dynCalls};
      }
    }

    if (!best) break;

    const newId = nextId;
    const callToks = tokenize(asm(newId, 'INVOKE'));
    const targetKeys = best.toks.map(tokKey);
    const tLen = targetKeys.length;
    const helperExecCounts = new Float64Array(tLen);

    for (const d of defs) {
      if (d.frozen) continue;
      if (mode === 'size' && d.hot && (best.bytes < hotMinBytes || tLen < hotMinTokens)) continue;
      const toks = d.body;
      const keys = toks.map(tokKey);
      const ld = skipLoops ? computeLoopDepths(toks) : null;
      const ec = d.execCounts;
      const out = [];
      const outEc = [];
      let i = 0;
      while (i < toks.length) {
        let match = i + tLen <= toks.length && (!ld || ld[i] === 0) && isSafeOutlineSlice(toks, i, tLen);
        if (match && ld) {
          for (let k = 0; k < tLen; k++) if (ld[i + k] > 0) { match = false; break; }
        }
        if (match) {
          for (let k = 0; k < tLen; k++) {
            if (keys[i + k] !== targetKeys[k]) { match = false; break; }
          }
        }
        if (match) {
          const siteExec = ec ? ec[i] : 1;
          for (let k = 0; k < tLen; k++) helperExecCounts[k] += ec ? ec[i + k] : 1;
          out.push(...callToks);
          outEc.push(siteExec, siteExec);
          i += tLen;
        } else {
          out.push(toks[i]);
          outEc.push(ec ? ec[i] : 1);
          i++;
        }
      }
      d.body = out;
      d.execCounts = Float64Array.from(outEc);
    }

    cumulativeOpDelta += bestMeta.deltaOps;
    outlines.push({
      round,
      tempId: newId,
      bodyBytes: best.bytes,
      staticCalls: best.count,
      dynCalls: Math.round(bestMeta.dynCalls),
      estSavedBytes: bestMeta.savedBytes,
      estDeltaOps: Math.round(bestMeta.deltaOps),
      estOpsPerByte: Number(bestMeta.opsPerByte.toFixed(1)),
      estNetMarginDelta: Math.round(bestMeta.netMarginDelta),
    });

    defs.unshift({
      id: newId,
      origId: null, // explicit null — NEVER overload negative integer sentinel!
      isOutlined: true,
      outlineIdx: round,
      frozen: best.hotHits > 0,
      hot: best.hotHits > 0,
      body: best.toks,
      execCounts: helperExecCounts,
    });
  }

  // Pass 2: Final globally-optimal hierarchical ID assignment across all original + outlined defs.
  const finalAssign = assignOptimalIds(defs, tail, allPinned, pools);
  defs = finalAssign.defs;
  tail = finalAssign.tail;

  // Build final origId -> newId map (covers negative origIds cleanly!).
  const idRemap = new Map();
  for (const d of defs) {
    if (!d.isOutlined) idRemap.set(d.origId, d.id);
  }

  // 100% exact static round-trip equivalence verification (explicit `isOutlined` partition — fixes origId < 0 bug!).
  if (verifyEquiv) {
    const rawParsed = parseProgramDefs(rawBuf);
    const origToNew = new Map();
    const outlinedMap = new Map();
    const finalOrigByOrigId = new Map();
    for (const d of defs) {
      if (d.isOutlined) {
        outlinedMap.set(d.id, d.body);
      } else {
        origToNew.set(d.origId, d.id);
        finalOrigByOrigId.set(d.origId, d.body);
      }
    }
    const expandToks = (toks, depth = 0) => {
      if (depth > 64) throw new Error('compactProgramV2: cycle in outlined helpers');
      const out = [];
      for (let i = 0; i < toks.length; i++) {
        if (i + 1 < toks.length && toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
          const id = vmBytesToInt(toks[i].pushVal);
          if (id !== null && outlinedMap.has(id)) {
            out.push(...expandToks(outlinedMap.get(id), depth + 1));
            i++;
            continue;
          }
        }
        out.push(toks[i]);
      }
      return out;
    };
    const remapRaw = (toks) => {
      const out = [];
      for (let i = 0; i < toks.length; i++) {
        if (i + 1 < toks.length && toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
          const oldId = vmBytesToInt(toks[i].pushVal);
          if (oldId !== null && origToNew.has(oldId)) {
            out.push(tokenize(idPushBytes(origToNew.get(oldId)))[0], toks[i + 1]);
            i++;
            continue;
          }
        }
        out.push(toks[i]);
      }
      return out;
    };
    for (const rd of rawParsed.defs) {
      if (!finalOrigByOrigId.has(rd.id)) {
        throw new Error(`compactProgramV2 equivalence check FAILED: missing origId=${rd.id}`);
      }
      const expected = Buffer.from(concatToks(remapRaw(rd.body)));
      const actual = Buffer.from(concatToks(expandToks(finalOrigByOrigId.get(rd.id))));
      if (!expected.equals(actual)) {
        throw new Error(`compactProgramV2 equivalence check FAILED on origId=${rd.id} (exp=${expected.length} B, got=${actual.length} B)`);
      }
    }
    const expTail = Buffer.from(concatToks(remapRaw(rawParsed.tail)));
    const actTail = Buffer.from(concatToks(expandToks(tail)));
    if (!expTail.equals(actTail)) {
      throw new Error('compactProgramV2 equivalence check FAILED on dispatch tail');
    }
  }

  const parts = [];
  for (const d of defs) {
    parts.push(asm(concatToks(d.body), d.id, 'DEFINE'));
  }
  parts.push(concatToks(tail));
  const outBuf = Uint8Array.from(parts.flatMap((p) => [...p]));
  const savedBytes = rawBuf.length - outBuf.length;

  return {
    bytecode: outBuf,
    rawBytes: rawBuf.length,
    compactedBytes: outBuf.length,
    savedBytes,
    defCount: defs.length,
    outlinesAdded: outlines.length,
    mode,
    estDeltaOps: Math.round(cumulativeOpDelta),
    estNetMarginDelta: Math.round(BCH_OPS_PER_BYTE * savedBytes - cumulativeOpDelta),
    idRemap,
    oneByteAssigned: finalAssign.oneByteAssigned,
    outlines,
  };
}

// Drop-in alias for callers migrating from `compact.mjs`
export const compactProgram = compactProgramV2;
