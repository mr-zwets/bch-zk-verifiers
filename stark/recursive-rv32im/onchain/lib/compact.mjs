// CashVM (BCH 2026) bytecode compactor:
//   1. Exact CashVM instruction tokenizer (never splits pushdata operands)
//   2. Frequency-optimal 1-byte ID assignment (OP_0..OP_16; OP_1NEGATE reserved for outer R)
//   3. Balanced-control-flow greedy OP_DEFINE outliner with 2-pass call-site pricing
//      + exact static round-trip equivalence verification!
import {encodeDataPush, bigIntToVmNumber} from '@bitauth/libauth';
import {OP, asm, pushPrefix} from './asm.mjs';

const OP_INVOKE = OP.INVOKE;
const OP_DEFINE = OP.DEFINE;
const OP_IF = OP.IF, OP_NOTIF = OP.NOTIF, OP_ELSE = OP.ELSE, OP_ENDIF = OP.ENDIF;
const OP_BEGIN = OP.BEGIN, OP_UNTIL = OP.UNTIL;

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

export function parseProgramDefs(buf) {
  const toks = tokenize(buf);
  const defs = [];
  let i = 0;
  while (i + 2 < toks.length && toks[i].pushVal !== null && toks[i + 1].pushVal !== null && toks[i + 2].op === OP_DEFINE) {
    const id = vmBytesToInt(toks[i + 1].pushVal);
    defs.push({id, body: tokenize(toks[i].pushVal)});
    i += 3;
  }
  const tail = toks.slice(i);
  return {defs, tail};
}

function vmBytesToInt(b) {
  if (b.length === 0) return 0;
  const neg = (b[b.length - 1] & 0x80) !== 0;
  let v = 0;
  for (let i = b.length - 1; i >= 0; i--) {
    const byte = i === b.length - 1 ? (b[i] & 0x7f) : b[i];
    v = v * 256 + byte;
  }
  return neg ? -v : v;
}

const tokKey = (t) => Buffer.from(t.bytes).toString('hex');
const idPushBytes = (id) => Uint8Array.from(encodeDataPush(bigIntToVmNumber(BigInt(id))));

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

function concatToks(toks) {
  let n = 0;
  for (const t of toks) n += t.bytes.length;
  const out = new Uint8Array(n);
  let p = 0;
  for (const t of toks) { out.set(t.bytes, p); p += t.bytes.length; }
  return out;
}

function assignOptimalIds(defs, tail, pinnedIds) {
  const counts = new Map();
  for (const d of defs) counts.set(d.id, 0);
  const scan = (toks) => {
    for (let i = 0; i + 1 < toks.length; i++) {
      if (toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
        const id = vmBytesToInt(toks[i].pushVal);
        if (counts.has(id)) counts.set(id, counts.get(id) + 1);
      }
    }
  };
  for (const d of defs) scan(d.body);
  scan(tail);

  const used = new Set(pinnedIds);
  const remap = new Map();
  for (const id of pinnedIds) remap.set(id, id);

  const pool = [];
  for (let x = 0; x <= 16; x++) if (!used.has(x)) pool.push(x);
  for (let x = 17; x <= 127; x++) if (!used.has(x)) pool.push(x);
  for (let x = -2; x >= -127; x--) if (!used.has(x)) pool.push(x);
  for (let x = 128; x <= 511; x++) if (!used.has(x)) pool.push(x);

  const movable = defs.filter((d) => !used.has(d.id));
  movable.sort((a, b) => (counts.get(b.id) ?? 0) - (counts.get(a.id) ?? 0));
  let pi = 0;
  for (const d of movable) {
    remap.set(d.id, pool[pi++]);
  }

  const rewrite = (toks) => {
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      if (i + 1 < toks.length && toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
        const oldId = vmBytesToInt(toks[i].pushVal);
        if (remap.has(oldId)) {
          const newPush = idPushBytes(remap.get(oldId));
          out.push(tokenize(newPush)[0], toks[i + 1]);
          i++;
          continue;
        }
      }
      out.push(toks[i]);
    }
    return out;
  };

  return {
    defs: defs.map((d) => ({id: remap.get(d.id), origId: d.origId ?? d.id, body: rewrite(d.body)})),
    tail: rewrite(tail),
    remap,
  };
}

export function compactProgram(rawBuf, {pinnedIds = new Set(), hotOrigIds = new Set(), frozenOrigIds = new Set(), maxOutlines = 40, minSave = 10, hotMinBytes = 12, hotMinTokens = 5, maxLen = 40, skipLoops = true, verifyEquiv = true} = {}) {
  let {defs, tail} = parseProgramDefs(rawBuf);
  for (const d of defs) d.origId = d.id;

  ({defs, tail} = assignOptimalIds(defs, tail, pinnedIds));

  const allocId = () => {
    const used = new Set([...pinnedIds, ...defs.map((d) => d.id), -1]);
    for (let x = 0; x <= 127; x++) if (!used.has(x)) return x;
    for (let x = -2; x >= -127; x--) if (!used.has(x)) return x;
    for (let x = 128; x <= 511; x++) if (!used.has(x)) return x;
    return null;
  };

  const computeLoopDepths = (toks) => {
    const ld = new Int32Array(toks.length);
    let d = 0;
    for (let i = 0; i < toks.length; i++) {
      if (toks[i].op === OP_UNTIL && d > 0) d--;
      ld[i] = d;
      if (toks[i].op === OP_BEGIN) d++;
    }
    return ld;
  };

  const outlinedBodies = new Map();

  for (let round = 0; round < maxOutlines; round++) {
    const candMap = new Map();

    for (const d of defs) {
      if (frozenOrigIds.has(d.origId)) continue;
      const toks = d.body;
      const isHot = hotOrigIds.has(d.origId);
      const keys = toks.map(tokKey);
      const ld = skipLoops ? computeLoopDepths(toks) : null;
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
          if (isHot && (seqBytes < hotMinBytes || len < hotMinTokens)) continue;
          if (!isSafeOutlineSlice(toks, start, len)) continue;
          const prevEnd = lastEnd.get(key) ?? -1;
          if (start < prevEnd) continue;
          lastEnd.set(key, start + len);
          let entry = candMap.get(key);
          if (!entry) {
            entry = {toks: toks.slice(start, start + len), bytes: seqBytes, count: 0, hotHits: 0};
            candMap.set(key, entry);
          }
          entry.count++;
          if (isHot) entry.hotHits++;
        }
      }
    }

    const nextId = allocId();
    if (nextId === null) break;
    const nextCallLen = idPushBytes(nextId).length + 1;
    let best = null, bestSave = minSave - 1;
    for (const entry of candMap.values()) {
      if (entry.count < 2) continue;
      if (entry.toks.length === 2 && entry.toks[0].pushVal !== null && entry.toks[1].op === OP_INVOKE) continue;
      const callLen = nextCallLen;
      const defLen = pushPrefix(entry.bytes).length + entry.bytes + callLen;
      const save = entry.count * (entry.bytes - callLen) - defLen;
      if (save > bestSave) {
        bestSave = save;
        best = entry;
      }
    }
    if (!best) break;

    const newId = nextId;
    const callToks = tokenize(asm(newId, 'INVOKE'));
    const targetKeys = best.toks.map(tokKey);
    const tLen = targetKeys.length;
    outlinedBodies.set(newId, best.toks);

    for (const d of defs) {
      if (frozenOrigIds.has(d.origId)) continue;
      if (hotOrigIds.has(d.origId) && (best.bytes < hotMinBytes || tLen < hotMinTokens)) continue;
      const toks = d.body;
      const keys = toks.map(tokKey);
      const ld = skipLoops ? computeLoopDepths(toks) : null;
      const out = [];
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
          out.push(...callToks);
          i += tLen;
        } else {
          out.push(toks[i++]);
        }
      }
      d.body = out;
    }

    const helperOrigId = -1000 - round;
    if (best.hotHits > 0) frozenOrigIds.add(helperOrigId);
    defs.unshift({id: newId, origId: helperOrigId, body: best.toks});
  }

  ({defs, tail} = assignOptimalIds(defs, tail, pinnedIds));

  if (verifyEquiv) {
    const rawParsed = parseProgramDefs(rawBuf);
    const origToNew = new Map();
    const outlinedMap = new Map();
    const finalOrigByOrigId = new Map();
    for (const d of defs) {
      if (d.origId < 0) outlinedMap.set(d.id, d.body);
      else {
        origToNew.set(d.origId, d.id);
        finalOrigByOrigId.set(d.origId, d.body);
      }
    }
    const expandToks = (toks, depth = 0) => {
      if (depth > 32) throw new Error('compactProgram: cycle in outlined helpers');
      const out = [];
      for (let i = 0; i < toks.length; i++) {
        if (i + 1 < toks.length && toks[i].pushVal !== null && toks[i + 1].op === OP_INVOKE) {
          const id = vmBytesToInt(toks[i].pushVal);
          if (outlinedMap.has(id)) {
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
          if (origToNew.has(oldId)) {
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
      const expected = Buffer.from(concatToks(remapRaw(rd.body)));
      const actual = Buffer.from(concatToks(expandToks(finalOrigByOrigId.get(rd.id))));
      if (!expected.equals(actual)) {
        throw new Error(`compactProgram equivalence check FAILED on origId=${rd.id} (exp=${expected.length} B, got=${actual.length} B)`);
      }
    }
    const expTail = Buffer.from(concatToks(remapRaw(rawParsed.tail)));
    const actTail = Buffer.from(concatToks(expandToks(tail)));
    if (!expTail.equals(actTail)) {
      throw new Error('compactProgram equivalence check FAILED on dispatch tail');
    }
  }

  const parts = [];
  for (const d of defs) {
    parts.push(asm(concatToks(d.body), d.id, 'DEFINE'));
  }
  parts.push(concatToks(tail));
  const outBuf = Uint8Array.from(parts.flatMap((p) => [...p]));
  return {
    bytecode: outBuf,
    rawBytes: rawBuf.length,
    compactedBytes: outBuf.length,
    savedBytes: rawBuf.length - outBuf.length,
    defCount: defs.length,
    outlinesAdded: outlinedBodies.size,
  };
}
