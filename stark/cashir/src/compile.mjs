// CashIR Compiler: Liveness Analysis, Stack + Altstack Register Allocator,
// Peephole Optimizer, and Automatic OP_DEFINE / OP_INVOKE Module Codegen.
import {asm} from './asm.mjs';

const COMMUTATIVE_OPS = new Set(['add', 'mul', 'max', 'min', 'eq', 'numEq']);

const BIN_TO_OP = {
  add: 'ADD', sub: 'SUB', mul: 'MUL', div: 'DIV', mod: 'MOD',
  lshift: 'LSHIFTNUM', rshift: 'RSHIFTNUM', max: 'MAX', min: 'MIN',
  eq: 'EQUAL', numEq: 'NUMEQUAL', lt: 'LESSTHAN', gt: 'GREATERTHAN',
  le: 'LESSTHANOREQUAL', ge: 'GREATERTHANOREQUAL',
  cat: 'CAT', num2bin: 'NUM2BIN',
};

const UN_TO_OP = {
  add1: '1ADD', sub1: '1SUB', neg: 'NEGATE', not: 'NOT',
  bin2num: 'BIN2NUM', sha256: 'SHA256', hash256: 'HASH256',
};

function stmtDefIds(s) {
  switch (s.op) {
    case 'constInt': case 'constBytes':
    case 'add': case 'sub': case 'mul': case 'div': case 'mod':
    case 'lshift': case 'rshift': case 'max': case 'min':
    case 'add1': case 'sub1': case 'neg': case 'not':
    case 'eq': case 'numEq': case 'lt': case 'gt': case 'le': case 'ge':
    case 'cat': case 'size': case 'num2bin': case 'bin2num': case 'sha256': case 'hash256':
      return [s.out.id];
    case 'split':
      return [s.outLo.id, s.outHi.id];
    case 'assert': case 'assertEq': case 'assertNumEq': case 'assertLt':
      return [];
    case 'call':
      return s.outs.map((x) => x.id);
    case 'if':
      return s.outs.map((x) => x.id);
    case 'loop':
      return s.outs.map((x) => x.id);
    default:
      throw new Error(`CashIR compile: unknown stmt op ${s.op}`);
  }
}

function collectFreeUses(stmts, tailSlots) {
  const defined = new Set();
  const uses = new Set();
  const use = (slot) => { if (!defined.has(slot.id)) uses.add(slot.id); };
  const walk = (list, tail) => {
    for (const s of list) {
      for (const u of stmtDirectUses(s)) use(u);
      for (const d of stmtDefIds(s)) defined.add(d);
    }
    for (const t of tail) use(t);
  };
  walk(stmts, tailSlots);
  return uses;
}

function stmtDirectUses(s) {
  switch (s.op) {
    case 'constInt': case 'constBytes':
      return [];
    case 'add': case 'sub': case 'mul': case 'div': case 'mod':
    case 'lshift': case 'rshift': case 'max': case 'min':
    case 'eq': case 'numEq': case 'lt': case 'gt': case 'le': case 'ge':
    case 'cat': case 'num2bin':
    case 'assertEq': case 'assertNumEq': case 'assertLt':
      return [s.a, s.b];
    case 'add1': case 'sub1': case 'neg': case 'not':
    case 'size': case 'bin2num': case 'sha256': case 'hash256':
      return [s.a];
    case 'split':
      return [s.a, s.n];
    case 'assert':
      return [s.cond];
    case 'call':
      return s.args;
    case 'if': {
      const tUses = collectFreeUses(s.thenStmts, s.thenRets);
      const eUses = collectFreeUses(s.elseStmts, s.elseRets);
      const allIds = new Set([s.cond.id, ...tUses, ...eUses]);
      return [...allIds].map((id) => ({id}));
    }
    case 'loop': {
      const iterSet = new Set(s.iterVars.map((x) => x.id));
      const bUses = collectFreeUses(s.bodyStmts, [...s.nextVals, s.doneCond]);
      const allIds = new Set(s.initVals.map((x) => x.id));
      for (const id of bUses) if (!iterSet.has(id)) allIds.add(id);
      return [...allIds].map((id) => ({id}));
    }
    default:
      throw new Error(`CashIR compile: unknown stmt op ${s.op}`);
  }
}

function constIsSmall(s) {
  if (s.op === 'constInt') {
    const v = s.value < 0n ? -s.value : s.value;
    // Rematerialize constants up to 10 bytes (e.g. Goldilocks P = 9 B) lazily;
    // keep large multi-use constants (e.g. 52 B packed biases) on stack if used >1 time!
    return v < (1n << 79n);
  }
  if (s.op === 'constBytes') return s.value.length <= 10;
  return false;
}

/**
 * Backward liveness analysis over a statement list.
 * Returns `liveAfter[i]` (Set of slot IDs live after stmt `i`) and `constMap` (Map id -> const stmt).
 */
function analyzeBlock(stmts, liveOutIds, inheritedConsts = new Map()) {
  // Count uses of each constant in this block to avoid duplicating large constants!
  const useCounts = new Map();
  const addUse = (id) => useCounts.set(id, (useCounts.get(id) ?? 0) + 1);
  for (const s of stmts) {
    for (const u of stmtDirectUses(s)) addUse(u.id);
  }
  for (const id of liveOutIds) addUse(id);

  const constMap = new Map(inheritedConsts);
  for (const s of stmts) {
    if (s.op === 'constInt' || s.op === 'constBytes') {
      if (constIsSmall(s) || (useCounts.get(s.out.id) ?? 0) <= 1) {
        constMap.set(s.out.id, s);
      }
    }
  }
  const liveAfter = new Array(stmts.length);
  const cur = new Set(liveOutIds);
  for (let i = stmts.length - 1; i >= 0; i--) {
    liveAfter[i] = new Set(cur);
    const s = stmts[i];
    for (const d of stmtDefIds(s)) cur.delete(d);
    for (const u of stmtDirectUses(s)) {
      if (!constMap.has(u.id)) cur.add(u.id);
    }
  }
  return {liveAfter, liveIn: cur, constMap};
}

/**
 * Symbolic Stack + Altstack Register Allocator
 */
class Allocator {
  constructor(fnIdMap, opts = {}) {
    this.fnIdMap = fnIdMap;
    this.useAltstack = opts.useAltstack ?? true;
    this.spillThreshold = opts.spillThreshold ?? 5;
    this.main = []; // bottom -> top (slot IDs)
    this.alt = [];  // bottom -> top (slot IDs)
    this.ops = [];
    this.stats = {picks: 0, rolls: 0, spills: 0, restores: 0};
  }

  emit(...xs) {
    this.ops.push(...xs);
  }

  depthOf(id) {
    for (let i = this.main.length - 1; i >= 0; i--) {
      if (this.main[i] === id) return this.main.length - 1 - i;
    }
    return -1;
  }

  inAlt(id) {
    return this.alt.includes(id);
  }

  restoreUntil(id) {
    while (this.alt.length > 0) {
      const v = this.alt.pop();
      this.main.push(v);
      this.emit('FROMALTSTACK');
      this.stats.restores++;
      if (v === id) return;
    }
    throw new Error(`CashIR alloc: slot #${id} not found on altstack`);
  }

  flushAlt() {
    while (this.alt.length > 0) {
      const v = this.alt.pop();
      this.main.push(v);
      this.emit('FROMALTSTACK');
      this.stats.restores++;
    }
  }

  pushConst(cStmt) {
    if (cStmt.op === 'constInt') {
      const v = cStmt.value;
      this.emit(v >= -1n && v <= 16n ? Number(v) : v);
    } else {
      this.emit(cStmt.value);
    }
  }

  ensureOnMain(slots, constMap) {
    for (const u of slots) {
      if (!constMap.has(u.id) && this.depthOf(u.id) === -1 && this.inAlt(u.id)) {
        this.restoreUntil(u.id);
      }
    }
  }

  /**
   * Bring `id` to TOS (either moving if !keepLive or copying if keepLive).
   * If `id` is a lazy constant, pushes its literal directly!
   */
  materialize(id, keepLive, constMap) {
    const c = constMap.get(id);
    if (c) {
      this.pushConst(c);
      this.main.push(id);
      return;
    }
    if (this.depthOf(id) === -1) {
      if (this.inAlt(id)) {
        this.restoreUntil(id);
      } else {
        throw new Error(`CashIR alloc: slot #${id} missing from stack [${this.main}] and alt [${this.alt}]`);
      }
    }
    const d = this.depthOf(id);
    if (!keepLive) {
      if (d === 0) {
        // already on TOS
      } else if (d === 1) {
        this.emit('SWAP');
        const n = this.main.length;
        [this.main[n - 2], this.main[n - 1]] = [this.main[n - 1], this.main[n - 2]];
      } else if (d === 2) {
        this.emit('ROT');
        const n = this.main.length;
        const x = this.main[n - 3];
        this.main[n - 3] = this.main[n - 2];
        this.main[n - 2] = this.main[n - 1];
        this.main[n - 1] = x;
      } else {
        this.emit(d, 'ROLL');
        this.stats.rolls++;
        const idx = this.main.length - 1 - d;
        const [x] = this.main.splice(idx, 1);
        this.main.push(x);
      }
    } else {
      if (d === 0) {
        this.emit('DUP');
        this.main.push(id);
      } else if (d === 1) {
        this.emit('OVER');
        this.main.push(id);
      } else {
        this.emit(d, 'PICK');
        this.stats.picks++;
        this.main.push(id);
      }
    }
  }

  /** Drop any slots on main stack (or altstack) that are NOT in `keepSet`. */
  dropDead(keepSet) {
    // Drop dead items from top of main stack first (free DROP / NIP / 2DROP!)
    let progress = true;
    while (progress) {
      progress = false;
      const n = this.main.length;
      if (n >= 1 && !keepSet.has(this.main[n - 1])) {
        this.emit('DROP');
        this.main.pop();
        progress = true;
      } else if (n >= 2 && !keepSet.has(this.main[n - 2])) {
        this.emit('NIP');
        this.main.splice(n - 2, 1);
        progress = true;
      }
    }
  }

  /** Drop ALL slots not in `keepSet` (used before control flow or return). */
  purgeDead(keepSet) {
    this.flushAlt();
    this.dropDead(keepSet);
    // Drop any deeper dead slots
    while (true) {
      const deadIdx = this.main.findIndex((id) => !keepSet.has(id));
      if (deadIdx === -1) break;
      const d = this.main.length - 1 - deadIdx;
      if (d === 0) { this.emit('DROP'); this.main.pop(); }
      else if (d === 1) { this.emit('NIP'); this.main.splice(deadIdx, 1); }
      else if (d === 2) { this.emit('ROT', 'DROP'); this.main.splice(deadIdx, 1); }
      else { this.emit(d, 'ROLL', 'DROP'); this.stats.rolls++; this.main.splice(deadIdx, 1); }
    }
  }

  /**
   * Spill long-lived TOS item to altstack if stack is deep and TOS won't be used soon.
   */
  maybeSpill(stmts, curIdx, constMap) {
    if (!this.useAltstack) return;
    if (this.main.length < this.spillThreshold) return;
    const topId = this.main[this.main.length - 1];
    // Find distance to next use of topId
    let nextUse = Infinity;
    for (let j = curIdx + 1; j < stmts.length; j++) {
      if (stmtDirectUses(stmts[j]).some((u) => u.id === topId)) {
        nextUse = j - curIdx;
        break;
      }
    }
    // Only spill if not used for >= 3 statements AND it won't block something in altstack needed sooner!
    if (nextUse >= 3 && nextUse !== Infinity) {
      if (this.alt.length > 0) {
        const altTop = this.alt[this.alt.length - 1];
        let altNextUse = Infinity;
        for (let j = curIdx + 1; j < stmts.length; j++) {
          if (stmtDirectUses(stmts[j]).some((u) => u.id === altTop)) {
            altNextUse = j - curIdx;
            break;
          }
        }
        // Maintain LIFO order: only push onto altstack if new item is needed SOONER than altTop!
        if (nextUse >= altNextUse) return;
      }
      this.emit('TOALTSTACK');
      this.alt.push(this.main.pop());
      this.stats.spills++;
    }
  }

  /**
   * Arrange the top of stack to exactly equal `[...prefix, ...targetIds]`.
   * Assumes `prefix` is already at the bottom of `this.main` and `this.alt` is empty!
   */
  arrangeTail(prefixLen, targetIds, constMap) {
    this.flushAlt();
    // Fast path: if the stack ALREADY equals `[...prefix, ...targetIds]` (zero junk, exact order), do NOTHING!
    if (this.main.length === prefixLen + targetIds.length &&
        targetIds.every((id, k) => !constMap.has(id) && this.main[prefixLen + k] === id)) {
      return;
    }
    // Build desired suffix one slot at a time (consuming last uses as we go)
    const nTargets = targetIds.length;
    for (let k = 0; k < nTargets; k++) {
      const id = targetIds[k];
      const neededLater = targetIds.slice(k + 1).includes(id);
      const isPrefixVal = this.main.slice(0, prefixLen).includes(id);
      const c = constMap.get(id);
      if (c) {
        this.pushConst(c);
        this.main.push(id);
        continue;
      }
      // Look for `id` in the suffix region [prefixLen .. main.length - 1 - k]?
      // Actually we place finished targets at the top, so finished targets are at indices
      // [main.length - k .. main.length - 1]. Unplaced items are below main.length - k!
      const searchEnd = this.main.length - k;
      let foundIdx = -1;
      for (let i = searchEnd - 1; i >= prefixLen; i--) {
        if (this.main[i] === id) { foundIdx = i; break; }
      }
      if (foundIdx === -1 && isPrefixVal) {
        // Copy from prefix region!
        for (let i = prefixLen - 1; i >= 0; i--) {
          if (this.main[i] === id) { foundIdx = i; break; }
        }
      }
      if (foundIdx === -1) {
        // Must copy from already-placed targets (duplicate return slot)
        foundIdx = this.main.lastIndexOf(id);
      }
      if (foundIdx === -1) {
        throw new Error(`CashIR arrangeTail: missing target slot #${id}`);
      }
      const d = this.main.length - 1 - foundIdx;
      const mustCopy = neededLater || foundIdx < prefixLen || foundIdx >= searchEnd;
      if (mustCopy) {
        if (d === 0) { this.emit('DUP'); this.main.push(id); }
        else if (d === 1) { this.emit('OVER'); this.main.push(id); }
        else { this.emit(d, 'PICK'); this.stats.picks++; this.main.push(id); }
      } else {
        if (d === 0) {
          // already at TOS
        } else if (d === 1) {
          this.emit('SWAP');
          const n = this.main.length;
          [this.main[n - 2], this.main[n - 1]] = [this.main[n - 1], this.main[n - 2]];
        } else if (d === 2) {
          this.emit('ROT');
          const n = this.main.length;
          const x = this.main[n - 3];
          this.main[n - 3] = this.main[n - 2];
          this.main[n - 2] = this.main[n - 1];
          this.main[n - 1] = x;
        } else {
          this.emit(d, 'ROLL');
          this.stats.rolls++;
          const [x] = this.main.splice(foundIdx, 1);
          this.main.push(x);
        }
      }
    }
    // Remove any leftover junk items between `prefixLen` and `this.main.length - nTargets`
    while (this.main.length > prefixLen + nTargets) {
      const junkIdx = prefixLen;
      const d = this.main.length - 1 - junkIdx;
      if (d === 0) { this.emit('DROP'); this.main.pop(); }
      else if (d === 1) { this.emit('NIP'); this.main.splice(junkIdx, 1); }
      else if (d === 2) { this.emit('ROT', 'DROP'); this.main.splice(junkIdx, 1); }
      else { this.emit(d, 'ROLL', 'DROP'); this.stats.rolls++; this.main.splice(junkIdx, 1); }
    }
  }

  compileBlock(stmts, liveOutIds, inheritedConsts = new Map()) {
    const {liveAfter, constMap} = analyzeBlock(stmts, liveOutIds, inheritedConsts);

    for (let i = 0; i < stmts.length; i++) {
      const s = stmts[i];
      const liveNext = liveAfter[i];

      if (s.op === 'constInt' || s.op === 'constBytes') {
        if (constMap.has(s.out.id)) {
          // Lazy small/single-use constant: emitted on demand where consumed!
          continue;
        }
        // Large multi-use constant: materialize ONCE on stack!
        if (liveNext.has(s.out.id)) {
          this.pushConst(s);
          this.main.push(s.out.id);
        }
        continue;
      }

      if (BIN_TO_OP[s.op]) {
        let a = s.a, b = s.b;
        this.ensureOnMain([a, b], constMap);
        const isComm = COMMUTATIVE_OPS.has(s.op);
        if (isComm) {
          const aConst = constMap.has(a.id);
          const bConst = constMap.has(b.id);
          if (aConst && !bConst) {
            [a, b] = [b, a];
          } else if (!aConst && !bConst && a.id !== b.id) {
            // If `a` is already at depth 0 and `b` is at depth 1, prefer (b, a) so stack [b, a] needs ZERO swaps!
            const da = this.depthOf(a.id);
            const db = this.depthOf(b.id);
            const aLive = liveNext.has(a.id);
            const bLive = liveNext.has(b.id);
            if (!aLive && !bLive && da === 0 && db === 1) {
              [a, b] = [b, a];
            } else if (!aLive && da === 0 && db > 0) {
              // Keep `a` at TOS by materializing `b` on top of `a`!
              // Wait: materialize(a) when da==0 is free, then materialize(b) pushes b on top of a -> [a, b]!
            } else if (!bLive && db === 0 && da > 0) {
              [a, b] = [b, a];
            }
          }
        }
        const aKeep = liveNext.has(a.id) || a.id === b.id;
        const bKeep = liveNext.has(b.id);
        // Fast check: if [a, b] are ALREADY at [depth 1, depth 0] and both die -> ZERO stack moves!
        const da = this.depthOf(a.id), db = this.depthOf(b.id);
        if (!constMap.has(a.id) && !constMap.has(b.id) && a.id !== b.id && !aKeep && !bKeep && da === 1 && db === 0) {
          // Already positioned as [..., a, b]!
        } else {
          this.materialize(a.id, aKeep, constMap);
          this.materialize(b.id, bKeep, constMap);
        }
        this.emit(BIN_TO_OP[s.op]);
        this.main.pop();
        this.main.pop();
        this.main.push(s.out.id);
        if (!liveNext.has(s.out.id)) {
          this.emit('DROP');
          this.main.pop();
        } else {
          this.maybeSpill(stmts, i, constMap);
        }
        continue;
      }

      if (UN_TO_OP[s.op]) {
        const aKeep = liveNext.has(s.a.id);
        this.materialize(s.a.id, aKeep, constMap);
        this.emit(UN_TO_OP[s.op]);
        this.main.pop();
        this.main.push(s.out.id);
        if (!liveNext.has(s.out.id)) {
          this.emit('DROP');
          this.main.pop();
        } else {
          this.maybeSpill(stmts, i, constMap);
        }
        continue;
      }

      if (s.op === 'size') {
        // OP_SIZE peeks TOS without popping!
        const aIsConst = constMap.has(s.a.id);
        const aKeep = !aIsConst && liveNext.has(s.a.id);
        if (aKeep && this.depthOf(s.a.id) === 0) {
          // `a` is already on TOS and stays live -> just emit SIZE!
          this.emit('SIZE');
          this.main.push(s.out.id);
        } else if (aKeep) {
          // Move `a` to TOS (not copy!) so `SIZE` leaves `[..., a, size]`!
          this.materialize(s.a.id, false, constMap);
          this.emit('SIZE');
          this.main.push(s.out.id);
        } else {
          // `a` dies after SIZE (or is a lazy constant) -> materialize, emit SIZE NIP!
          this.materialize(s.a.id, false, constMap);
          this.emit('SIZE', 'NIP');
          this.main.pop();
          this.main.push(s.out.id);
        }
        if (!liveNext.has(s.out.id)) {
          this.emit('DROP');
          this.main.pop();
        }
        continue;
      }

      if (s.op === 'split') {
        this.ensureOnMain([s.a, s.n], constMap);
        const aKeep = liveNext.has(s.a.id) || s.a.id === s.n.id;
        const nKeep = liveNext.has(s.n.id);
        this.materialize(s.a.id, aKeep, constMap);
        this.materialize(s.n.id, nKeep, constMap);
        this.emit('SPLIT');
        this.main.pop();
        this.main.pop();
        // SPLIT pushes [lo, hi] with `hi` on TOS!
        this.main.push(s.outLo.id, s.outHi.id);
        const hiLive = liveNext.has(s.outHi.id);
        const loLive = liveNext.has(s.outLo.id);
        if (!hiLive && !loLive) {
          this.emit('2DROP');
          this.main.pop(); this.main.pop();
        } else if (!hiLive) {
          this.emit('DROP');
          this.main.pop();
        } else if (!loLive) {
          this.emit('NIP');
          this.main.splice(this.main.length - 2, 1);
        }
        continue;
      }

      if (s.op === 'assert') {
        const cKeep = liveNext.has(s.cond.id);
        this.materialize(s.cond.id, cKeep, constMap);
        this.emit('VERIFY');
        this.main.pop();
        continue;
      }

      if (s.op === 'assertEq' || s.op === 'assertNumEq' || s.op === 'assertLt') {
        this.ensureOnMain([s.a, s.b], constMap);
        const aKeep = liveNext.has(s.a.id) || s.a.id === s.b.id;
        const bKeep = liveNext.has(s.b.id);
        this.materialize(s.a.id, aKeep, constMap);
        this.materialize(s.b.id, bKeep, constMap);
        if (s.op === 'assertEq') this.emit('EQUALVERIFY');
        else if (s.op === 'assertNumEq') this.emit('NUMEQUALVERIFY');
        else this.emit('LESSTHAN', 'VERIFY');
        this.main.pop();
        this.main.pop();
        continue;
      }

      if (s.op === 'call') {
        const fnId = this.fnIdMap.get(s.fnName);
        if (fnId === undefined) {
          throw new Error(`CashIR compile: called function '${s.fnName}' has no assigned OP_DEFINE ID (pass fnIdMap or compile via compileModule)`);
        }
        this.ensureOnMain(s.args, constMap);
        for (let k = 0; k < s.args.length; k++) {
          const arg = s.args[k];
          const keep = liveNext.has(arg.id) || s.args.slice(k + 1).some((x) => x.id === arg.id);
          this.materialize(arg.id, keep, constMap);
        }
        this.emit(fnId, 'INVOKE');
        for (let k = 0; k < s.args.length; k++) this.main.pop();
        for (const o of s.outs) this.main.push(o.id);
        this.dropDead(liveNext);
        continue;
      }

      if (s.op === 'if') {
        // Flush altstack and keep only variables live in either branch or after `if`
        const needed = new Set(liveNext);
        for (const u of stmtDirectUses(s)) needed.add(u.id);
        this.purgeDead(needed);
        // Materialize condition on TOS
        const condKeep = liveNext.has(s.cond.id)
          || collectFreeUses(s.thenStmts, s.thenRets).has(s.cond.id)
          || collectFreeUses(s.elseStmts, s.elseRets).has(s.cond.id);
        this.materialize(s.cond.id, condKeep, constMap);
        this.main.pop(); // IF consumes cond
        const baseStack = [...this.main];
        const prefixLen = baseStack.length;
        const branchLiveOut = new Set(baseStack);

        this.emit('IF');
        // Then branch
        this.main = [...baseStack];
        this.alt = [];
        const thenOut = new Set([...branchLiveOut, ...s.thenRets.map((x) => x.id)]);
        this.compileBlock(s.thenStmts, thenOut, constMap);
        this.arrangeTail(prefixLen, s.thenRets.map((x) => x.id), constMap);

        this.emit('ELSE');
        // Else branch
        this.main = [...baseStack];
        this.alt = [];
        const elseOut = new Set([...branchLiveOut, ...s.elseRets.map((x) => x.id)]);
        this.compileBlock(s.elseStmts, elseOut, constMap);
        this.arrangeTail(prefixLen, s.elseRets.map((x) => x.id), constMap);

        this.emit('ENDIF');
        this.main = [...baseStack, ...s.outs.map((x) => x.id)];
        this.alt = [];
        this.purgeDead(liveNext);
        continue;
      }

      if (s.op === 'loop') {
        // Outer variables live inside loop body OR after loop
        const iterSet = new Set(s.iterVars.map((x) => x.id));
        const bodyFree = collectFreeUses(s.bodyStmts, [...s.nextVals, s.doneCond]);
        const outerLive = new Set(liveNext);
        for (const id of bodyFree) if (!iterSet.has(id) && !constMap.has(id)) outerLive.add(id);

        this.flushAlt();
        // Order main stack as: [outerPrefix..., initVals...]
        // Keep only slots in outerLive or initVals
        const preKeep = new Set([...outerLive, ...s.initVals.map((x) => x.id)]);
        this.purgeDead(preKeep);
        // Partition main into outerPrefix (slots in outerLive, deduplicated)
        const outerOrder = [];
        for (const id of this.main) {
          if (outerLive.has(id) && !outerOrder.includes(id)) outerOrder.push(id);
        }
        // Arrange stack to [...outerOrder, ...initVals]
        this.arrangeTail(0, [...outerOrder, ...s.initVals.map((x) => x.id)], constMap);
        const prefixLen = outerOrder.length;

        this.emit('BEGIN');
        this.main = [...outerOrder, ...s.iterVars.map((x) => x.id)];
        this.alt = [];
        const bodyLiveOut = new Set([
          ...outerOrder,
          ...s.nextVals.map((x) => x.id),
          s.doneCond.id,
        ]);
        this.compileBlock(s.bodyStmts, bodyLiveOut, constMap);
        this.arrangeTail(prefixLen, [...s.nextVals.map((x) => x.id), s.doneCond.id], constMap);
        this.emit('UNTIL');

        this.main = [...outerOrder, ...s.outs.map((x) => x.id)];
        this.alt = [];
        this.purgeDead(liveNext);
        continue;
      }

      throw new Error(`CashIR compile: unhandled stmt op ${s.op}`);
    }
  }
}

/**
 * Multi-pass fixed-point CashVM peephole optimizer.
 * Every rule is a 100% semantics-preserving CashVM identity.
 */
export function peephole(rawOps) {
  let ops = [...rawOps];
  let totalElim = 0;

  const isNum = (x, v) => (typeof x === 'number' && x === v) || (typeof x === 'bigint' && x === BigInt(v));

  let changed = true;
  while (changed) {
    changed = false;
    const out = [];
    for (let i = 0; i < ops.length; ) {
      const a = ops[i], b = ops[i + 1], c = ops[i + 2];

      // 3-op rules
      if (a === 'DUP' && b === 'SIZE' && c === 'NIP') {
        out.push('SIZE');
        i += 3; changed = true; totalElim += 2; continue;
      }
      if (a === 'ROT' && b === 'ROT' && c === 'ROT') {
        i += 3; changed = true; totalElim += 3; continue;
      }

      // 2-op rules
      if (isNum(a, 0) && b === 'PICK') {
        out.push('DUP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 1) && b === 'PICK') {
        out.push('OVER'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 0) && b === 'ROLL') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (isNum(a, 1) && b === 'ROLL') {
        out.push('SWAP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 2) && b === 'ROLL') {
        out.push('ROT'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'SWAP' && b === 'SWAP') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (a === 'DUP' && b === 'DROP') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (a === 'OVER' && b === 'DROP') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (a === 'SWAP' && b === 'DROP') {
        out.push('NIP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'SWAP' && b === 'NIP') {
        out.push('DROP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'DROP' && b === 'DROP') {
        out.push('2DROP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'OVER' && b === 'OVER') {
        out.push('2DUP'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'TOALTSTACK' && b === 'FROMALTSTACK') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (a === 'FROMALTSTACK' && b === 'TOALTSTACK') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (a === 'SWAP' && (b === 'ADD' || b === 'MUL' || b === 'MAX' || b === 'MIN' || b === 'EQUAL' || b === 'NUMEQUAL')) {
        out.push(b); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 1) && b === 'ADD') {
        out.push('1ADD'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 1) && b === 'SUB') {
        out.push('1SUB'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (isNum(a, 0) && (b === 'ADD' || b === 'SUB' || b === 'LSHIFTNUM' || b === 'RSHIFTNUM')) {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (isNum(a, 1) && b === 'MUL') {
        i += 2; changed = true; totalElim += 2; continue;
      }
      if (isNum(a, 2) && b === 'MUL') {
        // DUP ADD is dramatically cheaper than `2 MUL` in BCH-2026 arithmetic op-cost!
        out.push('DUP', 'ADD'); i += 2; changed = true; continue;
      }
      if (a === 'EQUAL' && b === 'VERIFY') {
        out.push('EQUALVERIFY'); i += 2; changed = true; totalElim += 1; continue;
      }
      if (a === 'NUMEQUAL' && b === 'VERIFY') {
        out.push('NUMEQUALVERIFY'); i += 2; changed = true; totalElim += 1; continue;
      }

      out.push(a);
      i += 1;
    }
    ops = out;
  }

  return {ops, eliminated: totalElim};
}

/**
 * Compile a single `CashFn` to CashVM symbolic opcodes + encoded bytecode!
 */
export function compileFn(fnDef, opts = {}) {
  const fnIdMap = opts.fnIdMap ?? new Map();
  const alloc = new Allocator(fnIdMap, opts);
  alloc.main = fnDef.paramSlots.map((s) => s.id);

  const retIds = fnDef.retSlots.map((s) => s.id);
  const {constMap} = analyzeBlock(fnDef.stmts, new Set(retIds));
  alloc.compileBlock(fnDef.stmts, new Set(retIds), new Map());
  alloc.arrangeTail(0, retIds, constMap);

  const rawOps = alloc.ops;
  const opt = opts.peephole === false ? {ops: rawOps, eliminated: 0} : peephole(rawOps);
  const bytecode = asm(...opt.ops);

  return {
    name: fnDef.name,
    ir: fnDef,
    rawOps,
    ops: opt.ops,
    bytecode,
    stats: {
      rawOpCount: rawOps.length,
      optOpCount: opt.ops.length,
      peepholeEliminated: opt.eliminated,
      bytes: bytecode.length,
      ...alloc.stats,
    },
  };
}

/**
 * Compile a list of `CashFn` definitions into a complete OP_DEFINE/OP_INVOKE CashVM library!
 * Automatically assigns frequency-optimal 1-byte IDs (1..16) to the most-called functions.
 */
export function compileModule(fnList, opts = {}) {
  const pinnedIds = opts.pinnedIds ?? new Map();
  // Count static call frequencies across all functions
  const callCounts = new Map(fnList.map((f) => [f.name, 0]));
  const countStmts = (stmts) => {
    for (const s of stmts) {
      if (s.op === 'call') callCounts.set(s.fnName, (callCounts.get(s.fnName) ?? 0) + 1);
      else if (s.op === 'if') { countStmts(s.thenStmts); countStmts(s.elseStmts); }
      else if (s.op === 'loop') countStmts(s.bodyStmts);
    }
  };
  for (const f of fnList) countStmts(f.stmts);

  // Assign IDs: pinned first, then most-called functions get 1..16 (1-byte push opcodes!)
  const usedIds = new Set(pinnedIds.values());
  const fnIdMap = new Map(pinnedIds);
  const unpinned = fnList
    .filter((f) => !fnIdMap.has(f.name))
    .sort((a, b) => (callCounts.get(b.name) ?? 0) - (callCounts.get(a.name) ?? 0));
  let nextId = 1;
  for (const f of unpinned) {
    while (usedIds.has(nextId)) nextId++;
    fnIdMap.set(f.name, nextId);
    usedIds.add(nextId);
    nextId++;
  }

  const compiled = new Map();
  const defs = [];
  for (const f of fnList) {
    const c = compileFn(f, {...opts, fnIdMap});
    compiled.set(f.name, c);
    const id = fnIdMap.get(f.name);
    defs.push(asm(c.bytecode, id, 'DEFINE'));
  }

  return {
    fnIdMap,
    compiled,
    defs,
    bytecode: Uint8Array.from(defs.flatMap((d) => [...d])),
  };
}
