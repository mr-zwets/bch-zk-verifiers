// CashIR: Clean, Typed, Named-Variable SSA Intermediate Representation for CashVM (BCH 2026)
import {P, P2, SL, SHL, B0, P_PACKED, goldilocksRotShift} from './asm.mjs';

export const Type = Object.freeze({
  Int:         {name: 'Int',         slots: 1, kind: 'int'},
  Bool:        {name: 'Bool',        slots: 1, kind: 'bool'},
  Goldilocks:  {name: 'Goldilocks',  slots: 1, kind: 'gl'},
  Goldilocks3: {name: 'Goldilocks3', slots: 3, kind: 'ef3'},
  PackedEF:    {name: 'PackedEF',    slots: 1, kind: 'pk17'},
  Bytes:       {name: 'Bytes',       slots: 1, kind: 'bytes'},
  Bytes32:     {name: 'Bytes32',     slots: 1, kind: 'bytes', byteLen: 32},
  Bytes24:     {name: 'Bytes24',     slots: 1, kind: 'bytes', byteLen: 24},
  Bytes8:      {name: 'Bytes8',      slots: 1, kind: 'bytes', byteLen: 8},
});

export function isSlot(v) {
  return v && v.kind === 'slot';
}

export function isEF3(v) {
  return v && v.kind === 'ef3';
}

export function flattenVal(v) {
  if (isSlot(v)) return [v];
  if (isEF3(v)) return v.lanes;
  if (Array.isArray(v)) return v.flatMap(flattenVal);
  throw new Error(`CashIR: expected SSA value, got ${String(v)}`);
}

export class Builder {
  constructor(fnName, nextIdRef = {v: 0}) {
    this.fnName = fnName;
    this._id = nextIdRef;
    this.params = [];        // [{name, type, val}]
    this.paramSlots = [];    // flat Slot[]
    this.stmts = [];
    this.retVals = null;     // structured return values
    this.retSlots = null;    // flat Slot[]
    this.retTypes = null;
    this.annotations = [];   // optional semantic metadata for Lean cert emitter
  }

  _newSlot(type, name = null) {
    const id = this._id.v++;
    return {kind: 'slot', id, name: name ?? `v${id}`, type};
  }

  _wrap(type, slots, name = null) {
    if (type === Type.Goldilocks3) {
      if (slots.length !== 3) throw new Error('Goldilocks3 requires 3 slots');
      return {kind: 'ef3', name: name ?? `ef${slots[0].id}`, type, lanes: slots};
    }
    if (slots.length !== 1) throw new Error(`Type ${type.name} requires 1 slot`);
    return slots[0];
  }

  _coerceInt(x) {
    if (isSlot(x)) return x;
    if (typeof x === 'number' || typeof x === 'bigint') return this.int(x);
    throw new Error(`CashIR: expected Int/Goldilocks slot or literal, got ${String(x)}`);
  }

  _coerceBytes(x) {
    if (isSlot(x)) return x;
    if (x instanceof Uint8Array) return this.bytes(x);
    throw new Error(`CashIR: expected Bytes slot or Uint8Array, got ${String(x)}`);
  }

  /** Name an SSA value for readability in IR dumps and Lean certificates. */
  let(name, val) {
    if (isSlot(val)) {
      val.name = name;
      return val;
    }
    if (isEF3(val)) {
      val.name = name;
      val.lanes[0].name = `${name}_0`;
      val.lanes[1].name = `${name}_1`;
      val.lanes[2].name = `${name}_2`;
      return val;
    }
    return val;
  }

  // --- Constants ---
  int(value, name = null) {
    const out = this._newSlot(Type.Int, name ?? `c_${value}`);
    this.stmts.push({op: 'constInt', out, value: BigInt(value)});
    return out;
  }

  gl(value, name = null) {
    const v = ((BigInt(value) % P) + P) % P;
    const out = this._newSlot(Type.Goldilocks, name ?? `gl_${v}`);
    this.stmts.push({op: 'constInt', out, value: v});
    return out;
  }

  bytes(u8, name = null) {
    const arr = Uint8Array.from(u8);
    const ty = arr.length === 32 ? Type.Bytes32
      : arr.length === 24 ? Type.Bytes24
      : arr.length === 8 ? Type.Bytes8
      : Type.Bytes;
    const out = this._newSlot(ty, name);
    this.stmts.push({op: 'constBytes', out, value: arr});
    return out;
  }

  zeroByte() { return this.bytes(B0, 'b0'); }
  pConst() { return this.int(P, 'P'); }
  p2Const() { return this.int(P2, 'P2'); }
  packedP() { return this.int(P_PACKED, 'P_PK'); }

  // --- Scalar Integer / Arithmetic Ops ---
  _bin(op, a, b, type = Type.Int, name = null) {
    const sa = this._coerceInt(a);
    const sb = this._coerceInt(b);
    const out = this._newSlot(type, name);
    this.stmts.push({op, out, a: sa, b: sb});
    return out;
  }

  _un(op, a, type = Type.Int, name = null) {
    const sa = this._coerceInt(a);
    const out = this._newSlot(type, name);
    this.stmts.push({op, out, a: sa});
    return out;
  }

  add(a, b, name)    { return this._bin('add', a, b, Type.Int, name); }
  sub(a, b, name)    { return this._bin('sub', a, b, Type.Int, name); }
  mul(a, b, name)    { return this._bin('mul', a, b, Type.Int, name); }
  div(a, b, name)    { return this._bin('div', a, b, Type.Int, name); }
  mod(a, b, name)    { return this._bin('mod', a, b, Type.Int, name); }
  lshift(a, b, name) { return this._bin('lshift', a, b, Type.Int, name); }
  rshift(a, b, name) { return this._bin('rshift', a, b, Type.Int, name); }
  max(a, b, name)    { return this._bin('max', a, b, Type.Int, name); }
  min(a, b, name)    { return this._bin('min', a, b, Type.Int, name); }
  add1(a, name)      { return this._un('add1', a, Type.Int, name); }
  sub1(a, name)      { return this._un('sub1', a, Type.Int, name); }
  neg(a, name)       { return this._un('neg', a, Type.Int, name); }
  not(a, name)       { return this._un('not', a, Type.Bool, name); }

  // --- Comparisons & Assertions ---
  eq(a, b, name)    { const out = this._newSlot(Type.Bool, name); this.stmts.push({op: 'eq', out, a: this._coerceBytes(a), b: this._coerceBytes(b)}); return out; }
  numEq(a, b, name) { return this._bin('numEq', a, b, Type.Bool, name); }
  lt(a, b, name)    { return this._bin('lt', a, b, Type.Bool, name); }
  gt(a, b, name)    { return this._bin('gt', a, b, Type.Bool, name); }
  le(a, b, name)    { return this._bin('le', a, b, Type.Bool, name); }
  ge(a, b, name)    { return this._bin('ge', a, b, Type.Bool, name); }

  assert(cond) {
    this.stmts.push({op: 'assert', cond: this._coerceInt(cond)});
  }
  assertEq(a, b) {
    this.stmts.push({op: 'assertEq', a: this._coerceBytes(a), b: this._coerceBytes(b)});
  }
  assertNumEq(a, b) {
    this.stmts.push({op: 'assertNumEq', a: this._coerceInt(a), b: this._coerceInt(b)});
  }
  assertLt(a, b) {
    this.stmts.push({op: 'assertLt', a: this._coerceInt(a), b: this._coerceInt(b)});
  }

  // --- Byte & Crypto Ops ---
  cat(a, b, name = null) {
    const sa = this._coerceBytes(a);
    const sb = this._coerceBytes(b);
    const out = this._newSlot(Type.Bytes, name);
    this.stmts.push({op: 'cat', out, a: sa, b: sb});
    return out;
  }

  split(a, n, loName = null, hiName = null) {
    const sa = this._coerceBytes(a);
    const sn = this._coerceInt(n);
    const outLo = this._newSlot(Type.Bytes, loName);
    const outHi = this._newSlot(Type.Bytes, hiName);
    this.stmts.push({op: 'split', outLo, outHi, a: sa, n: sn});
    return [outLo, outHi];
  }

  size(a, name = null) {
    const sa = this._coerceBytes(a);
    const out = this._newSlot(Type.Int, name);
    this.stmts.push({op: 'size', out, a: sa});
    return out;
  }

  num2bin(a, n, name = null) {
    const sa = this._coerceInt(a);
    const sn = this._coerceInt(n);
    const out = this._newSlot(Type.Bytes, name);
    this.stmts.push({op: 'num2bin', out, a: sa, b: sn});
    return out;
  }

  bin2num(a, name = null) {
    const sa = this._coerceBytes(a);
    const out = this._newSlot(Type.Int, name);
    this.stmts.push({op: 'bin2num', out, a: sa});
    return out;
  }

  /** Unsigned little-endian ByteArray -> non-negative Int via `0x00 OP_CAT OP_BIN2NUM`. */
  bin2uint(a, name = null) {
    return this.bin2num(this.cat(a, this.zeroByte()), name);
  }

  sha256(a, name = null) {
    const sa = this._coerceBytes(a);
    const out = this._newSlot(Type.Bytes32, name);
    this.stmts.push({op: 'sha256', out, a: sa});
    return out;
  }

  hash256(a, name = null) {
    const sa = this._coerceBytes(a);
    const out = this._newSlot(Type.Bytes32, name);
    this.stmts.push({op: 'hash256', out, a: sa});
    return out;
  }

  // --- Goldilocks Base Field F_p ---
  glAdd(a, b, name = null) {
    const out = this.mod(this.add(a, b), P, name);
    out.type = Type.Goldilocks;
    return out;
  }

  glSub(a, b, name = null) {
    const out = this.mod(this.add(this.sub(a, b), P2), P, name);
    out.type = Type.Goldilocks;
    return out;
  }

  glMul(a, b, name = null) {
    const out = this.mod(this.mul(a, b), P, name);
    out.type = Type.Goldilocks;
    return out;
  }

  glSq(a, name = null) {
    return this.glMul(a, a, name);
  }

  /**
   * Automatic OP_LSHIFTNUM Goldilocks constant-rotation lowering!
   * If `rotConst ≡ ±2^s (mod P)` (holds for ALL 2-adic roots of unity in Goldilocks because 2^96 ≡ -1 mod P!),
   * lowers `a * rotConst mod P` to `LSHIFTNUM posShift, P MOD` (zero OP_MUL!).
   * Otherwise falls back to standard `glMul`.
   */
  glRotMul(a, rotConst, name = null) {
    const info = goldilocksRotShift(rotConst);
    if (!info) return this.glMul(a, BigInt(rotConst), name);
    if (info.posShift === 0) {
      const out = this.mod(a, P, name);
      out.type = Type.Goldilocks;
      return out;
    }
    const shifted = this.lshift(a, info.posShift);
    const out = this.mod(shifted, P, name);
    out.type = Type.Goldilocks;
    return out;
  }

  /** Unpack 8-byte LE Goldilocks element with canonical < P check (`UNP_F`). */
  unpF(b8, name = null) {
    const v = this.bin2uint(b8, name);
    this.assertLt(v, P);
    v.type = Type.Goldilocks;
    return v;
  }

  // --- Goldilocks Cubic Extension F_{p^3} = F_p[X]/(X^3 - 7) ---
  ef(a0, a1, a2, name = null) {
    const lanes = [this._coerceInt(a0), this._coerceInt(a1), this._coerceInt(a2)];
    return {kind: 'ef3', name: name ?? `ef${lanes[0].id}`, type: Type.Goldilocks3, lanes};
  }

  efZero(name = null) { return this.ef(0, 0, 0, name); }
  efOne(name = null)  { return this.ef(1, 0, 0, name); }
  efLane(e, i) {
    if (!isEF3(e)) throw new Error('efLane expects Goldilocks3');
    return e.lanes[i];
  }

  efAdd(a, b, name = null) {
    // Compute lanes 2, 1, 0 so TOS-closest lanes are consumed first (minimal PICK/ROLL!)
    const r2 = this.glAdd(a.lanes[2], b.lanes[2]);
    const r1 = this.glAdd(a.lanes[1], b.lanes[1]);
    const r0 = this.glAdd(a.lanes[0], b.lanes[0]);
    return this.ef(r0, r1, r2, name);
  }

  efSub(a, b, name = null) {
    const r2 = this.glSub(a.lanes[2], b.lanes[2]);
    const r1 = this.glSub(a.lanes[1], b.lanes[1]);
    const r0 = this.glSub(a.lanes[0], b.lanes[0]);
    return this.ef(r0, r1, r2, name);
  }

  efScale(a, s, name = null) {
    const sc = this._coerceInt(s);
    const r2 = this.glMul(a.lanes[2], sc);
    const r1 = this.glMul(a.lanes[1], sc);
    const r0 = this.glMul(a.lanes[0], sc);
    return this.ef(r0, r1, r2, name);
  }

  /** Zero-altstack canonical unpack of 24B -> Goldilocks3 (`UNP_EF`). */
  unpEF(b24, name = null) {
    const [b0, r1] = this.split(b24, 8);
    const [b1, b2] = this.split(r1, 8);
    const a0 = this.bin2uint(b0, name ? `${name}_0` : 'a0');
    const a1 = this.bin2uint(b1, name ? `${name}_1` : 'a1');
    const a2 = this.bin2uint(b2, name ? `${name}_2` : 'a2');
    const m12 = this.max(a1, a2);
    const mAll = this.max(m12, a0);
    this.assertLt(mAll, P);
    a0.type = a1.type = a2.type = Type.Goldilocks;
    return this.ef(a0, a1, a2, name);
  }

  /** Pack Goldilocks3 -> 24B (`PK_EF`). */
  pkEF(e, name = null) {
    const [b0] = this.split(this.num2bin(e.lanes[0], 9), 8);
    const [b1] = this.split(this.num2bin(e.lanes[1], 9), 8);
    const [b2] = this.split(this.num2bin(e.lanes[2], 9), 8);
    const out = this.cat(b0, this.cat(b1, b2), name);
    out.type = Type.Bytes24;
    return out;
  }

  // --- 17-byte-slot Kronecker Packed F_{p^3} (`PackedEF`) ---
  /** Pack 3 canonical lanes [a0, a1, a2] -> a0 + a1*2^136 + a2*2^272 (`PackedEF`). */
  efToPacked(e, name = null) {
    const hi = this.add(this.lshift(e.lanes[2], SHL), e.lanes[1]);
    const pk = this.add(this.lshift(hi, SHL), e.lanes[0], name);
    pk.type = Type.PackedEF;
    return pk;
  }

  /** Unpack 51B `PackedEF` -> canonical `Goldilocks3` (`UNPK_SK`). */
  packedToEF(pk, name = null) {
    const raw = this.num2bin(pk, 3 * SL);
    const [s0, r1] = this.split(raw, SL);
    const [s1, s2] = this.split(r1, SL);
    // Reduce top-down (s2, s1, s0) matching SPLIT stack order [s0, s1, s2] -> zero extra ROTs!
    const a2 = this.mod(this.bin2num(s2), P, name ? `${name}_2` : null);
    const a1 = this.mod(this.bin2num(s1), P, name ? `${name}_1` : null);
    const a0 = this.mod(this.bin2num(s0), P, name ? `${name}_0` : null);
    a0.type = a1.type = a2.type = Type.Goldilocks;
    return this.ef(a0, a1, a2, name);
  }

  /** Canonicalize `PackedEF` (each 17B slot mod P, re-packed) (`CANON17`). */
  pkCanon(pk, name = null) {
    const raw = this.num2bin(pk, 3 * SL);
    const [s0, r1] = this.split(raw, SL);
    const [s1, s2] = this.split(r1, SL);
    const a2 = this.mod(this.bin2num(s2), P);
    const hi1 = this.lshift(a2, SHL);
    const a1 = this.mod(this.bin2num(s1), P);
    const hi2 = this.lshift(this.add(hi1, a1), SHL);
    const a0 = this.mod(this.bin2num(s0), P);
    const out = this.add(hi2, a0, name);
    out.type = Type.PackedEF;
    return out;
  }

  /** 1-OP_MUL 42B×42B Kronecker multiplication mod X^3 - 7 + CANON17 (`MULE_PK`). */
  pkMul(aPk, bPk, name = null) {
    const prod = this.mul(aPk, bPk);
    const raw85 = this.num2bin(prod, 5 * SL);
    const [lo51, hi34] = this.split(raw85, 3 * SL);
    const hi7 = this.mul(this.bin2num(hi34), 7);
    const folded = this.add(hi7, this.bin2num(lo51));
    return this.pkCanon(folded, name);
  }

  /** PackedEF squaring (`x * x` via `pkMul`). */
  pkSq(xPk, name = null) {
    return this.pkMul(xPk, xPk, name);
  }

  /** PackedEF 7th-power S-box (`x^7` in 4 `pkMul`s, `SBOX7_PK`). */
  pkSbox7(xPk, name = null) {
    const x2 = this.pkMul(xPk, xPk);
    const x3 = this.pkMul(x2, xPk);
    const x6 = this.pkMul(x3, x3);
    return this.pkMul(x6, xPk, name);
  }

  pkAdd(aPk, bPk, name = null) {
    const out = this.add(aPk, bPk, name);
    out.type = Type.PackedEF;
    return out;
  }

  pkScale(aPk, c, name = null) {
    const out = this.mul(aPk, c, name);
    out.type = Type.PackedEF;
    return out;
  }

  /** 1-OP_MUL Goldilocks3 multiplication (`MULE`). */
  efMul(a, b, name = null) {
    const aPk = this.efToPacked(a);
    const bPk = this.efToPacked(b);
    const prod = this.mul(aPk, bPk);
    const raw85 = this.num2bin(prod, 5 * SL);
    const [lo51, hi34] = this.split(raw85, 3 * SL);
    const hi7 = this.mul(this.bin2num(hi34), 7);
    const folded = this.add(hi7, this.bin2num(lo51));
    return this.packedToEF(folded, name);
  }

  efSq(a, name = null) {
    const aPk = this.efToPacked(a);
    const prod = this.mul(aPk, aPk);
    const raw85 = this.num2bin(prod, 5 * SL);
    const [lo51, hi34] = this.split(raw85, 3 * SL);
    const hi7 = this.mul(this.bin2num(hi34), 7);
    const folded = this.add(hi7, this.bin2num(lo51));
    return this.packedToEF(folded, name);
  }

  // --- Calls (OP_INVOKE or inline) ---
  /**
   * Call a declared CashIR function via `OP_INVOKE`.
   * `fnDef` is a `CashFn` created by `fn(...)`.
   */
  call(fnDef, ...args) {
    const argSlots = args.flatMap(flattenVal);
    if (argSlots.length !== fnDef.paramSlots.length) {
      throw new Error(`CashIR call ${fnDef.name}: expected ${fnDef.paramSlots.length} scalar args, got ${argSlots.length}`);
    }
    const outSlots = [];
    const results = fnDef.retTypes.map((ty, idx) => {
      const slots = Array.from({length: ty.slots}, (_, k) =>
        this._newSlot(ty === Type.Goldilocks3 ? Type.Goldilocks : ty, `${fnDef.name}_r${idx}${ty.slots > 1 ? '_' + k : ''}`),
      );
      outSlots.push(...slots);
      return this._wrap(ty, slots);
    });
    this.stmts.push({op: 'call', fnName: fnDef.name, fnDef, args: argSlots, outs: outSlots});
    return results.length === 1 ? results[0] : results;
  }

  /**
   * Inline-expand a `CashFn` directly into the current SSA builder (zero OP_INVOKE overhead,
   * and enables straight-line Lean certificate generation for composed kernels!).
   */
  inlineCall(fnDef, ...args) {
    const argSlots = args.flatMap(flattenVal);
    if (argSlots.length !== fnDef.paramSlots.length) {
      throw new Error(`CashIR inlineCall ${fnDef.name}: expected ${fnDef.paramSlots.length} scalar args, got ${argSlots.length}`);
    }
    const map = new Map();
    for (let i = 0; i < fnDef.paramSlots.length; i++) {
      map.set(fnDef.paramSlots[i].id, argSlots[i]);
    }
    const remap = (slot) => {
      const m = map.get(slot.id);
      if (!m) throw new Error(`CashIR inlineCall ${fnDef.name}: unmapped slot ${slot.name}#${slot.id}`);
      return m;
    };
    const fresh = (slot) => {
      const ns = this._newSlot(slot.type, `${fnDef.name}_${slot.name}`);
      map.set(slot.id, ns);
      return ns;
    };
    const cloneStmts = (stmts) => stmts.map((s) => {
      switch (s.op) {
        case 'constInt': return {op: 'constInt', out: fresh(s.out), value: s.value};
        case 'constBytes': return {op: 'constBytes', out: fresh(s.out), value: s.value};
        case 'add': case 'sub': case 'mul': case 'div': case 'mod':
        case 'lshift': case 'rshift': case 'max': case 'min':
        case 'eq': case 'numEq': case 'lt': case 'gt': case 'le': case 'ge':
        case 'cat': case 'num2bin':
          return {op: s.op, out: fresh(s.out), a: remap(s.a), b: remap(s.b)};
        case 'add1': case 'sub1': case 'neg': case 'not':
        case 'size': case 'bin2num': case 'sha256': case 'hash256':
          return {op: s.op, out: fresh(s.out), a: remap(s.a)};
        case 'split':
          return {op: 'split', outLo: fresh(s.outLo), outHi: fresh(s.outHi), a: remap(s.a), n: remap(s.n)};
        case 'assert':
          return {op: 'assert', cond: remap(s.cond)};
        case 'assertEq': case 'assertNumEq': case 'assertLt':
          return {op: s.op, a: remap(s.a), b: remap(s.b)};
        case 'call':
          return {op: 'call', fnName: s.fnName, fnDef: s.fnDef, args: s.args.map(remap), outs: s.outs.map(fresh)};
        default:
          throw new Error(`CashIR inlineCall: unsupported stmt op ${s.op}`);
      }
    });
    this.stmts.push(...cloneStmts(fnDef.stmts));
    const retMapped = fnDef.retSlots.map(remap);
    let pos = 0;
    const results = fnDef.retTypes.map((ty) => {
      const sl = retMapped.slice(pos, pos + ty.slots);
      pos += ty.slots;
      return this._wrap(ty, sl);
    });
    return results.length === 1 ? results[0] : results;
  }

  // --- Structured Control Flow ---
  /**
   * Structured SSA `if (cond) then ... else ...` returning typed values.
   */
  ifElse(cond, retTypes, thenFn, elseFn) {
    const sc = this._coerceInt(cond);
    const rts = Array.isArray(retTypes) ? retTypes : [retTypes];
    const tb = new Builder(`${this.fnName}$then`, this._id);
    const eb = new Builder(`${this.fnName}$else`, this._id);
    const tOut = thenFn(tb);
    const eOut = elseFn(eb);
    const tSlots = (Array.isArray(tOut) ? tOut : (tOut === undefined ? [] : [tOut])).flatMap(flattenVal);
    const eSlots = (Array.isArray(eOut) ? eOut : (eOut === undefined ? [] : [eOut])).flatMap(flattenVal);
    if (tSlots.length !== eSlots.length) {
      throw new Error(`CashIR ifElse: branch arity mismatch (${tSlots.length} vs ${eSlots.length})`);
    }
    const outSlots = [];
    const results = rts.map((ty, idx) => {
      const slots = Array.from({length: ty.slots}, (_, k) =>
        this._newSlot(ty === Type.Goldilocks3 ? Type.Goldilocks : ty, `if_r${idx}${ty.slots > 1 ? '_' + k : ''}`),
      );
      outSlots.push(...slots);
      return this._wrap(ty, slots);
    });
    this.stmts.push({
      op: 'if',
      cond: sc,
      thenStmts: tb.stmts,
      thenRets: tSlots,
      elseStmts: eb.stmts,
      elseRets: eSlots,
      outs: outSlots,
    });
    return results.length === 0 ? undefined : (results.length === 1 ? results[0] : results);
  }

  /**
   * Structured SSA `OP_BEGIN .. OP_UNTIL` loop!
   * `initList`: array of `{ name, type, init }` loop-carried variables.
   * `stepFn(lb, varsObj)`: returns `{ next: { [name]: val }, done: condSlot }`.
   * Returns an object `{ [name]: finalVal }`.
   */
  loop(initList, stepFn) {
    const lb = new Builder(`${this.fnName}$loop`, this._id);
    const initSlots = [];
    const iterSlots = [];
    const varsObj = {};
    for (const item of initList) {
      const inSl = flattenVal(item.init);
      if (inSl.length !== item.type.slots) {
        throw new Error(`CashIR loop var ${item.name}: expected ${item.type.slots} slots, got ${inSl.length}`);
      }
      initSlots.push(...inSl);
      const itSl = Array.from({length: item.type.slots}, (_, k) =>
        this._newSlot(item.type === Type.Goldilocks3 ? Type.Goldilocks : item.type,
          item.type.slots > 1 ? `${item.name}_${k}` : item.name),
      );
      iterSlots.push(...itSl);
      varsObj[item.name] = this._wrap(item.type, itSl, item.name);
    }
    const res = stepFn(lb, varsObj);
    const nextSlots = [];
    for (const item of initList) {
      const nv = res.next[item.name];
      if (nv === undefined) throw new Error(`CashIR loop: missing next value for '${item.name}'`);
      nextSlots.push(...flattenVal(nv));
    }
    const doneCond = this._coerceInt(res.done);
    const outSlots = [];
    const outObj = {};
    for (const item of initList) {
      const oSl = Array.from({length: item.type.slots}, (_, k) =>
        this._newSlot(item.type === Type.Goldilocks3 ? Type.Goldilocks : item.type,
          item.type.slots > 1 ? `${item.name}_end_${k}` : `${item.name}_end`),
      );
      outSlots.push(...oSl);
      outObj[item.name] = this._wrap(item.type, oSl, `${item.name}_end`);
    }
    this.stmts.push({
      op: 'loop',
      initVals: initSlots,
      iterVars: iterSlots,
      bodyStmts: lb.stmts,
      nextVals: nextSlots,
      doneCond,
      outs: outSlots,
    });
    return outObj;
  }

  /** Declare final return values of the function. */
  ret(...vals) {
    this.retVals = vals;
    this.retSlots = vals.flatMap(flattenVal);
  }
}

/**
 * Define a typed, named-variable CashIR SSA function!
 *
 * Example:
 *   const MULE_PK = fn('MULE_PK',
 *     [['a', Type.PackedEF], ['b', Type.PackedEF]],
 *     [Type.PackedEF],
 *     (b, {a, b: bVal}) => {
 *       b.ret(b.pkMul(a, bVal));
 *     },
 *   );
 */
export function fn(name, paramSpecs, retTypes, buildFn) {
  const b = new Builder(name);
  const paramObj = {};
  for (const [pName, pType] of paramSpecs) {
    const slots = Array.from({length: pType.slots}, (_, k) =>
      b._newSlot(pType === Type.Goldilocks3 ? Type.Goldilocks : pType,
        pType.slots > 1 ? `${pName}_${k}` : pName),
    );
    const wrapped = b._wrap(pType, slots, pName);
    b.params.push({name: pName, type: pType, val: wrapped, slots});
    b.paramSlots.push(...slots);
    paramObj[pName] = wrapped;
  }
  const rts = Array.isArray(retTypes) ? retTypes : [retTypes];
  b.retTypes = rts;
  const maybeRet = buildFn(b, paramObj);
  if (b.retSlots === null) {
    if (maybeRet !== undefined) {
      if (Array.isArray(maybeRet) && rts.length > 1) b.ret(...maybeRet);
      else b.ret(maybeRet);
    } else if (rts.length === 0) {
      b.ret();
    } else {
      throw new Error(`CashIR fn ${name}: missing b.ret(...)`);
    }
  }
  const expectedRetSlots = rts.reduce((s, t) => s + t.slots, 0);
  if (b.retSlots.length !== expectedRetSlots) {
    throw new Error(`CashIR fn ${name}: expected ${expectedRetSlots} return slots, got ${b.retSlots.length}`);
  }
  return {
    kind: 'fn',
    name,
    params: b.params,
    paramSlots: b.paramSlots,
    retTypes: rts,
    retSlots: b.retSlots,
    stmts: b.stmts,
    isStraightLine: b.stmts.every((s) => s.op !== 'loop' && s.op !== 'if' && s.op !== 'call'),
  };
}

/** Pretty-print a CashIR function in readable SSA form. */
export function formatIR(fnDef) {
  const pStr = fnDef.params.map((p) => `${p.name}: ${p.type.name}`).join(', ');
  const rStr = fnDef.retTypes.map((t) => t.name).join(', ');
  const lines = [`fn ${fnDef.name}(${pStr}) -> (${rStr}) {`];
  const nm = (s) => `${s.name}#${s.id}`;
  const fmtStmts = (stmts, ind) => {
    for (const s of stmts) {
      if (s.op === 'constInt') lines.push(`${ind}let ${nm(s.out)} = ${s.value}`);
      else if (s.op === 'constBytes') lines.push(`${ind}let ${nm(s.out)} = 0x${Buffer.from(s.value).toString('hex')}`);
      else if (s.op === 'split') lines.push(`${ind}let (${nm(s.outLo)}, ${nm(s.outHi)}) = split(${nm(s.a)}, ${nm(s.n)})`);
      else if (s.op === 'assert') lines.push(`${ind}assert(${nm(s.cond)})`);
      else if (s.op === 'assertEq' || s.op === 'assertNumEq' || s.op === 'assertLt') lines.push(`${ind}${s.op}(${nm(s.a)}, ${nm(s.b)})`);
      else if (s.op === 'call') lines.push(`${ind}let (${s.outs.map(nm).join(', ')}) = call ${s.fnName}(${s.args.map(nm).join(', ')})`);
      else if (s.op === 'loop') {
        lines.push(`${ind}loop (${s.iterVars.map((v, i) => `${nm(v)} = ${nm(s.initVals[i])}`).join(', ')}) {`);
        fmtStmts(s.bodyStmts, ind + '  ');
        lines.push(`${ind}} next (${s.nextVals.map(nm).join(', ')}) until ${nm(s.doneCond)} -> (${s.outs.map(nm).join(', ')})`);
      } else if (s.op === 'if') {
        lines.push(`${ind}if (${nm(s.cond)}) {`);
        fmtStmts(s.thenStmts, ind + '  ');
        lines.push(`${ind}} else {`);
        fmtStmts(s.elseStmts, ind + '  ');
        lines.push(`${ind}} -> (${s.outs.map(nm).join(', ')})`);
      } else if (s.b !== undefined) {
        lines.push(`${ind}let ${nm(s.out)} = ${s.op}(${nm(s.a)}, ${nm(s.b)})`);
      } else {
        lines.push(`${ind}let ${nm(s.out)} = ${s.op}(${nm(s.a)})`);
      }
    }
  };
  fmtStmts(fnDef.stmts, '  ');
  lines.push(`  ret (${fnDef.retSlots.map(nm).join(', ')})`);
  lines.push('}');
  return lines.join('\n');
}
