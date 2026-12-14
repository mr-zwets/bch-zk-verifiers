// CashIR Automatic Lean 4 Proof-Certificate Emitter
// Targets `zk-verifier-bench/formal/cashvm/CashVM/` via `CashIRPrelude`.
// Emits 100% zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4 proofs
// directly from compiled straight-line CashIR functions!
import {P, P2, P_PACKED} from './asm.mjs';
import {Type} from './ir.mjs';

const OP_TO_LEAN = {
  DUP: '.opDup', '2DUP': '.op2Dup', '3DUP': '.op3Dup',
  DROP: '.opDrop', '2DROP': '.op2Drop', NIP: '.opNip',
  SWAP: '.opSwap', OVER: '.opOver', TUCK: '.opTuck', ROT: '.opRot',
  PICK: '.opPick', ROLL: '.opRoll',
  TOALTSTACK: '.opToAltStack', FROMALTSTACK: '.opFromAltStack',
  ADD: '.opAdd', SUB: '.opSub', MUL: '.opMul', DIV: '.opDiv', MOD: '.opMod',
  '1ADD': '.op1Add', '1SUB': '.op1Sub', NEGATE: '.opNegate', NOT: '.opNot',
  MAX: '.opMax', MIN: '.opMin',
  LESSTHAN: '.opLessThan', GREATERTHAN: '.opGreaterThan',
  LESSTHANOREQUAL: '.opLessThanOrEqual', GREATERTHANOREQUAL: '.opGreaterThanOrEqual',
  LSHIFTNUM: '.opLShiftNum', RSHIFTNUM: '.opRShiftNum',
  CAT: '.opCat', SPLIT: '.opSplit', SIZE: '.opSize',
  NUM2BIN: '.opNum2Bin', BIN2NUM: '.opBin2Num',
  EQUAL: '.opEqual', EQUALVERIFY: '.opEqualVerify',
  NUMEQUAL: '.opNumEqual', NUMEQUALVERIFY: '.opNumEqualVerify',
  VERIFY: '.opVerify', SHA256: '.opSha256', HASH256: '.opHash256',
};

const P3_PACKED = 3n * P_PACKED;

export function opToLean(op) {
  if (typeof op === 'number' || typeof op === 'bigint') {
    const v = BigInt(op);
    if (v === -1n) return '.op1Negate';
    if (v >= 1n && v <= 16n) return `.opSmallInt ${v}`;
    if (v === P) return 'pushIntOp P';
    if (v === P2) return 'pushIntOp P2';
    if (v === P_PACKED) return 'pushIntOp (P * (1 + B17 + B17 * B17))';
    if (v === P3_PACKED) return 'pushIntOp (3 * (P * (1 + B17 + B17 * B17)))';
    if (v >= 0n) return `pushIntOp (Int.ofNat ${v})`;
    return `pushIntOp (${v})`;
  }
  if (op instanceof Uint8Array) {
    if (op.length === 1 && op[0] === 0) return 'pushBytesOp zeroByte';
    const bytes = [...op].map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(', ');
    return `pushBytesOp (ByteArray.mk #[${bytes}])`;
  }
  if (typeof op === 'string') {
    const leanOp = OP_TO_LEAN[op];
    if (!leanOp) throw new Error(`emit-lean: unsupported straight-line opcode '${op}'`);
    return leanOp;
  }
  throw new Error(`emit-lean: bad opcode ${String(op)}`);
}

const ident = (s) => s.replace(/[^A-Za-z0-9_]/g, '_');

/**
 * Emit a complete, zero-`sorry` Lean 4 proof certificate for a compiled straight-line CashIR function!
 *
 * Returns `{ leanSource, opsDefName, thmName, specSummary }`.
 */
export function emitLeanCert(compiled, opts = {}) {
  const {name, ir, ops} = compiled;
  if (!ir.isStraightLine) {
    throw new Error(`emitLeanCert(${name}): function is not straight-line (contains loop/if/call)`);
  }

  const modName = ident(opts.namespace ?? `CashIR.Cert.${name}`);
  const opsDefName = `${ident(name)}Ops`;
  const thmName = `${ident(name)}_correct`;

  // 1. Build parameter declarations & initial symbolic stack (bottom -> top in CashVM, head = TOS in Lean!)
  const paramDecls = [];
  const hypDecls = [];
  const initStackLean = []; // bottom -> top (reversed when emitting Lean list!)
  const symMain = [];       // bottom -> top symbolic descriptors
  const symAlt = [];
  const proofLines = [];
  const preProofLines = [];
  let tmpCounter = 0;
  const fresh = (pfx) => `${pfx}_${tmpCounter++}`;

  for (const p of ir.params) {
    const pn = ident(p.name);
    if (p.type === Type.PackedEF) {
      paramDecls.push(`(${pn} : EF3)`);
      hypDecls.push(`(h_${pn} : ${pn}.Canon)`);
      initStackLean.push(`encodeScriptNum (pack17 ${pn})`);
      symMain.push({kind: 'ef', ef: pn, canonHyp: `h_${pn}`, nonneg: true});
    } else if (p.type === Type.Goldilocks) {
      paramDecls.push(`(${pn} : Int)`);
      hypDecls.push(`(h_${pn}_lo : 0 ≤ ${pn}) (h_${pn}_hi : ${pn} < P)`);
      initStackLean.push(`encodeScriptNum ${pn}`);
      symMain.push({
        kind: 'int',
        expr: pn,
        nonneg: true,
        glBound: true,
        loHyp: `h_${pn}_lo`,
        hiHyp: `h_${pn}_hi`,
      });
    } else if (p.type === Type.Int) {
      paramDecls.push(`(${pn} : Int)`);
      initStackLean.push(`encodeScriptNum ${pn}`);
      symMain.push({kind: 'int', expr: pn, nonneg: false});
    } else if (p.type === Type.Goldilocks3) {
      paramDecls.push(`(${pn} : EF3)`);
      hypDecls.push(`(h_${pn} : ${pn}.Canon)`);
      initStackLean.push(`encodeScriptNum ${pn}.c0`, `encodeScriptNum ${pn}.c1`, `encodeScriptNum ${pn}.c2`);
      symMain.push(
        {kind: 'int', expr: `${pn}.c0`, nonneg: true, glBound: true, loHyp: `h_${pn}.1.1`, hiHyp: `h_${pn}.1.2`},
        {kind: 'int', expr: `${pn}.c1`, nonneg: true, glBound: true, loHyp: `h_${pn}.2.1.1`, hiHyp: `h_${pn}.2.1.2`},
        {kind: 'int', expr: `${pn}.c2`, nonneg: true, glBound: true, loHyp: `h_${pn}.2.2.1`, hiHyp: `h_${pn}.2.2.2`},
      );
    } else if (p.type === Type.Bytes24) {
      paramDecls.push(`(${pn} : ByteArray)`);
      hypDecls.push(`(h_${pn}_sz : ${pn}.size = 24)`);
      // If function contains an assertLt/VERIFY (like UNP_EF), add canonical lane hypotheses!
      const hasVerify = ops.includes('VERIFY');
      if (hasVerify) {
        hypDecls.push(
          `(h_${pn}_c0 : Int.ofNat (decodeNatLE (${pn}.extract 0 8).data.toList) < P)`,
          `(h_${pn}_c1 : Int.ofNat (decodeNatLE (${pn}.extract 8 16).data.toList) < P)`,
          `(h_${pn}_c2 : Int.ofNat (decodeNatLE (${pn}.extract 16 24).data.toList) < P)`,
        );
      }
      initStackLean.push(pn);
      symMain.push({kind: 'bytes', expr: pn, size: 24, sizeHyp: `h_${pn}_sz`, rootBytes: pn, offset: 0});
    } else if (p.type === Type.Bytes8) {
      paramDecls.push(`(${pn} : ByteArray)`);
      hypDecls.push(`(h_${pn}_sz : ${pn}.size = 8)`);
      if (ops.includes('VERIFY')) {
        hypDecls.push(`(h_${pn}_c0 : Int.ofNat (decodeNatLE ${pn}.data.toList) < P)`);
      }
      initStackLean.push(pn);
      symMain.push({kind: 'bytes', expr: pn, size: 8, sizeHyp: `h_${pn}_sz`, rootBytes: pn, offset: 0});
    } else if (p.type === Type.Bytes32 || p.type === Type.Bytes) {
      paramDecls.push(`(${pn} : ByteArray)`);
      initStackLean.push(pn);
      symMain.push({kind: 'bytes', expr: pn});
    } else {
      throw new Error(`emit-lean: unsupported param type ${p.type.name}`);
    }
  }

  // Helper to get the Lean integer expression of a numeric stack item
  const intExprOf = (item) => {
    if (item.kind === 'ef') return `pack17 ${item.ef}`;
    if (item.kind === 'efLin') return `pack17 ⟨${item.c0}, ${item.c1}, ${item.c2}⟩`;
    if (item.kind === 'efProd') return `pack17 ${item.a} * pack17 ${item.b}`;
    if (item.kind === 'int') return item.expr;
    throw new Error(`emit-lean: expected int-like item, got ${item.kind}`);
  };

  // Helper to convert an ef or efLin to lane expressions [c0, c1, c2] + upper/lower bound metadata
  const asLanes = (item) => {
    if (item.kind === 'ef') {
      return {
        c0: `${item.ef}.c0`, c1: `${item.ef}.c1`, c2: `${item.ef}.c2`,
        boundHyps: [item.canonHyp],
        maxP: 1, minP: 0,
      };
    }
    if (item.kind === 'efLin') {
      return {
        c0: item.c0, c1: item.c1, c2: item.c2,
        boundHyps: item.boundHyps ?? [],
        maxP: item.maxP ?? 100, minP: item.minP ?? 0,
      };
    }
    throw new Error(`emit-lean: cannot view ${item.kind} as 3 packed lanes`);
  };

  // Emit `rw [exec_...]` step-by-step across `ops`!
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i];

    // --- Literals ---
    if (typeof op === 'number' || typeof op === 'bigint') {
      const v = BigInt(op);
      if (v === -1n) {
        proofLines.push(`  rw [exec_1negate]`);
        symMain.push({kind: 'int', expr: '(-1 : Int)', constVal: -1n, nonneg: false});
      } else if (v >= 1n && v <= 16n) {
        proofLines.push(`  rw [exec_smallInt]`);
        symMain.push({kind: 'int', expr: `Int.ofNat ${v}`, constVal: v, nonneg: true});
      } else if (v === P) {
        proofLines.push(`  rw [exec_pushInt]`);
        symMain.push({kind: 'int', expr: 'P', constVal: P, nonneg: true});
      } else if (v === P2) {
        proofLines.push(`  rw [exec_pushInt]`);
        symMain.push({kind: 'int', expr: 'P2', constVal: P2, nonneg: true});
      } else if (v === P3_PACKED) {
        proofLines.push(`  rw [exec_pushInt, pack17_3P]`);
        symMain.push({
          kind: 'efLin',
          c0: '3 * P', c1: '3 * P', c2: '3 * P',
          constVal: P3_PACKED, boundHyps: [], maxP: 3, minP: 3,
        });
      } else if (v >= 0n) {
        proofLines.push(`  rw [exec_pushInt]`);
        symMain.push({kind: 'int', expr: `(${v} : Int)`, constVal: v, nonneg: true});
      } else {
        proofLines.push(`  rw [exec_pushInt]`);
        symMain.push({kind: 'int', expr: `(${v} : Int)`, constVal: v, nonneg: false});
      }
      continue;
    }

    if (op instanceof Uint8Array) {
      proofLines.push(`  rw [exec_pushBytes]`);
      if (op.length === 1 && op[0] === 0) {
        symMain.push({kind: 'bytes', expr: 'zeroByte', isZeroByte: true, size: 1});
      } else {
        symMain.push({kind: 'bytes', expr: `ByteArray.mk #[${[...op].join(', ')}]`, size: op.length});
      }
      continue;
    }

    // --- Pure stack manipulation ---
    if (op === 'DUP') {
      proofLines.push(`  rw [exec_dup]`);
      symMain.push({...symMain[symMain.length - 1]});
      continue;
    }
    if (op === '2DUP') {
      proofLines.push(`  rw [exec_2dup]`);
      const a = symMain[symMain.length - 2], b = symMain[symMain.length - 1];
      symMain.push({...a}, {...b});
      continue;
    }
    if (op === 'DROP') {
      proofLines.push(`  rw [exec_drop]`);
      symMain.pop();
      continue;
    }
    if (op === '2DROP') {
      proofLines.push(`  rw [exec_2drop]`);
      symMain.pop(); symMain.pop();
      continue;
    }
    if (op === 'NIP') {
      proofLines.push(`  rw [exec_nip]`);
      symMain.splice(symMain.length - 2, 1);
      continue;
    }
    if (op === 'SWAP') {
      proofLines.push(`  rw [exec_swap]`);
      const n = symMain.length;
      [symMain[n - 2], symMain[n - 1]] = [symMain[n - 1], symMain[n - 2]];
      continue;
    }
    if (op === 'OVER') {
      proofLines.push(`  rw [exec_over]`);
      symMain.push({...symMain[symMain.length - 2]});
      continue;
    }
    if (op === 'TUCK') {
      proofLines.push(`  rw [exec_tuck]`);
      const top = symMain[symMain.length - 1];
      symMain.splice(symMain.length - 2, 0, {...top});
      continue;
    }
    if (op === 'ROT') {
      proofLines.push(`  rw [exec_rot]`);
      const n = symMain.length;
      const x = symMain[n - 3];
      symMain[n - 3] = symMain[n - 2];
      symMain[n - 2] = symMain[n - 1];
      symMain[n - 1] = x;
      continue;
    }
    if (op === 'TOALTSTACK') {
      proofLines.push(`  rw [exec_toAlt]`);
      symAlt.push(symMain.pop());
      continue;
    }
    if (op === 'FROMALTSTACK') {
      proofLines.push(`  rw [exec_fromAlt]`);
      symMain.push(symAlt.pop());
      continue;
    }
    if (op === 'PICK') {
      const idxItem = symMain.pop();
      const d = Number(idxItem.constVal);
      proofLines.push(`  rw [exec_pick (n := ${d}) (hget := rfl)]`);
      symMain.push({...symMain[symMain.length - 1 - d]});
      continue;
    }
    if (op === 'ROLL') {
      const idxItem = symMain.pop();
      const d = Number(idxItem.constVal);
      proofLines.push(`  rw [exec_roll (n := ${d}) (hrem := rfl)]`);
      const idx = symMain.length - 1 - d;
      const [x] = symMain.splice(idx, 1);
      symMain.push(x);
      continue;
    }

    // --- Arithmetic ---
    if (op === 'ADD') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_add]`);

      // Case 1: PackedEF + PackedEF (ef or efLin)
      if ((a.kind === 'ef' || a.kind === 'efLin') && (b.kind === 'ef' || b.kind === 'efLin')) {
        proofLines.push(`  rw [pack17_add]`);
        const la = asLanes(a), lb = asLanes(b);
        symMain.push({
          kind: 'efLin',
          c0: `(${la.c0} + ${lb.c0})`,
          c1: `(${la.c1} + ${lb.c1})`,
          c2: `(${la.c2} + ${lb.c2})`,
          boundHyps: [...new Set([...la.boundHyps, ...lb.boundHyps])],
          maxP: la.maxP + lb.maxP,
          minP: la.minP + lb.minP,
        });
        continue;
      }

      // Case 2: Kronecker fold7: pack17 ⟨c0, c1, c2⟩ + (c3 + c4 * B17) * 7 (either order!)
      if (a.kind === 'krLo' && b.kind === 'krHi7') {
        proofLines.push(`  rw [kronecker_fold7]`);
        symMain.push({
          kind: 'efLin',
          c0: `(${a.c0} + 7 * ${b.c3})`,
          c1: `(${a.c1} + 7 * ${b.c4})`,
          c2: a.c2,
          exactBoundHyps: b.exactBoundHyps,
          fromMul: b.fromMul,
        });
        continue;
      }
      if (a.kind === 'krHi7' && b.kind === 'krLo') {
        proofLines.push(`  rw [kronecker_fold7_comm]`);
        symMain.push({
          kind: 'efLin',
          c0: `(${b.c0} + 7 * ${a.c3})`,
          c1: `(${b.c1} + 7 * ${a.c4})`,
          c2: b.c2,
          exactBoundHyps: a.exactBoundHyps,
          fromMul: a.fromMul,
        });
        continue;
      }

      // Case 3: PackedEF + base Goldilocks constant (e.g. x + rc in Poseidon2!)
      if ((a.kind === 'ef' || a.kind === 'efLin') && b.kind === 'int') {
        proofLines.push(`  rw [pack17_add_base]`);
        const la = asLanes(a);
        symMain.push({
          kind: 'efLin',
          c0: `(${la.c0} + ${b.expr})`,
          c1: la.c1,
          c2: la.c2,
          boundHyps: la.boundHyps,
          maxP: la.maxP + 1,
          minP: la.minP,
        });
        continue;
      }
      if (a.kind === 'int' && (b.kind === 'ef' || b.kind === 'efLin')) {
        proofLines.push(`  rw [Int.add_comm (${a.expr}), pack17_add_base]`);
        const lb = asLanes(b);
        symMain.push({
          kind: 'efLin',
          c0: `(${lb.c0} + ${a.expr})`,
          c1: lb.c1,
          c2: lb.c2,
          boundHyps: lb.boundHyps,
          maxP: lb.maxP + 1,
          minP: lb.minP,
        });
        continue;
      }

      // Case 4: Kronecker 3-lane repack step 1: r2 * 2^136 + r1 (either order!)
      if (a.kind === 'sh136' && b.kind === 'int') {
        symMain.push({kind: 'sh136_1', r2: a.val, r1: b.expr, order: 'lr', r2Canon: a.valCanon, r1Canon: b.modP, expr: `(${a.expr} + ${b.expr})`});
        continue;
      }
      if (a.kind === 'int' && b.kind === 'sh136') {
        symMain.push({kind: 'sh136_1', r2: b.val, r1: a.expr, order: 'rl', r2Canon: b.valCanon, r1Canon: a.modP, expr: `(${a.expr} + ${b.expr})`});
        continue;
      }

      // Case 5: Kronecker 3-lane repack step 2: (r2 * 2^136 + r1) * 2^136 + r0 (either order!) -> binds fresh canonical EF3!
      if ((a.kind === 'sh136_2' && b.kind === 'int') || (a.kind === 'int' && b.kind === 'sh136_2')) {
        const sh = a.kind === 'sh136_2' ? a : b;
        const r0Item = a.kind === 'sh136_2' ? b : a;
        const outerLR = a.kind === 'sh136_2';
        const repackLemma = outerLR
          ? (sh.order === 'lr' ? 'pack17_repack_lshift' : 'pack17_repack_comm1')
          : (sh.order === 'lr' ? 'pack17_repack_comm2' : 'pack17_repack_comm12');
        const efVar = fresh('ef');
        const hCan = `h_${efVar}`;
        const hDef = `hdef_${efVar}`;
        proofLines.push(`  rw [${repackLemma}]`);
        if (r0Item.fromMul) {
          const {a: ma, b: mb} = r0Item.fromMul;
          proofLines.push(`  let ${efVar} : EF3 := efMul ${ma} ${mb}`);
          proofLines.push(`  have ${hCan} : ${efVar}.Canon := efMul_canon ${ma} ${mb}`);
          proofLines.push(`  have ${hDef} : pack17 ⟨${r0Item.expr}, ${sh.r1}, ${sh.r2}⟩ = pack17 ${efVar} := rfl`);
          proofLines.push(`  rw [${hDef}]`);
        } else {
          proofLines.push(`  let ${efVar} : EF3 := ⟨${r0Item.expr}, ${sh.r1}, ${sh.r2}⟩`);
          proofLines.push(`  have ${hCan} : ${efVar}.Canon := by`);
          proofLines.push(`    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩`);
          proofLines.push(`  have ${hDef} : pack17 ⟨${r0Item.expr}, ${sh.r1}, ${sh.r2}⟩ = pack17 ${efVar} := rfl`);
          proofLines.push(`  rw [${hDef}]`);
        }
        symMain.push({kind: 'ef', ef: efVar, canonHyp: hCan, nonneg: true, defLanes: [r0Item.expr, sh.r1, sh.r2]});
        continue;
      }

      // Generic int ADD
      const nonneg = Boolean((a.nonneg && b.nonneg) || (b.constVal === P && a.nonneg === false && a.geNegP));
      symMain.push({kind: 'int', expr: `(${a.expr} + ${b.expr})`, nonneg});
      continue;
    }

    if (op === 'SUB') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_sub]`);
      if ((a.kind === 'ef' || a.kind === 'efLin') && (b.kind === 'ef' || b.kind === 'efLin')) {
        proofLines.push(`  rw [pack17_sub]`);
        const la = asLanes(a), lb = asLanes(b);
        symMain.push({
          kind: 'efLin',
          c0: `(${la.c0} - ${lb.c0})`,
          c1: `(${la.c1} - ${lb.c1})`,
          c2: `(${la.c2} - ${lb.c2})`,
          boundHyps: [...new Set([...la.boundHyps, ...lb.boundHyps])],
          maxP: la.maxP - lb.minP,
          minP: la.minP - lb.maxP,
        });
        continue;
      }
      symMain.push({kind: 'int', expr: `(${a.expr} - ${b.expr})`, nonneg: false, geNegP: Boolean(a.nonneg && b.glBound)});
      continue;
    }

    if (op === 'MUL') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_mul]`);
      // Case 1: canonical PackedEF * canonical PackedEF -> efProd!
      if (a.kind === 'ef' && b.kind === 'ef') {
        symMain.push({kind: 'efProd', a: a.ef, b: b.ef, ha: a.canonHyp, hb: b.canonHyp});
        continue;
      }
      // Case 2: krHi * 7 (or 7 * krHi) -> krHi7!
      if (a.kind === 'krHi' && b.constVal === 7n) {
        symMain.push({kind: 'krHi7', c3: a.c3, c4: a.c4, exactBoundHyps: a.exactBoundHyps, fromMul: a.fromMul});
        continue;
      }
      if (a.constVal === 7n && b.kind === 'krHi') {
        proofLines.push(`  rw [Int.mul_comm (Int.ofNat 7)]`);
        symMain.push({kind: 'krHi7', c3: b.c3, c4: b.c4, exactBoundHyps: b.exactBoundHyps, fromMul: b.fromMul});
        continue;
      }
      // Case 3: PackedEF * small scalar
      if ((a.kind === 'ef' || a.kind === 'efLin') && b.kind === 'int' && b.constVal !== undefined) {
        proofLines.push(`  rw [pack17_mul_scalar]`);
        const la = asLanes(a);
        const k = Number(b.constVal);
        symMain.push({
          kind: 'efLin',
          c0: `(${la.c0} * ${b.expr})`,
          c1: `(${la.c1} * ${b.expr})`,
          c2: `(${la.c2} * ${b.expr})`,
          boundHyps: la.boundHyps,
          maxP: la.maxP * k,
          minP: la.minP * k,
        });
        continue;
      }
      symMain.push({kind: 'int', expr: `(${a.expr} * ${b.expr})`, nonneg: Boolean(a.nonneg && b.nonneg)});
      continue;
    }

    if (op === 'MOD') {
      const b = symMain.pop();
      const a = symMain.pop();
      if (b.constVal !== P) throw new Error(`emit-lean: MOD only supported with P, got ${b.expr}`);
      proofLines.push(`  rw [exec_mod (hb := P_ne_zero)]`);
      if (a.nonnegHyp) {
        proofLines.push(`  rw [tmod_P_eq _ ${a.nonnegHyp}]`);
      } else {
        const hnn = fresh('hnn');
        proofLines.push(`  have ${hnn} : 0 ≤ ${a.expr} := by omega`);
        proofLines.push(`  rw [tmod_P_eq _ ${hnn}]`);
      }
      symMain.push({kind: 'int', expr: `(${a.expr} % P)`, nonneg: true, modP: true, glBound: true, fromMul: a.fromMul});
      continue;
    }

    if (op === 'LSHIFTNUM') {
      const sItem = symMain.pop();
      const xItem = symMain.pop();
      const s = Number(sItem.constVal);
      proofLines.push(`  rw [exec_lshiftnum]`);
      if (s === 136 && xItem.kind === 'int') {
        symMain.push({kind: 'sh136', val: xItem.expr, valCanon: xItem.modP, expr: `(${xItem.expr} * Int.ofNat (2 ^ 136))`});
        continue;
      }
      if (s === 136 && xItem.kind === 'sh136_1') {
        symMain.push({kind: 'sh136_2', r2: xItem.r2, r1: xItem.r1, order: xItem.order, expr: `(${xItem.expr} * Int.ofNat (2 ^ 136))`});
        continue;
      }
      const nonneg = xItem.nonneg;
      const hnn = nonneg ? fresh('hsh_nn') : null;
      if (hnn) {
        proofLines.push(`  have ${hnn} : 0 ≤ ${xItem.expr} * Int.ofNat (2 ^ ${s}) := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)`);
      }
      symMain.push({kind: 'int', expr: `(${xItem.expr} * Int.ofNat (2 ^ ${s}))`, nonneg, nonnegHyp: hnn});
      continue;
    }

    if (op === 'MAX') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_max]`);
      symMain.push({
        kind: 'int',
        expr: `(if ${a.expr} > ${b.expr} then ${a.expr} else ${b.expr})`,
        nonneg: Boolean(a.nonneg && b.nonneg),
        maxComponents: [...(a.maxComponents ?? [a.expr]), ...(b.maxComponents ?? [b.expr])],
      });
      continue;
    }

    if (op === 'LESSTHAN') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_lt]`);
      symMain.push({kind: 'bool', lhs: a, rhs: b, expr: `(${a.expr} < ${b.expr})`});
      continue;
    }

    if (op === 'VERIFY') {
      const cond = symMain.pop();
      const hb = fresh('hver');
      proofLines.push(`  have ${hb} : decide ${cond.expr} = true := by`);
      proofLines.push(`    apply decide_eq_true`);
      if (cond.lhs && cond.lhs.maxComponents && cond.lhs.maxComponents.length > 1) {
        const splits = Array(cond.lhs.maxComponents.length - 1).fill('split').join(' <;> ');
        proofLines.push(`    ${splits} <;> omega`);
      } else {
        proofLines.push(`    omega`);
      }
      proofLines.push(`  rw [exec_verify_true (hb := ${hb})]`);
      continue;
    }

    if (op === 'CAT') {
      const b = symMain.pop();
      const a = symMain.pop();
      proofLines.push(`  rw [exec_cat]`);
      symMain.push({
        kind: 'bytes',
        expr: `(${a.expr} ++ ${b.expr})`,
        isAppendZero: Boolean(b.isZeroByte),
        innerBytes: b.isZeroByte ? a : null,
      });
      continue;
    }

    if (op === 'BIN2NUM') {
      const item = symMain.pop();
      proofLines.push(`  rw [exec_bin2num]`);
      if (item.isAppendZero && item.innerBytes) {
        proofLines.push(`  rw [decodeScriptNum_append_zero]`);
        symMain.push({
          kind: 'int',
          expr: `Int.ofNat (decodeNatLE ${item.innerBytes.expr}.data.toList)`,
          nonneg: true,
          nonnegHyp: `(Int.ofNat_nonneg _)`,
        });
        continue;
      }
      if (item.decodeHyp) {
        proofLines.push(`  rw [${item.decodeHyp}]`);
        if (item.kind === 'krLoBytes') {
          symMain.push({kind: 'krLo', c0: item.c0, c1: item.c1, c2: item.c2});
        } else if (item.kind === 'krHiBytes') {
          symMain.push({kind: 'krHi', c3: item.c3, c4: item.c4, exactBoundHyps: item.exactBoundHyps, fromMul: item.fromMul});
        } else if (item.kind === 'krLaneBytes') {
          symMain.push({kind: 'int', expr: item.laneExpr, nonneg: true, nonnegHyp: item.nonnegHyp, fromMul: item.fromMul});
        } else {
          symMain.push({kind: 'int', expr: item.decodedExpr, nonneg: Boolean(item.nonneg)});
        }
        continue;
      }
      symMain.push({kind: 'int', expr: `(decodeScriptNum ${item.expr})`, nonneg: false});
      continue;
    }

    if (op === 'NUM2BIN') {
      const lenItem = symMain.pop();
      const valItem = symMain.pop();
      const len = Number(lenItem.constVal);

      if (len === 85 && valItem.kind === 'efProd') {
        const k = fresh('kmul');
        proofLines.push(`  obtain ⟨${k}_pad, ${k}_lo, ${k}_hi, ${k}_b0, ${k}_b1, ${k}_b2⟩ := kronecker5_mul_ef ${valItem.a} ${valItem.b} ${valItem.ha} ${valItem.hb}`);
        proofLines.push(`  rw [exec_num2bin_ok (hpad := ${k}_pad)]`);
        const a = valItem.a, b = valItem.b;
        symMain.push({
          kind: 'kr5Bytes',
          loLen: 51, hiLen: 34,
          loDecode: `${k}_lo`, hiDecode: `${k}_hi`,
          c0: `(${a}.c0 * ${b}.c0)`,
          c1: `(${a}.c0 * ${b}.c1 + ${a}.c1 * ${b}.c0)`,
          c2: `(${a}.c0 * ${b}.c2 + ${a}.c1 * ${b}.c1 + ${a}.c2 * ${b}.c0)`,
          c3: `(${a}.c1 * ${b}.c2 + ${a}.c2 * ${b}.c1)`,
          c4: `(${a}.c2 * ${b}.c2)`,
          exactBoundHyps: [`${k}_b0`, `${k}_b1`, `${k}_b2`],
          fromMul: {a, b},
        });
        continue;
      }

      if (len === 51 && (valItem.kind === 'efLin' || valItem.kind === 'ef')) {
        const k = fresh('k3');
        if (valItem.exactBoundHyps) {
          const [b0, b1, b2] = valItem.exactBoundHyps;
          proofLines.push(`  obtain ⟨${k}_pad, ${k}_d0, ${k}_d1, ${k}_d2⟩ := kronecker3_pad_int ${valItem.c0} ${valItem.c1} ${valItem.c2} ${b0}.1 ${b0}.2 ${b1}.1 ${b1}.2 ${b2}.1 ${b2}.2`);
          proofLines.push(`  rw [exec_num2bin_ok (hpad := ${k}_pad)]`);
          symMain.push({
            kind: 'kr3Bytes',
            c0: valItem.c0, c1: valItem.c1, c2: valItem.c2,
            d0: `${k}_d0`, d1: `${k}_d1`, d2: `${k}_d2`,
            nn0: `${b0}.1`, nn1: `${b1}.1`, nn2: `${b2}.1`,
            fromMul: valItem.fromMul,
          });
        } else {
          const la = asLanes(valItem);
          const hBound = fresh('hb');
          const hypUnfold = la.boundHyps.length > 0 ? `unfold EF3.Canon at ${la.boundHyps.join(' ')}; ` : '';
          proofLines.push(`  have ${hBound} : (0 ≤ ${la.c0} ∧ ${la.c0} < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ${la.c1} ∧ ${la.c1} < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ${la.c2} ∧ ${la.c2} < Int.ofNat (2 ^ 135)) := by`);
          proofLines.push(`    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide`);
          proofLines.push(`    ${hypUnfold}omega`);
          proofLines.push(`  obtain ⟨${k}_pad, ${k}_d0, ${k}_d1, ${k}_d2⟩ := kronecker3_pad_int ${la.c0} ${la.c1} ${la.c2} ${hBound}.1.1 ${hBound}.1.2 ${hBound}.2.1.1 ${hBound}.2.1.2 ${hBound}.2.2.1 ${hBound}.2.2.2`);
          proofLines.push(`  rw [exec_num2bin_ok (hpad := ${k}_pad)]`);
          symMain.push({
            kind: 'kr3Bytes',
            c0: la.c0, c1: la.c1, c2: la.c2,
            d0: `${k}_d0`, d1: `${k}_d1`, d2: `${k}_d2`,
            nn0: `${hBound}.1.1`, nn1: `${hBound}.2.1.1`, nn2: `${hBound}.2.2.1`,
          });
        }
        continue;
      }

      throw new Error(`emit-lean: unsupported NUM2BIN len=${len} on kind=${valItem.kind}`);
    }

    if (op === 'SPLIT') {
      const kItem = symMain.pop();
      const bItem = symMain.pop();
      const k = Number(kItem.constVal);

      // Case 1: Splitting kr5Bytes (85B = 51B ++ 34B) at k = 51
      if (bItem.kind === 'kr5Bytes' && k === 51) {
        proofLines.push(`  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]`);
        // Note: SPLIT pushes lo first, then hi on TOS!
        symMain.push({
          kind: 'krLoBytes', decodeHyp: bItem.loDecode,
          c0: bItem.c0, c1: bItem.c1, c2: bItem.c2,
        });
        symMain.push({
          kind: 'krHiBytes', decodeHyp: bItem.hiDecode,
          c3: bItem.c3, c4: bItem.c4,
          exactBoundHyps: bItem.exactBoundHyps,
          fromMul: bItem.fromMul,
        });
        continue;
      }

      // Case 2: Splitting kr3Bytes (51B = 17B ++ 17B ++ 17B) at k = 17
      if (bItem.kind === 'kr3Bytes' && k === 17) {
        proofLines.push(`  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]`);
        symMain.push({kind: 'krLaneBytes', decodeHyp: bItem.d0, laneExpr: bItem.c0, nonnegHyp: bItem.nn0, fromMul: bItem.fromMul});
        symMain.push({
          kind: 'kr2Bytes',
          c1: bItem.c1, c2: bItem.c2,
          d1: bItem.d1, d2: bItem.d2,
          nn1: bItem.nn1, nn2: bItem.nn2,
        });
        continue;
      }

      // Case 3: Splitting kr2Bytes (34B = 17B ++ 17B) at k = 17
      if (bItem.kind === 'kr2Bytes' && k === 17) {
        proofLines.push(`  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]`);
        symMain.push({kind: 'krLaneBytes', decodeHyp: bItem.d1, laneExpr: bItem.c1, nonnegHyp: bItem.nn1});
        symMain.push({kind: 'krLaneBytes', decodeHyp: bItem.d2, laneExpr: bItem.c2, nonnegHyp: bItem.nn2});
        continue;
      }

      // Case 4: Fixed-size ByteArray split (e.g. 24B -> 8B + 16B -> 8B + 8B in UNP_EF!)
      if (bItem.kind === 'bytes' && bItem.size !== undefined) {
        const hiSize = bItem.size - k;
        const loStart = bItem.offset;
        const loEnd = bItem.offset + k;
        const hiEnd = bItem.offset + bItem.size;
        const root = bItem.rootBytes;
        const hsz = fresh('hsz');
        if (bItem.sizeHyp) {
          proofLines.push(`  rw [exec_split (hk := by rw [${bItem.sizeHyp}]; decide), ${bItem.sizeHyp}]`);
        } else {
          proofLines.push(`  have ${hsz} : ${bItem.expr}.size = ${bItem.size} := by rw [ba_size_extract ${root} ${loStart} ${hiEnd} (by decide), h_${root}_sz]; decide`);
          proofLines.push(`  rw [exec_split (hk := by rw [${hsz}]; decide), ${hsz}]`);
          const hlo = fresh('hlo');
          const hhi = fresh('hhi');
          proofLines.push(`  have ${hlo} : (${root}.extract ${loStart} ${hiEnd}).extract 0 ${k} = ${root}.extract ${loStart} ${loEnd} := by simpa using ba_extract_extract ${root} ${loStart} ${hiEnd} 0 ${k} (by decide) (by decide)`);
          proofLines.push(`  have ${hhi} : (${root}.extract ${loStart} ${hiEnd}).extract ${k} ${bItem.size} = ${root}.extract ${loEnd} ${hiEnd} := by simpa using ba_extract_extract ${root} ${loStart} ${hiEnd} ${k} ${hiSize} (by decide) (by decide)`);
          proofLines.push(`  rw [${hlo}, ${hhi}]`);
        }
        symMain.push({kind: 'bytes', expr: `(${root}.extract ${loStart} ${loEnd})`, size: k, rootBytes: root, offset: loStart});
        symMain.push({kind: 'bytes', expr: `(${root}.extract ${loEnd} ${hiEnd})`, size: hiSize, rootBytes: root, offset: loEnd});
        continue;
      }

      throw new Error(`emit-lean: unsupported SPLIT k=${k} on kind=${bItem.kind}`);
    }

    if (op === 'SHA256') {
      const a = symMain.pop();
      proofLines.push(`  rw [exec_sha256]`);
      symMain.push({kind: 'bytes', expr: `(Sha256.sha256 ${a.expr})`, size: 32});
      continue;
    }

    throw new Error(`emit-lean: unhandled opcode '${op}' at index ${i}`);
  }

  // Final stack expression (reversed: head = TOS!)
  const finalStackExprs = symMain.map((item) => {
    if (item.kind === 'bytes') return item.expr;
    return `encodeScriptNum (${intExprOf(item)})`;
  });

  // Build mathematical expected stack if opts.expectedStackLean is supplied, else derive directly from SSA output!
  const initStackList = [...initStackLean].reverse().concat(['rest']).join(' :: ');
  const expectedStackList = opts.expectedStackLean
    ? opts.expectedStackLean
    : [...finalStackExprs].reverse().concat(['rest']).join(' :: ');

  // Format ops array cleanly
  const leanOpsList = ops.map(opToLean);
  const opsRows = [];
  for (let i = 0; i < leanOpsList.length; i += 6) {
    opsRows.push('  ' + leanOpsList.slice(i, i + 6).join(', '));
  }

  // Close proof
  const closingLines = opts.closingTactics
    ? opts.closingTactics
    : ['  exact ⟨rfl, rfl, rfl⟩'];

  const finalStackList = [...finalStackExprs].reverse().concat(['rest']).join(' :: ');
  const singleCopyMode = opts.singleCopy ?? (ops.length > 200);

  let proofBody;
  if (singleCopyMode) {
    // For large kernels (200-1000+ ops), step ONE copy of `execStraight` via `suffices` / `obtain`
    // (3x-5x faster in Lean 4 kernel!)
    proofBody = `  dsimp only
  rw [evalOps_eq_execStraight ${opsDefName} _ tx idx fuel hfuel (by simp only [${opsDefName}, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize ${opsDefName}.toArray = opsArr
  suffices hExec : ∃ ipEnd, execStraight ${opsDefName} (mkSt opsArr 0 [] tx idx 0 (${initStackList}) []) =
      mkSt opsArr 0 [] tx idx ipEnd (${expectedStackList}) [] by
    obtain ⟨ipEnd, hEq⟩ := hExec
    rw [hEq]; exact ⟨rfl, rfl, rfl⟩
  unfold ${opsDefName}
${preProofLines.join('\n')}${preProofLines.length ? '\n' : ''}${proofLines.join('\n')}
  rw [exec_nil]
${closingLines.join('\n')}`;
  } else {
    proofBody = `  dsimp only
  rw [evalOps_eq_execStraight ${opsDefName} _ tx idx fuel hfuel (by simp only [${opsDefName}, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize ${opsDefName}.toArray = opsArr
  unfold ${opsDefName}
${preProofLines.join('\n')}${preProofLines.length ? '\n' : ''}${proofLines.join('\n')}
  rw [exec_nil]
${closingLines.join('\n')}`;
  }

  const leanSource = `import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: \`${name}\`

Generated automatically by \`CashIR/src/emit-lean.mjs\`.
- Source IR: \`${name}\` (${ir.params.map((p) => `${p.name}: ${p.type.name}`).join(', ')}) -> (${ir.retTypes.map((t) => t.name).join(', ')})
- Compiled bytecode: ${compiled.stats.bytes} B (${ops.length} CashVM opcodes, ${compiled.stats.peepholeEliminated} eliminated by peephole)
- Target formalization: \`zk-verifier-bench/formal/cashvm/CashVM/\` (\`CashVM.evalOps\`)
- Guarantees: **0 \`sorry\`**, **0 custom axioms**, **0 \`native_decide\`**
-/

namespace ${modName}

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for \`${name}\` (${ops.length} opcodes, ${compiled.stats.bytes} B). -/
def ${opsDefName} : List Opcode := [
${opsRows.join(',\n')}
]

/-- Automatically certified correctness theorem for \`${name}\` over \`CashVM.evalOps\`. -/
theorem ${thmName}
    ${paramDecls.join(' ')}
    ${hypDecls.join('\n    ')}
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ ${ops.length}) :
    let st := evalOps ${opsDefName}.toArray (${initStackList}) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = ${expectedStackList} := by
${proofBody}

#print axioms ${thmName}

end ${modName}
`;

  return {
    leanSource,
    opsDefName,
    thmName,
    modName,
    opCount: ops.length,
    bytes: compiled.stats.bytes,
  };
}
