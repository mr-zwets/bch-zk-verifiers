/-
  Bls12381Foundation.lean
  Standalone, zero-sorry, zero-native_decide, zero-custom-axiom Lean 4.20.0 foundation
  for the 4-input Bare-P2S BLS12-381 Groth16 BCH-native v2 verifier (`research-bls12381-v2`).

  Covers:
    1. Exact BLS12-381 curve/field parameters (p, r, |x|, h1, cyclotomic & cofactor identities).
    2. Canonical Fp / Fr range checks, anti-aliasing, +p/+r rejection, CashVM `-0` (2^383)
       rejection under `0x00 CAT BIN2NUM`, and packed 4-bit nibble (`NB`) round-trip soundness.
    3. Fp2 = Fp[u]/(u^2 + 1) ring laws, exact Karatsuba multiplication & fast squaring.
    4. Exact algebraic soundness of the `c`-recursion affine Miller-loop formulas
       (`kAffDblCRec`, `kAffAddCRec`, `kRecoverY`) used in BLS12-381 v2.
    5. G1 curve equation (`y^2 = x^3 + 4`) and G2 sextic twist equation (`y^2 = x^3 + 4(1+u)`),
       including point-at-infinity `(0, 0)` non-membership.
    6. 4-input uniform Bare-P2S covenant & program-hash pinning theorem.
-/

namespace Bls12381V2

set_option exponentiation.threshold 512

/-! ## 1. Exact BLS12-381 Parameters -/

/-- BLS12-381 base field prime p (381 bits). -/
def p_BLS12 : Nat :=
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

/-- BLS12-381 scalar field / subgroup order r (255 bits). -/
def r_BLS12 : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- BLS12-381 seed magnitude |x| = 0xd201000000010000 (x = -|x|). -/
def x_abs : Nat := 0xd201000000010000

/-- G1 cofactor h1 = (x - 1)^2 / 3 = (|x| + 1)^2 / 3. -/
def h1_BLS12 : Nat := (x_abs + 1) * (x_abs + 1) / 3

/-- CashVM 48-byte unsigned-decoded value of `-0` (`0x00..0080` after `0x00 CAT BIN2NUM`). -/
def negZero48 : Nat := 2 ^ 383

theorem p_BLS12_pos : 0 < p_BLS12 := by decide
theorem r_BLS12_pos : 0 < r_BLS12 := by decide
theorem p_BLS12_mod_4 : p_BLS12 % 4 = 3 := by decide
theorem p_BLS12_lt_2_381 : p_BLS12 < 2 ^ 381 := by decide
theorem r_BLS12_lt_2_255 : r_BLS12 < 2 ^ 255 := by decide
theorem r_BLS12_lt_p_BLS12 : r_BLS12 < p_BLS12 := by decide
theorem r_BLS12_lt_x_abs_pow_4 : r_BLS12 < x_abs ^ 4 := by decide

/-- Exact 12th cyclotomic subgroup order: r = |x|^4 - |x|^2 + 1. -/
theorem bls12_r_eq_cyclotomic : r_BLS12 + x_abs ^ 2 = x_abs ^ 4 + 1 := by decide

/-- Exact BLS12 base prime parameterization: 3*p + 3*|x| = (|x|+1)^2 * r (since x = -|x|). -/
theorem bls12_p_eq_param : 3 * p_BLS12 + 3 * x_abs = (x_abs + 1) ^ 2 * r_BLS12 := by decide

/-- Exact G1 cofactor divisibility: 3 divides (|x| + 1)^2. -/
theorem bls12_h1_exact : 3 * h1_BLS12 = (x_abs + 1) ^ 2 := by decide

/-- Exact Frobenius / GLS eigenvalue relation: p + |x| = h1 * r. -/
theorem bls12_cofactor_relation : p_BLS12 + x_abs = h1_BLS12 * r_BLS12 := by decide

/-! ## 2. Canonical Coordinate, Scalar, `-0`, and Packed-Nibble Soundness -/

def isCanonicalFp (x : Nat) : Prop := x < p_BLS12
def isCanonicalFr (n : Nat) : Prop := n < r_BLS12

/-- Canonical Fp representatives are unique modulo p_BLS12 (zero aliasing). -/
theorem canonical_fp_unique {x y : Nat}
    (hx : isCanonicalFp x) (hy : isCanonicalFp y)
    (heq : x % p_BLS12 = y % p_BLS12) : x = y := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at heq
  exact heq

/-- Canonical Fr representatives are unique modulo r_BLS12 (zero aliasing). -/
theorem canonical_fr_unique {a b : Nat}
    (ha : isCanonicalFr a) (hb : isCanonicalFr b)
    (heq : a % r_BLS12 = b % r_BLS12) : a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  exact heq

/-- Any +p_BLS12 shifted coordinate is rejected by the canonical range check. -/
theorem plus_p_rejected (x : Nat) : ¬ isCanonicalFp (x + p_BLS12) := by
  unfold isCanonicalFp
  omega

/-- Any +r_BLS12 shifted public input scalar is rejected by the canonical range check. -/
theorem plus_r_rejected (n : Nat) : ¬ isCanonicalFr (n + r_BLS12) := by
  unfold isCanonicalFr
  omega

/-- Under `0x00 CAT BIN2NUM`, the 48-byte CashVM `-0` encoding (`00..00 80`) decodes to `2^383`,
    which strictly exceeds `p_BLS12 < 2^381` and is therefore rejected by `< p_BLS12`. -/
theorem negZero48_rejected : ¬ isCanonicalFp negZero48 := by
  unfold isCanonicalFp negZero48
  have h1 : p_BLS12 < 2 ^ 381 := p_BLS12_lt_2_381
  have h2 : 2 ^ 381 < 2 ^ 383 := by decide
  omega

/-- Packed-nibble (`NB`) encoding soundness: every byte `b < 256` uniquely unpacks into
    two canonical 4-bit GLS nibbles `n0 = b % 16 < 16` and `n1 = b / 16 < 16`. -/
theorem packed_nibble_sound (b : Nat) (hb : b < 256) :
    b % 16 < 16 ∧ b / 16 < 16 ∧ (b % 16) + 16 * (b / 16) = b := by
  refine ⟨by omega, by omega, by omega⟩

theorem packed_nibble_injective {a b : Nat}
    (h0 : a % 16 = b % 16) (h1 : a / 16 = b / 16) : a = b := by
  omega

/-- Packing two 4-bit nibbles `n0, n1 < 16` into `b = n0 + 16 * n1` round-trips cleanly. -/
theorem packed_nibble_roundtrip {n0 n1 : Nat} (h0 : n0 < 16) (h1 : n1 < 16) :
    (n0 + 16 * n1) < 256 ∧ (n0 + 16 * n1) % 16 = n0 ∧ (n0 + 16 * n1) / 16 = n1 := by
  refine ⟨by omega, by omega, by omega⟩

/-! ## 3. Fp2 = Fp[u] / (u^2 + 1) Arithmetic & Karatsuba Exactness -/

/-- Exact integer-lifted Fp2 element `c0 + c1 * u` with `u^2 = -1`. -/
@[ext]
structure Fp2 where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

namespace Fp2

def zero : Fp2 := ⟨0, 0⟩
def one  : Fp2 := ⟨1, 0⟩

def add (a b : Fp2) : Fp2 := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
def sub (a b : Fp2) : Fp2 := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
def neg (a : Fp2)   : Fp2 := ⟨-a.c0, -a.c1⟩
def scale (k : Int) (a : Fp2) : Fp2 := ⟨k * a.c0, k * a.c1⟩

/-- Schoolbook Fp2 multiplication: (a0 + a1 u)(b0 + b1 u) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) u. -/
def mul (a b : Fp2) : Fp2 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩

/-- Karatsuba Fp2 multiplication used in `F2MUL`, `kAffDblCRec`, `kDStep`, `kRecoverY`. -/
def karMul (a b : Fp2) : Fp2 :=
  let u0 := a.c0 * b.c0
  let u1 := a.c1 * b.c1
  let u2 := (a.c0 + a.c1) * (b.c0 + b.c1)
  ⟨u0 - u1, u2 - u0 - u1⟩

/-- Fast Fp2 squaring `( (a0+a1)(a0-a1), 2 a0 a1 )` used in `kAffDblCRec` and `kDStep`. -/
def fastSqr (a : Fp2) : Fp2 :=
  ⟨(a.c0 + a.c1) * (a.c0 - a.c1), 2 * (a.c0 * a.c1)⟩

/-- Congruence modulo `p_BLS12` on Fp2 coordinates. -/
def cong (a b : Fp2) : Prop :=
  (a.c0 - b.c0) % (p_BLS12 : Int) = 0 ∧ (a.c1 - b.c1) % (p_BLS12 : Int) = 0

/-- Exact identity: Karatsuba Fp2 multiplication equals schoolbook multiplication over `Int`. -/
theorem karMul_eq_mul (a b : Fp2) : karMul a b = mul a b := by
  ext <;> simp [karMul, mul]
  have h : (a.c0 + a.c1) * (b.c0 + b.c1) =
      a.c0 * b.c0 + a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

/-- Exact identity: fast Fp2 squaring equals `mul a a` over `Int`. -/
theorem fastSqr_eq_mul (a : Fp2) : fastSqr a = mul a a := by
  ext <;> simp [fastSqr, mul]
  · have h : (a.c0 + a.c1) * (a.c0 - a.c1) = a.c0 * a.c0 - a.c1 * a.c1 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a.c1 a.c0]
      omega
    exact h
  · rw [Int.mul_comm a.c1 a.c0]; omega

theorem add_comm (a b : Fp2) : add a b = add b a := by
  ext <;> simp [add, Int.add_comm]

theorem mul_comm (a b : Fp2) : mul a b = mul b a := by
  ext <;> simp [mul, Int.mul_comm, Int.add_comm]

theorem mul_add_left (a b c : Fp2) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> simp [mul, add, Int.mul_add] <;> omega

theorem mul_sub_left (a b c : Fp2) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  ext <;> simp [mul, sub, Int.mul_sub] <;> omega

theorem mul_add_right (a b c : Fp2) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add_left, mul_comm c a, mul_comm c b]

theorem mul_sub_right (a b c : Fp2) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub_left, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Fp2) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul]
  · have h1 : (a.c0 * b.c0 - a.c1 * b.c1) * c.c0 = a.c0 * (b.c0 * c.c0) - a.c1 * (b.c1 * c.c0) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h2 : (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 = a.c0 * (b.c1 * c.c1) + a.c1 * (b.c0 * c.c1) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have h3 : a.c0 * (b.c0 * c.c0 - b.c1 * c.c1) = a.c0 * (b.c0 * c.c0) - a.c0 * (b.c1 * c.c1) :=
      Int.mul_sub _ _ _
    have h4 : a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) = a.c1 * (b.c0 * c.c1) + a.c1 * (b.c1 * c.c0) :=
      Int.mul_add _ _ _
    omega
  · have h1 : (a.c0 * b.c0 - a.c1 * b.c1) * c.c1 = a.c0 * (b.c0 * c.c1) - a.c1 * (b.c1 * c.c1) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h2 : (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 = a.c0 * (b.c1 * c.c0) + a.c1 * (b.c0 * c.c0) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have h3 : a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) = a.c0 * (b.c0 * c.c1) + a.c0 * (b.c1 * c.c0) :=
      Int.mul_add _ _ _
    have h4 : a.c1 * (b.c0 * c.c0 - b.c1 * c.c1) = a.c1 * (b.c0 * c.c0) - a.c1 * (b.c1 * c.c1) :=
      Int.mul_sub _ _ _
    omega

theorem scale_mul_left (k : Int) (a b : Fp2) : mul (scale k a) b = scale k (mul a b) := by
  ext <;> simp [scale, mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]

theorem scale_mul_right (k : Int) (a b : Fp2) : mul a (scale k b) = scale k (mul a b) := by
  rw [mul_comm, scale_mul_left, mul_comm]

theorem sub_self (a : Fp2) : sub a a = zero := by
  ext <;> simp [sub, zero]

theorem add_zero_left (a : Fp2) : add zero a = a := by
  ext <;> simp [add, zero]

theorem mul_zero_left (a : Fp2) : mul zero a = zero := by
  ext <;> simp [mul, zero]

theorem sub_zero_right (a : Fp2) : sub a zero = a := by
  ext <;> simp [sub, zero]

/-! ## 4. Exact Algebraic Soundness of `c`-Recursion Affine Miller Loop (`kAffDblCRec`, `kAffAddCRec`, `kRecoverY`) -/

/-- State invariant carried by `(x, c, pl)` across every step of `LOOP`: `y = c - pl * x`. -/
def cRecInv (x y c pl : Fp2) : Prop :=
  y = sub c (mul pl x)

/-- Base case (entry of Input 0 and every worker input): `pl = 0, c = y0` satisfies `cRecInv`. -/
theorem crec_base (x0 y0 : Fp2) : cRecInv x0 y0 y0 zero := by
  unfold cRecInv
  rw [mul_zero_left, sub_zero_right]

/-- `kRecoverY`: recovering `y = c - pl * x` at chunk/input exit is exact by the invariant. -/
theorem crec_recover_y {x y c pl : Fp2} (h : cRecInv x y c pl) :
    sub c (karMul pl x) = y := by
  rw [karMul_eq_mul]
  exact h.symm

/-- `c_new = (pl + l) * x - pc` equals the line intercept `l * x - y` whenever `cRecInv` holds! -/
theorem crec_c_new {x y pc pl l : Fp2} (h : cRecInv x y pc pl) :
    sub (karMul (add pl l) x) pc = sub (mul l x) y := by
  rw [karMul_eq_mul, mul_add_right, h]
  ext <;> simp [add, sub] <;> omega

/-- Exact doubling tangent identity proved for `kAffDblCRec`:
    with `c_new = (pl + l)*x - pc` and `nx = l^2 - 2*x`,
      `(2*nx + x) * x - 2 * l * c_new  =  2 * l * y - 3 * x^2`.
    Hence checking `d = 0 (mod p)` in `kAffDblCRec` is algebraically IDENTICAL
    to checking the exact curve tangent equation `2 * l * y = 3 * x^2 (mod p)`! -/
theorem crec_dbl_tangent_exact {x y pc pl l : Fp2} (h : cRecInv x y pc pl) :
    let c_new := sub (karMul (add pl l) x) pc
    let nx    := sub (fastSqr l) (scale 2 x)
    let b     := add (scale 2 nx) x
    let d     := sub (karMul b x) (scale 2 (karMul l c_new))
    d = sub (scale 2 (mul l y)) (scale 3 (mul x x)) := by
  dsimp only
  rw [crec_c_new h, fastSqr_eq_mul, karMul_eq_mul, karMul_eq_mul]
  have h1 : add (scale 2 (sub (mul l l) (scale 2 x))) x = sub (scale 2 (mul l l)) (scale 3 x) := by
    ext <;> simp [add, sub, scale] <;> omega
  rw [h1, mul_sub_right, scale_mul_left, scale_mul_left, mul_sub_left]
  have h2 : mul (mul l l) x = mul l (mul l x) := mul_assoc l l x
  rw [h2]
  ext <;> simp [sub, scale] <;> omega

/-- Exact chord addition identity proved for `kAffAddCRec`:
    with `c_new = (pl + l)*x - pc`,
      `l * xB - yB - c_new  =  l * (xB - x) - (yB - y)`.
    Hence checking `d = 0 (mod p)` in `kAffAddCRec` (together with `xB - x != 0`)
    is algebraically IDENTICAL to checking the exact affine chord equation `l*(xB - x) = yB - y`! -/
theorem crec_add_chord_exact {x y pc pl l xB yB : Fp2} (h : cRecInv x y pc pl) :
    let c_new := sub (karMul (add pl l) x) pc
    let d     := sub (sub (karMul l xB) yB) c_new
    d = sub (mul l (sub xB x)) (sub yB y) := by
  dsimp only
  rw [crec_c_new h, karMul_eq_mul, mul_sub_left]
  ext <;> simp [sub] <;> omega

/-- Inductive step invariant: the updated curve point `(nx, ny)` with `ny = l*(x - nx) - y`
    satisfies `cRecInv nx ny c_new l`, closing the induction across all 68 Miller steps! -/
theorem crec_step_invariant {x y pc pl l nx : Fp2} (h : cRecInv x y pc pl) :
    let c_new := sub (karMul (add pl l) x) pc
    let ny    := sub (mul l (sub x nx)) y
    cRecInv nx ny c_new l := by
  dsimp only
  unfold cRecInv
  rw [crec_c_new h, mul_sub_left]
  ext <;> simp [sub] <;> omega

end Fp2

/-! ## 5. G1 Curve & G2 Sextic Twist Checks + Point-at-Infinity Rejection -/

/-- G1 curve equation checked by `G1C`: `y^2 - (x^3 + 4) ≡ 0 (mod p_BLS12)`. -/
def onG1 (x y : Int) : Prop :=
  (y * y - (x * x * x + 4)) % (p_BLS12 : Int) = 0

/-- G2 sextic twist equation checked in `ROLE0`: `y^2 - (x^3 + 4(1 + u)) ≡ 0 (mod p_BLS12)`. -/
def onG2Twist (x y : Fp2) : Prop :=
  let x3 := Fp2.mul (Fp2.mul x x) x
  let y2 := Fp2.mul y y
  let rhs := Fp2.add x3 ⟨4, 4⟩
  Fp2.cong y2 rhs

/-- Point-at-infinity `(0, 0)` is NOT on G1 (`G1C` rejects `(0, 0)`). -/
theorem zero_not_on_G1 : ¬ onG1 0 0 := by
  unfold onG1
  decide

/-- Point-at-infinity `(0, 0)` is NOT on the G2 twist (twist check rejects `(0, 0)`). -/
theorem zero_not_on_G2Twist : ¬ onG2Twist Fp2.zero Fp2.zero := by
  unfold onG2Twist Fp2.zero Fp2.mul Fp2.add Fp2.cong
  intro h
  have h0 : (0 - 4 : Int) % (p_BLS12 : Int) = 0 := h.1
  have hne : (0 - 4 : Int) % (p_BLS12 : Int) ≠ 0 := by decide
  exact hne h0

/-- Any G1 point with `y = 0` must have `x ≠ 0 (mod p_BLS12)`. -/
theorem g1_y_zero_x_nonzero (x : Int) (hon : onG1 x 0) :
    x % (p_BLS12 : Int) ≠ 0 := by
  intro hx0
  unfold onG1 at hon
  have hcube : (x * x * x) % (p_BLS12 : Int) = 0 := by
    rw [Int.mul_emod, Int.mul_emod, hx0]
    simp
  have h4 : (0 * 0 - (x * x * x + 4)) % (p_BLS12 : Int) = (-4 : Int) % (p_BLS12 : Int) := by
    rw [Int.zero_mul, Int.sub_emod, Int.add_emod, hcube]
    simp
    decide
  rw [h4] at hon
  have hne : (-4 : Int) % (p_BLS12 : Int) ≠ 0 := by decide
  exact hne hon

/-! ## 6. 4-Input Uniform Bare-P2S Covenant Pinning Theorem -/

/-- Abstract view of a BCH-2026 transaction checked by `R` (the 68-byte Bare-P2S locking script). -/
structure BareP2STx where
  inputCount : Nat
  utxoLocking : Nat → ByteArray
  progHash : ByteArray
  assembledBlobHash : ByteArray

/-- Predicate enforced by `R` on input `self`:
    1. `TXINPUTCOUNT == 4`
    2. `∀ i < 4, UTXOBYTECODE(i) == UTXOBYTECODE(self)` (countdown loop `3, 2, 1, 0`)
    3. `SHA256(carrier3[off3..] || carrier1[off1..]) == progHash` -/
def covenantCheckR (tx : BareP2STx) (self : Nat) : Prop :=
  tx.inputCount = 4 ∧
  (∀ i, i < 4 → tx.utxoLocking i = tx.utxoLocking self) ∧
  tx.assembledBlobHash = tx.progHash

/-- If input 0 passes `covenantCheckR`, then the transaction has exactly 4 inputs,
    every input shares the exact same Bare-P2S locking bytecode as input 0, and every
    input executes the exact hash-pinned program bytecode. -/
theorem four_input_uniform_pinning (tx : BareP2STx)
    (h0 : covenantCheckR tx 0) :
    tx.inputCount = 4 ∧
    (∀ i j, i < 4 → j < 4 → tx.utxoLocking i = tx.utxoLocking j) ∧
    tx.assembledBlobHash = tx.progHash := by
  rcases h0 with ⟨hcnt, hlock, hhash⟩
  refine ⟨hcnt, ?_, hhash⟩
  intro i j hi hj
  rw [hlock i hi, hlock j hj]

end Bls12381V2
