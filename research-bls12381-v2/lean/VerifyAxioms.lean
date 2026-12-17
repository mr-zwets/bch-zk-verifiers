import Bls12381Foundation

-- Axiom audit: every core theorem in Bls12381Foundation must depend ONLY on
-- standard Lean axioms (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
#print axioms Bls12381V2.p_BLS12_mod_4
#print axioms Bls12381V2.bls12_r_eq_cyclotomic
#print axioms Bls12381V2.bls12_p_eq_param
#print axioms Bls12381V2.bls12_cofactor_relation
#print axioms Bls12381V2.canonical_fp_unique
#print axioms Bls12381V2.canonical_fr_unique
#print axioms Bls12381V2.plus_p_rejected
#print axioms Bls12381V2.plus_r_rejected
#print axioms Bls12381V2.negZero48_rejected
#print axioms Bls12381V2.packed_nibble_sound
#print axioms Bls12381V2.Fp2.karMul_eq_mul
#print axioms Bls12381V2.Fp2.fastSqr_eq_mul
#print axioms Bls12381V2.Fp2.crec_base
#print axioms Bls12381V2.Fp2.crec_recover_y
#print axioms Bls12381V2.Fp2.crec_c_new
#print axioms Bls12381V2.Fp2.crec_dbl_tangent_exact
#print axioms Bls12381V2.Fp2.crec_add_chord_exact
#print axioms Bls12381V2.Fp2.crec_step_invariant
#print axioms Bls12381V2.zero_not_on_G1
#print axioms Bls12381V2.zero_not_on_G2Twist
#print axioms Bls12381V2.g1_y_zero_x_nonzero
#print axioms Bls12381V2.four_input_uniform_pinning
