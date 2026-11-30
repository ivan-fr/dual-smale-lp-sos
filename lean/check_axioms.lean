/-
  check_axioms.lean

  Complete Lean 4 kernel axiom audit for every headline theorem of `DualSmaleLp`.
  Every theorem must depend strictly on `[propext, Classical.choice, Quot.sound]`
  with ZERO `sorryAx` and ZERO `Lean.ofReduceBool`.
-/

import DualSmaleLp

#print axioms DualSmaleLp.elemSym_one_add
#print axioms DualSmaleLp.beta_sum_choose
#print axioms DualSmaleLp.n_mul_quotient_one_add
#print axioms DualSmaleLp.n_mul_quotient_perturbation_exact
#print axioms DualSmaleLp.master_all_n_p_phase_transition
#print axioms DualSmaleLp.phase_transition_supercritical
#print axioms DualSmaleLp.phase_transition_supercritical_ball
#print axioms DualSmaleLp.phase_transition_subcritical_refutation
#print axioms DualSmaleLp.L1_dual_smale_fails_all_n
#print axioms DualSmaleLp.L2_dual_smale_fails_n3
#print axioms DualSmaleLp.L2_dual_smale_strict_local_min_all_n_ge_5
#print axioms DualSmaleLp.L2_dual_smale_strict_local_min_ball_all_n_ge_5
#print axioms DualSmaleLp.L4_dual_smale_strict_local_min_all_n
#print axioms DualSmaleLp.L4_dual_smale_strict_local_min_ball_all_n
#print axioms DualSmaleLp.equal_modulus_tangential_strict_local_min_all_n_p

#print axioms DualSmaleLp.phiL2_w5Counterexample_eq
#print axioms DualSmaleLp.phiL2_w5Counterexample_lt_one
#print axioms DualSmaleLp.L2_dual_smale_global_fails_n5
#print axioms DualSmaleLp.local_vs_global_threshold_separation_n5

#print axioms DualSmaleLp.degree3_L4_exact_sos
#print axioms DualSmaleLp.degree3_L4_global
#print axioms DualSmaleLp.degree3_L4_global_polynomial

#print axioms DualSmaleLp.G4_exact_sos
#print axioms DualSmaleLp.degree4_L4_global
#print axioms DualSmaleLp.degree4_L4_global_polynomial

#print axioms DualSmaleLp.degree3_unit_circle_identity
#print axioms DualSmaleLp.degree3_equal_modulus_L2
#print axioms DualSmaleLp.degree3_equal_modulus_L2_polynomial
#print axioms DualSmaleLp.degree4_unit_circle_identity
#print axioms DualSmaleLp.degree4_equal_modulus_L2
#print axioms DualSmaleLp.degree4_equal_modulus_L2_polynomial
#print axioms DualSmaleLp.degree5_unit_circle_sos_identity
#print axioms DualSmaleLp.degree5_equal_modulus_L2
#print axioms DualSmaleLp.degree5_equal_modulus_L2_polynomial

#print axioms DualSmaleLp.degree6_unit_circle_11term
#print axioms DualSmaleLp.degree6_unit_circle_sos_identity
#print axioms DualSmaleLp.degree6_equal_modulus_L2
#print axioms DualSmaleLp.degree6_equal_modulus_L2_polynomial

#print axioms DualSmaleLp.oneVarFamily_quotient_at_one
#print axioms DualSmaleLp.oneVarFamily_quotient_at_z
#print axioms DualSmaleLp.F6Poly_eq_sos
#print axioms DualSmaleLp.F6Poly_nonneg_and_eq_zero_iff
#print axioms DualSmaleLp.degree6_oneVar_L2_global
#print axioms DualSmaleLp.degree6_oneVar_L2_global_polynomial
