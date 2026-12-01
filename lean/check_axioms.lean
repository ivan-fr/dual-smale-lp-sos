/-
  check_axioms.lean

  Complete Lean 4 kernel axiom audit for every headline theorem of `DualSmaleLp`.
  Every theorem must depend strictly on `[propext, Classical.choice, Quot.sound]`
  with ZERO `sorryAx` and ZERO `Lean.ofReduceBool`.
-/

import DualSmaleLp

-- 1. All-(n, p) Master Phase-Transition & Open-Ball Local Minimality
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

-- 2. All-(n, p, k) Weighted Phase Transition, Cauchy-Schwarz Ψ_{n,k}, & Pure-Polynomial Dual Smale (n = 3, 4, 5)
#print axioms DualSmaleLp.master_all_n_p_k_weighted_phase_transition
#print axioms DualSmaleLp.weighted_phase_transition_supercritical
#print axioms DualSmaleLp.weighted_phase_transition_supercritical_ball
#print axioms DualSmaleLp.weighted_phase_transition_subcritical_refutation
#print axioms DualSmaleLp.denom_clearing_L2_strict_local_min_all_n
#print axioms DualSmaleLp.denom_clearing_L2_ball_all_n
#print axioms DualSmaleLp.master_all_n_k_psi_phase_transition
#print axioms DualSmaleLp.psiWeighted_le_phiL4
#print axioms DualSmaleLp.psi_k_one_strict_local_min_all_n
#print axioms DualSmaleLp.denomClearedQuotient_eq
#print axioms DualSmaleLp.phiWeighted_denom_clearing_ge_one_iff
#print axioms DualSmaleLp.exists_ge_one_of_phiWeighted_ge_one
#print axioms DualSmaleLp.classical_dual_smale_of_polyPhiWeighted_ge_one
#print axioms DualSmaleLp.F3_exact_sos
#print axioms DualSmaleLp.degree3_weighted_L2_global_polynomial
#print axioms DualSmaleLp.degree3_classical_dual_smale
#print axioms DualSmaleLp.F4_exact_3term_sos
#print axioms DualSmaleLp.degree4_weighted_L2_global_polynomial
#print axioms DualSmaleLp.degree4_classical_dual_smale
#print axioms DualSmaleLp.F5_exact_sos
#print axioms DualSmaleLp.degree5_weighted_L2_global
#print axioms DualSmaleLp.degree5_weighted_L2_global_polynomial
#print axioms DualSmaleLp.degree5_classical_dual_smale

-- 3. Unconditional Global Weighted-L^2 & Classical Dual Smale for ALL Complex Sextics (n = 6)
#print axioms DualSmaleLp.H6_exact_sos
#print axioms DualSmaleLp.degree6_weighted_L2_global_poly
#print axioms DualSmaleLp.degree6_weighted_L2_global
#print axioms DualSmaleLp.degree6_dual_smale_global
#print axioms DualSmaleLp.degree6_dual_smale_global_polynomial

-- 4. Local-vs-Global Threshold Separation at (n = 5, p = 2)
#print axioms DualSmaleLp.phiL2_w5Counterexample_eq
#print axioms DualSmaleLp.phiL2_w5Counterexample_lt_one
#print axioms DualSmaleLp.L2_dual_smale_global_fails_n5
#print axioms DualSmaleLp.local_vs_global_threshold_separation_n5

-- 5. Unconditional Global L^4 Theorems for ALL Complex Polynomials of Degrees n = 3, 4, 5
#print axioms DualSmaleLp.degree3_L4_exact_sos
#print axioms DualSmaleLp.degree3_L4_global
#print axioms DualSmaleLp.degree3_L4_global_polynomial
#print axioms DualSmaleLp.G4_exact_sos
#print axioms DualSmaleLp.degree4_L4_global
#print axioms DualSmaleLp.degree4_L4_global_polynomial
#print axioms DualSmaleLp.G5_exact_sos
#print axioms DualSmaleLp.degree5_L4_global
#print axioms DualSmaleLp.degree5_L4_global_polynomial

-- 6. Exact Equal-Modulus L^2 Theorems for Degrees n = 3, 4, 5, 6, 7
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
#print axioms DualSmaleLp.degree7_unit_circle_18term
#print axioms DualSmaleLp.degree7_unit_circle_sos_identity
#print axioms DualSmaleLp.degree7_equal_modulus_L2
#print axioms DualSmaleLp.degree7_equal_modulus_L2_polynomial

-- 7. Exact Global L^2 Theorem for n = 6 Critical 1-Complex-Variable Family
#print axioms DualSmaleLp.oneVarFamily_quotient_at_one
#print axioms DualSmaleLp.oneVarFamily_quotient_at_z
#print axioms DualSmaleLp.F6Poly_eq_sos
#print axioms DualSmaleLp.F6Poly_nonneg_and_eq_zero_iff
#print axioms DualSmaleLp.degree6_oneVar_L2_global
#print axioms DualSmaleLp.degree6_oneVar_L2_global_polynomial

-- 8. Unconditional Global Weighted-L^2 (F_7 ≥ 0) & Dual Smale for ALL Complex Septics (n = 7)
#print axioms DualSmaleLp.sixty_mul_pow_five_mul_seven_quotient
#print axioms DualSmaleLp.H7_exact_sos
#print axioms DualSmaleLp.degree7_weighted_L2_global_poly
#print axioms DualSmaleLp.degree7_weighted_L2_global
#print axioms DualSmaleLp.degree7_dual_smale_global
#print axioms DualSmaleLp.degree7_dual_smale_global_polynomial

-- 9. Unconditional Global Unweighted L^4 Theorem for ALL Complex Sextics (n = 6)
#print axioms DualSmaleLp.G6_exact_sos
#print axioms DualSmaleLp.degree6_L4_global
#print axioms DualSmaleLp.degree6_L4_global_polynomial

-- 10. Unconditional Global Unweighted L^2 Theorem for ALL Complex Sextics (n = 6)
#print axioms DualSmaleLp.degree6_unweighted_L2_global
#print axioms DualSmaleLp.degree6_unweighted_L2_global_polynomial
