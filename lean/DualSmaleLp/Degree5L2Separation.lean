/-
  DualSmaleLp/Degree5L2Separation.lean

  Exact rational refutation of the global `L^2` Dual Smale Inequality at degree `n = 5`,
  combined with our open-ball strict local minimality theorem (`AllNPhaseTransition.lean`)
  to establish **STRICT SEPARATION BETWEEN THE LOCAL AND GLOBAL PHASE-TRANSITION THRESHOLDS**:
    p_loc(5) = 5 / 3 < 2 < p_glob(5).

  Specifically:
  1. At `n = 5, p = 2`, the extremal quintic `P_5` is a **strict open-ball local minimum**
     of `Φ_{5,2}` (`L2_dual_smale_strict_local_min_ball_all_n_ge_5`).
  2. Yet the explicit Gaussian-integer inverse critical point tuple
       `w = (8, 2 - i, 3, 2 + i)`
     (corresponding to the real-coefficient normalized quintic `P` with
       `P'(z) = (1 - 8*z)*(1 - 3*z)*(1 - 4*z + 5*z^2)`, `P(0) = 0`)
     satisfies the exact rational evaluation
       `Φ_{5,2}(P) = 59407154573 / 61152952320 < 1` (`≈ 0.9714519 < 1`).
  3. Combining (1) and (2) yields `local_vs_global_threshold_separation_n5`:
     `P_5` is a strict local minimum of `Φ_{5,2}`, yet NOT a global minimum!
-/

import DualSmaleLp.Defs
import DualSmaleLp.AllNPhaseTransition
import DualSmaleLp.EqualModulusL2

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-- Explicit Gaussian-integer inverse critical point tuple `w = (8, 2 - i, 3, 2 + i)`
    refuting global `L^2` Dual Smale at `n = 5`. -/
noncomputable def w5Counterexample : Fin 4 → ℂ :=
  ![(8 : ℂ), (2 : ℂ) - Complex.I, (3 : ℂ), (2 : ℂ) + Complex.I]

private lemma w5Counterexample_ne_zero : ∀ j : Fin 4, w5Counterexample j ≠ 0 := by
  intro j
  fin_cases j
  · simp [w5Counterexample]
  · intro h; have hre := congrArg Complex.re h; simp [w5Counterexample] at hre
  · simp [w5Counterexample]
  · intro h; have hre := congrArg Complex.re h; simp [w5Counterexample] at hre

private lemma w5_quot_formula (j : Fin 4) :
    (5 : ℂ) * dualSmaleQuotient 5 w5Counterexample j =
      5 - (75 / 2 : ℂ) / w5Counterexample j + (365 / 3 : ℂ) / (w5Counterexample j) ^ 2 -
      (755 / 4 : ℂ) / (w5Counterexample j) ^ 3 + (120 : ℂ) / (w5Counterexample j) ^ 4 := by
  rw [five_mul_quotient_eval w5Counterexample j (w5Counterexample_ne_zero j)]
  have hw0 : w5Counterexample 0 = 8 := rfl
  have hw1 : w5Counterexample 1 = 2 - Complex.I := rfl
  have hw2 : w5Counterexample 2 = 3 := rfl
  have hw3 : w5Counterexample 3 = 2 + Complex.I := rfl
  have h1 : w5Counterexample 0 + w5Counterexample 1 + w5Counterexample 2 + w5Counterexample 3 = 15 := by
    rw [hw0, hw1, hw2, hw3]; ring
  have h2 : w5Counterexample 0 * w5Counterexample 1 + w5Counterexample 0 * w5Counterexample 2 +
      w5Counterexample 0 * w5Counterexample 3 + w5Counterexample 1 * w5Counterexample 2 +
      w5Counterexample 1 * w5Counterexample 3 + w5Counterexample 2 * w5Counterexample 3 = 73 := by
    rw [hw0, hw1, hw2, hw3]
    linear_combination -Complex.I_sq
  have h3 : w5Counterexample 0 * w5Counterexample 1 * w5Counterexample 2 +
      w5Counterexample 0 * w5Counterexample 1 * w5Counterexample 3 +
      w5Counterexample 0 * w5Counterexample 2 * w5Counterexample 3 +
      w5Counterexample 1 * w5Counterexample 2 * w5Counterexample 3 = 151 := by
    rw [hw0, hw1, hw2, hw3]
    linear_combination -11 * Complex.I_sq
  have h4 : w5Counterexample 0 * w5Counterexample 1 * w5Counterexample 2 * w5Counterexample 3 = 120 := by
    rw [hw0, hw1, hw2, hw3]
    linear_combination -24 * Complex.I_sq
  rw [h1, h2, h3, h4]
  ring

private lemma w5_quot0 :
    (5 : ℂ) * dualSmaleQuotient 5 w5Counterexample 0 = (11515 : ℂ) / 6144 := by
  rw [w5_quot_formula 0]
  have hw0 : w5Counterexample 0 = 8 := rfl
  rw [hw0]; norm_num

private lemma w5_quot1 :
    (5 : ℂ) * dualSmaleQuotient 5 w5Counterexample 1 =
      (59 / 250 : ℂ) - (53 / 1500 : ℂ) * Complex.I := by
  rw [w5_quot_formula 1]
  have hw1 : w5Counterexample 1 = 2 - Complex.I := rfl
  have hne : (2 : ℂ) - Complex.I ≠ 0 := by rw [← hw1]; exact w5Counterexample_ne_zero 1
  rw [hw1]
  field_simp [hne]
  apply Complex.ext <;> simp [pow_succ] <;> norm_num

private lemma w5_quot2 :
    (5 : ℂ) * dualSmaleQuotient 5 w5Counterexample 2 = (55 : ℂ) / 108 := by
  rw [w5_quot_formula 2]
  have hw2 : w5Counterexample 2 = 3 := rfl
  rw [hw2]; norm_num

private lemma w5_quot3 :
    (5 : ℂ) * dualSmaleQuotient 5 w5Counterexample 3 =
      (59 / 250 : ℂ) + (53 / 1500 : ℂ) * Complex.I := by
  rw [w5_quot_formula 3]
  have hw3 : w5Counterexample 3 = 2 + Complex.I := rfl
  have hne : (2 : ℂ) + Complex.I ≠ 0 := by rw [← hw3]; exact w5Counterexample_ne_zero 3
  rw [hw3]
  field_simp [hne]
  apply Complex.ext <;> simp [pow_succ] <;> norm_num

/-- Exact rational evaluation `Φ_{5,2}(8, 2 - i, 3, 2 + i) = 59407154573 / 61152952320`. -/
theorem phiL2_w5Counterexample_eq :
    phiL2 5 w5Counterexample = 59407154573 / 61152952320 := by
  have hn0 : ‖(11515 : ℂ) / 6144‖ ^ 2 = (11515 / 6144 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h : ((11515 : ℂ) / 6144) = (((11515 / 6144 : ℝ)) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hn2 : ‖(55 : ℂ) / 108‖ ^ 2 = (55 / 108 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h : ((55 : ℂ) / 108) = (((55 / 108 : ℝ)) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hn1 : ‖(59 / 250 : ℂ) - (53 / 1500 : ℂ) * Complex.I‖ ^ 2 =
      (59 / 250 : ℝ) ^ 2 + (53 / 1500 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : ((59 / 250 : ℂ) - (53 / 1500 : ℂ) * Complex.I).re = 59 / 250 := by
      have hc1 : (59 / 250 : ℂ) = (((59 / 250 : ℝ)) : ℂ) := by push_cast; rfl
      have hc2 : (53 / 1500 : ℂ) = (((53 / 1500 : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc1, hc2]; simp
    have h2 : ((59 / 250 : ℂ) - (53 / 1500 : ℂ) * Complex.I).im = -(53 / 1500) := by
      have hc1 : (59 / 250 : ℂ) = (((59 / 250 : ℝ)) : ℂ) := by push_cast; rfl
      have hc2 : (53 / 1500 : ℂ) = (((53 / 1500 : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc1, hc2]; simp
    rw [h1, h2]; ring
  have hn3 : ‖(59 / 250 : ℂ) + (53 / 1500 : ℂ) * Complex.I‖ ^ 2 =
      (59 / 250 : ℝ) ^ 2 + (53 / 1500 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : ((59 / 250 : ℂ) + (53 / 1500 : ℂ) * Complex.I).re = 59 / 250 := by
      have hc1 : (59 / 250 : ℂ) = (((59 / 250 : ℝ)) : ℂ) := by push_cast; rfl
      have hc2 : (53 / 1500 : ℂ) = (((53 / 1500 : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc1, hc2]; simp
    have h2 : ((59 / 250 : ℂ) + (53 / 1500 : ℂ) * Complex.I).im = 53 / 1500 := by
      have hc1 : (59 / 250 : ℂ) = (((59 / 250 : ℝ)) : ℂ) := by push_cast; rfl
      have hc2 : (53 / 1500 : ℂ) = (((53 / 1500 : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc1, hc2]; simp
    rw [h1, h2]; ring
  unfold phiL2
  rw [Fin.sum_univ_four]
  have h5 : ((5 : ℕ) : ℂ) = 5 := by norm_num
  rw [h5, w5_quot0, w5_quot1, w5_quot2, w5_quot3, hn0, hn1, hn2, hn3]
  norm_num

/-- Explicit global counterexample on inverse critical points: `Φ_{5,2}(8, 2 - i, 3, 2 + i) < 1`. -/
theorem phiL2_w5Counterexample_lt_one : phiL2 5 w5Counterexample < 1 := by
  rw [phiL2_w5Counterexample_eq]
  norm_num

private lemma polyFromInvCrits_natDegree5 (v : Fin 4 → ℂ) (hv : ∀ j, v j ≠ 0) :
    (polyFromInvCrits 5 v).natDegree = 5 := by
  have hle : (polyFromInvCrits 5 v).natDegree ≤ 5 := by
    unfold polyFromInvCrits
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le 5, fun m hm => ?_⟩
    have hmn : m < 5 := Finset.mem_range.mp hm
    calc (C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym 4 v m) * X ^ (m + 1)).natDegree
        ≤ (C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym 4 v m)).natDegree + (X ^ (m + 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (m + 1) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ 5 := by omega
  have hcoeff5 : (polyFromInvCrits 5 v).coeff 5 ≠ 0 := by
    unfold polyFromInvCrits
    change (Polynomial.lcoeff ℂ 5) (∑ m ∈ Finset.range 5,
      C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym 4 v m) * X ^ (m + 1)) ≠ 0
    rw [map_sum, Finset.sum_eq_single 4]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      simp only [ite_true]
      have he4 : elemSym 4 v 4 = v 0 * v 1 * v 2 * v 3 := by simp [elemSym]; ring
      rw [he4]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv 0) (hv 1)) (hv 2)) (hv 3))
    · intro m hm hne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have hmn : m < 5 := Finset.mem_range.mp hm
      rw [ite_eq_right_iff]; intro h; omega
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff5)

/-- **LITERAL `P : ℂ[X]` GLOBAL REFUTATION AT `(n = 5, p = 2)`**:
    There exists a normalized degree-5 polynomial `P : ℂ[X]` (`P.natDegree = 5`,
    `P(0) = 0`, `P'(0) = 1`) with `polyPhiLp 5 2 P = 59407154573 / 61152952320 < 1`. -/
theorem L2_dual_smale_global_fails_n5 :
    ∃ P : ℂ[X], P.natDegree = 5 ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiLp 5 2 P < 1 := by
  set w := w5Counterexample
  have hw := w5Counterexample_ne_zero
  refine ⟨polyFromInvCrits 5 w, polyFromInvCrits_natDegree5 w hw, polyFromInvCrits_eval_zero 5 w, ?_, ?_⟩
  · -- (derivative P).eval 0 = 1
    rw [derivative_polyFromInvCrits]
    have hev0 : (∑ m ∈ Finset.range 5, C ((-1 : ℂ) ^ m * elemSym 4 w m) * X ^ m).eval 0 =
        ∑ m ∈ Finset.range 5, (C ((-1 : ℂ) ^ m * elemSym 4 w m) * X ^ m).eval 0 := by
      change (Polynomial.evalRingHom 0) _ = _; exact map_sum _ _ _
    rw [hev0, Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range 4,
        (C ((-1 : ℂ) ^ (x + 1) * elemSym 4 w (x + 1)) * X ^ (x + 1)).eval 0 = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [hrest, zero_add]
    simp [elemSym_zero_right]
  · -- polyPhiLp 5 2 (polyFromInvCrits 5 w) = phiL2 5 w < 1
    have hroots : (derivative (polyFromInvCrits 5 w)).roots =
        (List.ofFn (fun k : Fin 4 => (w k)⁻¹) : Multiset ℂ) := by
      have hderiv_fac : derivative (polyFromInvCrits 5 w) =
          C (∏ k : Fin 4, (-w k)) * ∏ k : Fin 4, (X - C (w k)⁻¹) := by
        apply Polynomial.funext; intro z
        rw [derivative_polyFromInvCrits]
        have hL : (∑ m ∈ Finset.range 5, C ((-1 : ℂ) ^ m * elemSym 4 w m) * X ^ m).eval z =
            ∏ k : Fin 4, (1 - w k * z) := by
          rw [prod_one_sub_eq_sum_elemSym]
          change (Polynomial.evalRingHom z) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
        rw [hL, eval_mul, eval_C]
        have hR : (∏ k : Fin 4, (X - C (w k)⁻¹)).eval z = ∏ k : Fin 4, (z - (w k)⁻¹) := by
          change (Polynomial.evalRingHom z) _ = _
          rw [map_prod]; apply Finset.prod_congr rfl; intro k _; simp
        rw [hR, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro k _
        have hwk : w k ≠ 0 := hw k; field_simp [hwk]; ring
      rw [hderiv_fac]
      have hlc_ne : (∏ k : Fin 4, (-w k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => neg_ne_zero.mpr (hw k))
      rw [Polynomial.roots_C_mul _ hlc_ne]
      have hprod_ne : (∏ k : Fin 4, (X - C (w k)⁻¹)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_prod _ _ hprod_ne]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hfin : (Finset.univ : Finset (Fin 4)).val = (List.finRange 4 : Multiset (Fin 4)) := rfl
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    rw [polyPhiLp_eq_phiLp (n := 5) 2 _ w hw rfl hroots, phiLp_two_eq_phiL2]
    exact phiL2_w5Counterexample_lt_one

/-- **LOCAL VS. GLOBAL THRESHOLD SEPARATION THEOREM (`n = 5, p = 2`)**:
    At degree `n = 5` and exponent `p = 2 > p_loc(5) = 5/3`:
    1. The extremal quintic `P_5` is a **strict open-ball local minimum** of `Φ_{5,2}`
       (`∃ r > 0`, every nonzero centered perturbation `‖δ k‖ < r` satisfies `Φ_{5,2}(1 + δ) > 1`),
    2. Yet `P_5` is **NOT a global minimum**: there exists a normalized quintic `P : ℂ[X]`
       with `polyPhiLp 5 2 P < 1` (proving `p_loc(5) < 2 < p_glob(5)`). -/
theorem local_vs_global_threshold_separation_n5 :
    (∃ r : ℝ, 0 < r ∧ ∀ δ : Fin 4 → ℂ,
      (∑ k : Fin 4, δ k = 0) → (∃ k, δ k ≠ 0) → (∀ k, ‖δ k‖ < r) →
        1 < phiL2 5 (fun k => 1 + δ k)) ∧
    (∃ P : ℂ[X], P.natDegree = 5 ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiLp 5 2 P < 1) :=
  ⟨L2_dual_smale_strict_local_min_ball_all_n_ge_5 (n := 5) (by omega), L2_dual_smale_global_fails_n5⟩

end DualSmaleLp
