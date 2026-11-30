/-
  DualSmaleLp/EqualModulusL2.lean

  Exact, search-free algebraic Sum-of-Squares proofs of the Equal-Modulus L^2 Dual Smale
  Inequality (with strict uniqueness of the extremal polynomial `P_n`) for degrees
  `n = 3`, `n = 4`, and `n = 5`:

  1. Degree `n = 3` (`|w_1| = |w_2| = 1`):
       Φ_{3,2}(w) - 1 = (3 / 4) * ‖w_1 - w_2‖^2 ≥ 0.

  2. Degree `n = 4` (`|w_1| = |w_2| = |w_3| = 1`):
       Φ_{4,2}(w) - 1 = (1 / 18) * ((9 - ‖e_1‖^2) * (13 - ‖e_1‖^2)
                         + ‖w_1 - w_2‖^2 * ‖w_1 - w_3‖^2 * ‖w_2 - w_3‖^2) ≥ 0.

  3. Degree `n = 5` (`|w_1| = |w_2| = |w_3| = |w_4| = 1`, rotated so `∏ w_j = 1`,
     written via `(p, q, r) ∈ ℝ^3` with `X = cos^2 p, Y = cos^2 q, Z = cos^2 r ∈ [0, 1]`):
       Φ_{5,2}(w) - 1 =
           40 * (X(1-X)(Y-Z)^2 + Y(1-Y)(Z-X)^2 + Z(1-Z)(X-Y)^2)
         + 640 * X*Y*Z*(1-X)*(1-Y)*(1-Z)
         + (5/3) * (X(1-X) + Y(1-Y) + Z(1-Z))
         + (55/18) * ((X-Y)^2 + (Y-Z)^2 + (Z-X)^2) ≥ 0.

  All three theorems are lifted literally to arbitrary polynomials `P : ℂ[X]` whose critical
  points lie on a circle `‖ζ‖ = R` (`R > 0`).
-/

import DualSmaleLp.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Unit-circle helper lemmas -/

lemma conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ofReal_norm_pow_two_eq_mul_conj (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, ofReal_norm_sq_eq_mul_conj]

lemma unit_eq_exp_arg {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

lemma exp_mul_I_add_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  rw [Complex.ofReal_cos]
  ring

/-! ### Part 1: Degree `n = 3` Equal-Modulus `L^2` Exact Identity -/

theorem degree3_unit_circle_identity (w : Fin 2 → ℂ) (hunit : ∀ j, ‖w j‖ = 1) :
    phiL2 3 w - 1 = (3 / 4 : ℝ) * ‖w 0 - w 1‖ ^ 2 := by
  have hw0 : w 0 ≠ 0 := by intro h; have := hunit 0; rw [h, norm_zero] at this; norm_num at this
  have hw1 : w 1 ≠ 0 := by intro h; have := hunit 1; rw [h, norm_zero] at this; norm_num at this
  have hc0 : starRingEnd ℂ (w 0) = (w 0)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 0)
  have hc1 : starRingEnd ℂ (w 1) = (w 1)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 1)
  have hq0 : (3 : ℂ) * dualSmaleQuotient 3 w 0 = (3 * w 0 - w 1) / (2 * w 0) := by
    unfold dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    field_simp [hw0]; ring
  have hq1 : (3 : ℂ) * dualSmaleQuotient 3 w 1 = (3 * w 1 - w 0) / (2 * w 1) := by
    unfold dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    field_simp [hw1]; ring
  apply Complex.ofReal_injective
  have hphi : ((phiL2 3 w - 1 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (((‖(3 : ℂ) * dualSmaleQuotient 3 w 0‖ ^ 2 : ℝ) : ℂ) +
        ((‖(3 : ℂ) * dualSmaleQuotient 3 w 1‖ ^ 2 : ℝ) : ℂ)) - 1 := by
    unfold phiL2
    rw [Fin.sum_univ_two]
    push_cast; norm_num
  rw [hphi, hq0, hq1, ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj]
  push_cast
  rw [ofReal_norm_pow_two_eq_mul_conj]
  simp only [map_div₀, map_sub, map_mul, map_ofNat, hc0, hc1]
  field_simp [hw0, hw1]
  ring

theorem degree3_equal_modulus_L2 (w : Fin 2 → ℂ) {r : ℝ} (hr : 0 < r) (heq : ∀ j, ‖w j‖ = r) :
    1 ≤ phiL2 3 w ∧ (phiL2 3 w = 1 ↔ w 0 = w 1) := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  set u : Fin 2 → ℂ := fun k => (r : ℂ)⁻¹ * w k
  have hunit : ∀ j, ‖u j‖ = 1 := by
    intro j; simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
      heq j, inv_mul_cancel₀ (ne_of_gt hr)]
  have hsc : phiL2 3 w = phiL2 3 u := (phiL2_scale (n := 3) w (inv_ne_zero hrne)).symm
  rw [hsc]
  have hid := degree3_unit_circle_identity u hunit
  have hge : 1 ≤ phiL2 3 u := by nlinarith [sq_nonneg ‖u 0 - u 1‖]
  refine ⟨hge, ?_⟩
  constructor
  · intro h1
    have h0 : ‖u 0 - u 1‖ = 0 := by nlinarith [sq_nonneg ‖u 0 - u 1‖]
    have hu : u 0 = u 1 := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact mul_left_cancel₀ (inv_ne_zero hrne) hu
  · intro h01
    have hu : u 0 = u 1 := by simp [u, h01]
    rw [hu, sub_self, norm_zero] at hid
    linarith

/-! ### Part 2: Degree `n = 4` Equal-Modulus `L^2` Exact Identity -/

theorem degree4_unit_circle_identity (w : Fin 3 → ℂ) (hunit : ∀ j, ‖w j‖ = 1) :
    phiL2 4 w - 1 =
      (1 / 18 : ℝ) * ((9 - ‖w 0 + w 1 + w 2‖ ^ 2) * (13 - ‖w 0 + w 1 + w 2‖ ^ 2) +
        ‖w 0 - w 1‖ ^ 2 * ‖w 0 - w 2‖ ^ 2 * ‖w 1 - w 2‖ ^ 2) := by
  have hw0 : w 0 ≠ 0 := by intro h; have := hunit 0; rw [h, norm_zero] at this; norm_num at this
  have hw1 : w 1 ≠ 0 := by intro h; have := hunit 1; rw [h, norm_zero] at this; norm_num at this
  have hw2 : w 2 ≠ 0 := by intro h; have := hunit 2; rw [h, norm_zero] at this; norm_num at this
  have hc0 : starRingEnd ℂ (w 0) = (w 0)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 0)
  have hc1 : starRingEnd ℂ (w 1) = (w 1)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 1)
  have hc2 : starRingEnd ℂ (w 2) = (w 2)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 2)
  have hq0 : (4 : ℂ) * dualSmaleQuotient 4 w 0 =
      (6 * (w 0) ^ 2 - 2 * w 0 * (w 1 + w 2) + w 1 * w 2) / (3 * (w 0) ^ 2) := by
    unfold dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    field_simp [hw0]; ring
  have hq1 : (4 : ℂ) * dualSmaleQuotient 4 w 1 =
      (6 * (w 1) ^ 2 - 2 * w 1 * (w 0 + w 2) + w 0 * w 2) / (3 * (w 1) ^ 2) := by
    unfold dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    field_simp [hw1]; ring
  have hq2 : (4 : ℂ) * dualSmaleQuotient 4 w 2 =
      (6 * (w 2) ^ 2 - 2 * w 2 * (w 0 + w 1) + w 0 * w 1) / (3 * (w 2) ^ 2) := by
    unfold dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    field_simp [hw2]; ring
  apply Complex.ofReal_injective
  have hphi : ((phiL2 4 w - 1 : ℝ) : ℂ) =
      (1 / 3 : ℂ) * (((‖(4 : ℂ) * dualSmaleQuotient 4 w 0‖ ^ 2 : ℝ) : ℂ) +
        ((‖(4 : ℂ) * dualSmaleQuotient 4 w 1‖ ^ 2 : ℝ) : ℂ) +
        ((‖(4 : ℂ) * dualSmaleQuotient 4 w 2‖ ^ 2 : ℝ) : ℂ)) - 1 := by
    unfold phiL2
    rw [Fin.sum_univ_three]
    push_cast; norm_num
  rw [hphi, hq0, hq1, hq2, ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj,
    ofReal_norm_sq_eq_mul_conj]
  push_cast
  rw [ofReal_norm_pow_two_eq_mul_conj, ofReal_norm_pow_two_eq_mul_conj,
    ofReal_norm_pow_two_eq_mul_conj, ofReal_norm_pow_two_eq_mul_conj]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hc0, hc1, hc2]
  field_simp [hw0, hw1, hw2]
  ring

theorem degree4_equal_modulus_L2 (w : Fin 3 → ℂ) {r : ℝ} (hr : 0 < r) (heq : ∀ j, ‖w j‖ = r) :
    1 ≤ phiL2 4 w ∧ (phiL2 4 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2) := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  set u : Fin 3 → ℂ := fun k => (r : ℂ)⁻¹ * w k
  have hunit : ∀ j, ‖u j‖ = 1 := by
    intro j; simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
      heq j, inv_mul_cancel₀ (ne_of_gt hr)]
  have hsc : phiL2 4 w = phiL2 4 u := (phiL2_scale (n := 4) w (inv_ne_zero hrne)).symm
  rw [hsc]
  have hid := degree4_unit_circle_identity u hunit
  have he1_le : ‖u 0 + u 1 + u 2‖ ≤ 3 := by
    calc ‖u 0 + u 1 + u 2‖ ≤ ‖u 0 + u 1‖ + ‖u 2‖ := norm_add_le _ _
      _ ≤ ‖u 0‖ + ‖u 1‖ + ‖u 2‖ := by linarith [norm_add_le (u 0) (u 1)]
      _ = 3 := by rw [hunit 0, hunit 1, hunit 2]; norm_num
  have he1_sq : ‖u 0 + u 1 + u 2‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (u 0 + u 1 + u 2)]
  have ht1 : 0 ≤ (9 - ‖u 0 + u 1 + u 2‖ ^ 2) * (13 - ‖u 0 + u 1 + u 2‖ ^ 2) := by nlinarith
  have ht2 : 0 ≤ ‖u 0 - u 1‖ ^ 2 * ‖u 0 - u 2‖ ^ 2 * ‖u 1 - u 2‖ ^ 2 := by positivity
  have hge : 1 ≤ phiL2 4 u := by linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro h1
    have hsum0 : (9 - ‖u 0 + u 1 + u 2‖ ^ 2) * (13 - ‖u 0 + u 1 + u 2‖ ^ 2) = 0 := by linarith
    have he1_eq9 : ‖u 0 + u 1 + u 2‖ ^ 2 = 9 := by nlinarith
    -- Parallelogram / sum-of-squares identity on the unit circle:
    -- ‖u0 - u1‖^2 + ‖u0 - u2‖^2 + ‖u1 - u2‖^2 = 3*(‖u0‖^2 + ‖u1‖^2 + ‖u2‖^2) - ‖u0 + u1 + u2‖^2 = 0
    have hdiff_sum : ‖u 0 - u 1‖ ^ 2 + ‖u 0 - u 2‖ ^ 2 + ‖u 1 - u 2‖ ^ 2 =
        9 - ‖u 0 + u 1 + u 2‖ ^ 2 := by
      have h0 : Complex.normSq (u 0) = 1 := by rw [Complex.normSq_eq_norm_sq, hunit 0]; norm_num
      have h1' : Complex.normSq (u 1) = 1 := by rw [Complex.normSq_eq_norm_sq, hunit 1]; norm_num
      have h2 : Complex.normSq (u 2) = 1 := by rw [Complex.normSq_eq_norm_sq, hunit 2]; norm_num
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im] at h0 h1' h2 ⊢
      linarith
    have h01 : ‖u 0 - u 1‖ = 0 := by nlinarith [sq_nonneg ‖u 0 - u 1‖, sq_nonneg ‖u 0 - u 2‖, sq_nonneg ‖u 1 - u 2‖]
    have h12 : ‖u 1 - u 2‖ = 0 := by nlinarith [sq_nonneg ‖u 0 - u 1‖, sq_nonneg ‖u 0 - u 2‖, sq_nonneg ‖u 1 - u 2‖]
    have hu01 : u 0 = u 1 := sub_eq_zero.mp (norm_eq_zero.mp h01)
    have hu12 : u 1 = u 2 := sub_eq_zero.mp (norm_eq_zero.mp h12)
    exact ⟨mul_left_cancel₀ (inv_ne_zero hrne) hu01, mul_left_cancel₀ (inv_ne_zero hrne) hu12⟩
  · rintro ⟨h01, h12⟩
    have hu01 : u 0 = u 1 := by simp [u, h01]
    have hu12 : u 1 = u 2 := by simp [u, h12]
    rw [hu01, hu12] at hid
    have h3u : u 2 + u 2 + u 2 = 3 * u 2 := by ring
    rw [h3u, norm_mul, Complex.norm_ofNat, hunit 2] at hid
    simp only [sub_self, norm_zero] at hid
    linarith

/-! ### Part 3: Degree `n = 5` Equal-Modulus `L^2` Exact Identity -/

/-- Explicit evaluation of `5 * Q_j(w)` for `n = 5` in terms of `w 0, w 1, w 2, w 3`. -/
lemma five_mul_quotient_eval (w : Fin 4 → ℂ) (j : Fin 4) (hwj : w j ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w j =
      5 - (5 / 2 : ℂ) * (w 0 + w 1 + w 2 + w 3) / w j +
      (5 / 3 : ℂ) * (w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3) / (w j) ^ 2 -
      (5 / 4 : ℂ) * (w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 2 * w 3 + w 1 * w 2 * w 3) / (w j) ^ 3 +
      (w 0 * w 1 * w 2 * w 3) / (w j) ^ 4 := by
  unfold dualSmaleQuotient
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hwj]
  ring

/-- **Exact Degree-5 Unit-Circle SOS Identity** (for `w = (uvt, u/(vt), v/(ut), t/(uv))`
    with `u = exp(i p), v = exp(i q), t = exp(i r)`, `X = cos^2 p, Y = cos^2 q, Z = cos^2 r`):
      `Φ_{5,2}(w) - 1 = 40*(X(1-X)(Y-Z)^2 + Y(1-Y)(Z-X)^2 + Z(1-Z)(X-Y)^2)`
                      `+ 640*X*Y*Z*(1-X)*(1-Y)*(1-Z)`
                      `+ (5/3)*(X(1-X) + Y(1-Y) + Z(1-Z))`
                      `+ (55/18)*((X-Y)^2 + (Y-Z)^2 + (Z-X)^2)`. -/
theorem degree5_unit_circle_sos_identity (p q r : ℝ) :
    let u : ℂ := Complex.exp ((p : ℂ) * Complex.I)
    let v : ℂ := Complex.exp ((q : ℂ) * Complex.I)
    let t : ℂ := Complex.exp ((r : ℂ) * Complex.I)
    let w : Fin 4 → ℂ := ![u * v * t, u * v⁻¹ * t⁻¹, u⁻¹ * v * t⁻¹, u⁻¹ * v⁻¹ * t]
    let X : ℝ := (Real.cos p) ^ 2
    let Y : ℝ := (Real.cos q) ^ 2
    let Z : ℝ := (Real.cos r) ^ 2
    phiL2 5 w - 1 =
      40 * (X * (1 - X) * (Y - Z) ^ 2 + Y * (1 - Y) * (Z - X) ^ 2 + Z * (1 - Z) * (X - Y) ^ 2) +
      640 * X * Y * Z * (1 - X) * (1 - Y) * (1 - Z) +
      (5 / 3 : ℝ) * (X * (1 - X) + Y * (1 - Y) + Z * (1 - Z)) +
      (55 / 18 : ℝ) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) := by
  intro u v t w X Y Z
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I p
  have hv1 : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I q
  have ht1 : ‖t‖ = 1 := Complex.norm_exp_ofReal_mul_I r
  have hcu : starRingEnd ℂ u = u⁻¹ := conj_eq_inv_of_norm_eq_one hu1
  have hcv : starRingEnd ℂ v = v⁻¹ := conj_eq_inv_of_norm_eq_one hv1
  have hct : starRingEnd ℂ t = t⁻¹ := conj_eq_inv_of_norm_eq_one ht1
  have hw0 : w 0 ≠ 0 := by dsimp [w]; exact mul_ne_zero (mul_ne_zero hu0 hv0) ht0
  have hw1 : w 1 ≠ 0 := by dsimp [w]; exact mul_ne_zero (mul_ne_zero hu0 (inv_ne_zero hv0)) (inv_ne_zero ht0)
  have hw2 : w 2 ≠ 0 := by dsimp [w]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) hv0) (inv_ne_zero ht0)
  have hw3 : w 3 ≠ 0 := by dsimp [w]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hv0)) ht0
  have hX : (X : ℂ) = (u + u⁻¹) ^ 2 / 4 := by
    have h := exp_mul_I_add_inv p
    calc (X : ℂ) = (2 * (Real.cos p : ℂ)) ^ 2 / 4 := by dsimp [X]; push_cast; ring
      _ = (u + u⁻¹) ^ 2 / 4 := by rw [← h]
  have hY : (Y : ℂ) = (v + v⁻¹) ^ 2 / 4 := by
    have h := exp_mul_I_add_inv q
    calc (Y : ℂ) = (2 * (Real.cos q : ℂ)) ^ 2 / 4 := by dsimp [Y]; push_cast; ring
      _ = (v + v⁻¹) ^ 2 / 4 := by rw [← h]
  have hZ : (Z : ℂ) = (t + t⁻¹) ^ 2 / 4 := by
    have h := exp_mul_I_add_inv r
    calc (Z : ℂ) = (2 * (Real.cos r : ℂ)) ^ 2 / 4 := by dsimp [Z]; push_cast; ring
      _ = (t + t⁻¹) ^ 2 / 4 := by rw [← h]
  apply Complex.ofReal_injective
  have hphi : ((phiL2 5 w - 1 : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (((‖(5 : ℂ) * dualSmaleQuotient 5 w 0‖ ^ 2 : ℝ) : ℂ) +
        ((‖(5 : ℂ) * dualSmaleQuotient 5 w 1‖ ^ 2 : ℝ) : ℂ) +
        ((‖(5 : ℂ) * dualSmaleQuotient 5 w 2‖ ^ 2 : ℝ) : ℂ) +
        ((‖(5 : ℂ) * dualSmaleQuotient 5 w 3‖ ^ 2 : ℝ) : ℂ)) - 1 := by
    unfold phiL2
    rw [Fin.sum_univ_four]
    push_cast; norm_num
  rw [hphi,
    five_mul_quotient_eval w 0 hw0, five_mul_quotient_eval w 1 hw1,
    five_mul_quotient_eval w 2 hw2, five_mul_quotient_eval w 3 hw3,
    ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj,
    ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj]
  push_cast
  rw [hX, hY, hZ]
  dsimp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_inv₀, map_ofNat, hcu, hcv, hct, inv_inv]
  field_simp [hu0, hv0, ht0]
  ring

/-- **Equal-Modulus `L^2` Dual Smale Theorem for `n = 5` (on inverse critical points `w : Fin 4 → ℂ`)**,
    with strict equality iff `w 0 = w 1 = w 2 = w 3`. -/
theorem degree5_equal_modulus_L2 (w : Fin 4 → ℂ) {R : ℝ} (hR : 0 < R) (heq : ∀ j, ‖w j‖ = R) :
    1 ≤ phiL2 5 w ∧ (phiL2 5 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3) := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  set z : Fin 4 → ℂ := fun k => (R : ℂ)⁻¹ * w k
  have hunit : ∀ j, ‖z j‖ = 1 := by
    intro j; simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      heq j, inv_mul_cancel₀ (ne_of_gt hR)]
  set θ : Fin 4 → ℝ := fun k => Complex.arg (z k)
  set avg : ℝ := (θ 0 + θ 1 + θ 2 + θ 3) / 4
  set c : ℂ := Complex.exp (((-avg : ℝ) : ℂ) * Complex.I)
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  set φ : Fin 4 → ℝ := fun k => θ k - avg
  have hφ_sum : φ 0 + φ 1 + φ 2 + φ 3 = 0 := by dsimp [φ, avg]; ring
  set p : ℝ := (φ 0 + φ 1) / 2
  set q : ℝ := (φ 0 + φ 2) / 2
  set r : ℝ := (φ 0 + φ 3) / 2
  set u : ℂ := Complex.exp ((p : ℂ) * Complex.I)
  set v : ℂ := Complex.exp ((q : ℂ) * Complex.I)
  set t : ℂ := Complex.exp ((r : ℂ) * Complex.I)
  have hcz : ∀ k : Fin 4, c * z k = Complex.exp ((φ k : ℂ) * Complex.I) := by
    intro k
    dsimp only [c, φ]
    rw [← unit_eq_exp_arg (hunit k), ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hφ_sum_c : (φ 0 : ℂ) + (φ 1 : ℂ) + (φ 2 : ℂ) + (φ 3 : ℂ) = 0 := by exact_mod_cast hφ_sum
  have hw'_eq : (fun k : Fin 4 => c * z k) =
      ![u * v * t, u * v⁻¹ * t⁻¹, u⁻¹ * v * t⁻¹, u⁻¹ * v⁻¹ * t] := by
    ext k
    fin_cases k
    · change c * z 0 = u * v * t
      rw [hcz 0]; dsimp only [u, v, t]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [p, q, r]; push_cast; linear_combination -(Complex.I / 2) * hφ_sum_c
    · change c * z 1 = u * v⁻¹ * t⁻¹
      rw [hcz 1]; dsimp only [u, v, t]
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [p, q, r]; push_cast; linear_combination (Complex.I / 2) * hφ_sum_c
    · change c * z 2 = u⁻¹ * v * t⁻¹
      rw [hcz 2]; dsimp only [u, v, t]
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [p, q, r]; push_cast; linear_combination (Complex.I / 2) * hφ_sum_c
    · change c * z 3 = u⁻¹ * v⁻¹ * t
      rw [hcz 3]; dsimp only [u, v, t]
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [p, q, r]; push_cast; linear_combination (Complex.I / 2) * hφ_sum_c
  have hsc : phiL2 5 w = phiL2 5 ![u * v * t, u * v⁻¹ * t⁻¹, u⁻¹ * v * t⁻¹, u⁻¹ * v⁻¹ * t] := by
    rw [← phiL2_scale (n := 5) w (inv_ne_zero hRne), ← phiL2_scale (n := 5) z hc0, hw'_eq]
  rw [hsc]
  have hid := degree5_unit_circle_sos_identity p q r
  dsimp only at hid
  set X : ℝ := (Real.cos p) ^ 2
  set Y : ℝ := (Real.cos q) ^ 2
  set Z : ℝ := (Real.cos r) ^ 2
  have hX0 : 0 ≤ X := sq_nonneg _
  have hX1 : 0 ≤ 1 - X := by have := Real.cos_sq_le_one p; linarith
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hY1 : 0 ≤ 1 - Y := by have := Real.cos_sq_le_one q; linarith
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hZ1 : 0 ≤ 1 - Z := by have := Real.cos_sq_le_one r; linarith
  have ht1 : 0 ≤ 40 * (X * (1 - X) * (Y - Z) ^ 2 + Y * (1 - Y) * (Z - X) ^ 2 +
      Z * (1 - Z) * (X - Y) ^ 2) := by positivity
  have ht2 : 0 ≤ 640 * X * Y * Z * (1 - X) * (1 - Y) * (1 - Z) := by positivity
  have ht3 : 0 ≤ (5 / 3 : ℝ) * (X * (1 - X) + Y * (1 - Y) + Z * (1 - Z)) := by positivity
  have ht4 : 0 ≤ (55 / 18 : ℝ) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) := by positivity
  have hge : 1 ≤ phiL2 5 ![u * v * t, u * v⁻¹ * t⁻¹, u⁻¹ * v * t⁻¹, u⁻¹ * v⁻¹ * t] := by linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro h1
    have hdiff0 : (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2 = 0 := by linarith
    have hXY_sq : (X - Y) ^ 2 = 0 := by linarith [sq_nonneg (X - Y), sq_nonneg (Y - Z), sq_nonneg (Z - X)]
    have hYZ_sq : (Y - Z) ^ 2 = 0 := by linarith [sq_nonneg (X - Y), sq_nonneg (Y - Z), sq_nonneg (Z - X)]
    have hXY : X = Y := sub_eq_zero.mp (sq_eq_zero_iff.mp hXY_sq)
    have hYZ : Y = Z := sub_eq_zero.mp (sq_eq_zero_iff.mp hYZ_sq)
    have hXX : X * (1 - X) = 0 := by linarith [mul_nonneg hX0 hX1, mul_nonneg hY0 hY1, mul_nonneg hZ0 hZ1]
    have h_all_eq : u * v * t = u * v⁻¹ * t⁻¹ ∧ u * v⁻¹ * t⁻¹ = u⁻¹ * v * t⁻¹ ∧
        u⁻¹ * v * t⁻¹ = u⁻¹ * v⁻¹ * t := by
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have hv0 : v ≠ 0 := Complex.exp_ne_zero _
      have ht0 : t ≠ 0 := Complex.exp_ne_zero _
      rcases mul_eq_zero.mp hXX with hX0' | hX1'
      · -- Case X = Y = Z = 0: cos p = cos q = cos r = 0, so u² = v² = t² = -1, hence u⁻¹ = -u, etc.
        have hcp : Real.cos p = 0 := sq_eq_zero_iff.mp hX0'
        have hcq : Real.cos q = 0 := sq_eq_zero_iff.mp (hXY.symm.trans hX0')
        have hcr : Real.cos r = 0 := sq_eq_zero_iff.mp (hYZ.symm.trans (hXY.symm.trans hX0'))
        have hui : u⁻¹ = -u := by
          have := exp_mul_I_add_inv p; rw [hcp] at this; simp at this
          linear_combination this
        have hvi : v⁻¹ = -v := by
          have := exp_mul_I_add_inv q; rw [hcq] at this; simp at this
          linear_combination this
        have hti : t⁻¹ = -t := by
          have := exp_mul_I_add_inv r; rw [hcr] at this; simp at this
          linear_combination this
        rw [hui, hvi, hti]
        refine ⟨by ring, by ring, by ring⟩
      · -- Case X = Y = Z = 1: cos² = 1, so sin = 0, hence u⁻¹ = u, v⁻¹ = v, t⁻¹ = t
        have hX1eq : (Real.cos p) ^ 2 = 1 := by linarith
        have hY1eq : (Real.cos q) ^ 2 = 1 := by linarith
        have hZ1eq : (Real.cos r) ^ 2 = 1 := by linarith
        have hsp : Real.sin p = 0 := sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq p, hX1eq])
        have hsq : Real.sin q = 0 := sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq q, hY1eq])
        have hsr : Real.sin r = 0 := sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq r, hZ1eq])
        have hui : u⁻¹ = u := by
          have h1 : u = (Real.cos p : ℂ) := by
            dsimp [u]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsp]; simp
          have h2 : u + u⁻¹ = 2 * (Real.cos p : ℂ) := exp_mul_I_add_inv p
          linear_combination h2 - 2 * h1
        have hvi : v⁻¹ = v := by
          have h1 : v = (Real.cos q : ℂ) := by
            dsimp [v]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsq]; simp
          have h2 : v + v⁻¹ = 2 * (Real.cos q : ℂ) := exp_mul_I_add_inv q
          linear_combination h2 - 2 * h1
        have hti : t⁻¹ = t := by
          have h1 : t = (Real.cos r : ℂ) := by
            dsimp [t]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsr]; simp
          have h2 : t + t⁻¹ = 2 * (Real.cos r : ℂ) := exp_mul_I_add_inv r
          linear_combination h2 - 2 * h1
        rw [hui, hvi, hti]
        exact ⟨rfl, rfl, rfl⟩
    have hcz0 : c * z 0 = u * v * t := by simpa using congrFun hw'_eq 0
    have hcz1 : c * z 1 = u * v⁻¹ * t⁻¹ := by simpa using congrFun hw'_eq 1
    have hcz2 : c * z 2 = u⁻¹ * v * t⁻¹ := by simpa using congrFun hw'_eq 2
    have hcz3 : c * z 3 = u⁻¹ * v⁻¹ * t := by simpa using congrFun hw'_eq 3
    have hz01 : z 0 = z 1 := mul_left_cancel₀ hc0 (by rw [hcz0, hcz1]; exact h_all_eq.1)
    have hz12 : z 1 = z 2 := mul_left_cancel₀ hc0 (by rw [hcz1, hcz2]; exact h_all_eq.2.1)
    have hz23 : z 2 = z 3 := mul_left_cancel₀ hc0 (by rw [hcz2, hcz3]; exact h_all_eq.2.2)
    exact ⟨mul_left_cancel₀ (inv_ne_zero hRne) hz01,
           mul_left_cancel₀ (inv_ne_zero hRne) hz12,
           mul_left_cancel₀ (inv_ne_zero hRne) hz23⟩
  · rintro ⟨h01, h12, h23⟩
    have hz01 : z 0 = z 1 := by simp [z, h01]
    have hz12 : z 1 = z 2 := by simp [z, h12]
    have hz23 : z 2 = z 3 := by simp [z, h23]
    have hθ01 : θ 0 = θ 1 := by simp [θ, hz01]
    have hθ12 : θ 1 = θ 2 := by simp [θ, hz12]
    have hθ23 : θ 2 = θ 3 := by simp [θ, hz23]
    have hp0 : p = 0 := by dsimp [p, φ, avg]; linarith
    have hq0 : q = 0 := by dsimp [q, φ, avg]; linarith
    have hr0 : r = 0 := by dsimp [r, φ, avg]; linarith
    have hX1' : X = 1 := by simp [X, hp0]
    have hY1' : Y = 1 := by simp [Y, hq0]
    have hZ1' : Z = 1 := by simp [Z, hr0]
    rw [hX1', hY1', hZ1'] at hid
    linarith

/-! ### Part 4: Literal `P : ℂ[X]` Lifted Theorems for `n = 3, 4, 5` -/

/-- Helper: if `polyFromInvCrits n w = polyFromInvCrits n (fun _ => c)` (`c ≠ 0`), then `∀ j, w j = c`. -/
lemma invCrits_eq_const_of_poly_eq {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ) (hw : ∀ j, w j ≠ 0)
    (c : ℂ) (hP : polyFromInvCrits n w = polyFromInvCrits n (fun _ => c)) :
    ∀ j : Fin (n - 1), w j = c := by
  intro j
  have hderiv : derivative (polyFromInvCrits n w) = derivative (polyFromInvCrits n (fun _ => c)) :=
    congrArg derivative hP
  have hr : (derivative (polyFromInvCrits n (fun _ => c))).eval (w j)⁻¹ = 0 := by
    rw [← hderiv]
    exact is_critical_point_inv (by omega) w j (hw j)
  have hev : (derivative (polyFromInvCrits n (fun _ => c))).eval (w j)⁻¹ =
      (1 - c * (w j)⁻¹) ^ (n - 1) := by
    rw [derivative_polyFromInvCrits]
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    have h1 : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
        ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m * ((w j)⁻¹) ^ m := by
      rw [hnn]
      change (Polynomial.evalRingHom (w j)⁻¹) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
    rw [h1, ← prod_one_sub_eq_sum_elemSym]
    simp
  rw [hev] at hr
  have h1 : 1 - c * (w j)⁻¹ = 0 := eq_zero_of_pow_eq_zero hr
  have h2 : c * (w j)⁻¹ = 1 := by linear_combination -h1
  have h3 : c = w j := by
    calc c = c * (w j)⁻¹ * w j := by rw [mul_assoc, inv_mul_cancel₀ (hw j), mul_one]
      _ = 1 * w j := by rw [h2]
      _ = w j := one_mul _
  exact h3.symm

/-- **LITERAL `P : ℂ[X]` THEOREM (Equal-Modulus `L^2` Dual Smale for `n = 3`)**. -/
theorem degree3_equal_modulus_L2_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 3) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R) (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    1 ≤ polyPhiLp 3 2 P ∧
      (polyPhiLp 3 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 3) / (3 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 3) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hweq : ∀ j : Fin 2, ‖w j‖ = R⁻¹ := by
    intro j
    have hcr : (derivative P).eval (w j)⁻¹ = 0 := by rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    have hnj := heq (w j)⁻¹ hcr
    rw [norm_inv] at hnj
    rw [← hnj, inv_inv]
  rw [polyPhiLp_eq_phiLp 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree3_equal_modulus_L2 w (inv_pos.mpr hR) hweq
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro h01
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 2 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact h01.symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 3) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 3 w = polyFromInvCrits 3 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 3) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (by omega) w hw c hPeq
    rw [hwc 0, hwc 1]

/-- **LITERAL `P : ℂ[X]` THEOREM (Equal-Modulus `L^2` Dual Smale for `n = 4`)**. -/
theorem degree4_equal_modulus_L2_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 4) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R) (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    1 ≤ polyPhiLp 4 2 P ∧
      (polyPhiLp 4 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 4) / (4 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 4) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hweq : ∀ j : Fin 3, ‖w j‖ = R⁻¹ := by
    intro j
    have hcr : (derivative P).eval (w j)⁻¹ = 0 := by rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    have hnj := heq (w j)⁻¹ hcr
    rw [norm_inv] at hnj; rw [← hnj, inv_inv]
  rw [polyPhiLp_eq_phiLp 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree4_equal_modulus_L2 w (inv_pos.mpr hR) hweq
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 3 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 4) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 4 w = polyFromInvCrits 4 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 4) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2]⟩

/-- **LITERAL `P : ℂ[X]` THEOREM (Equal-Modulus `L^2` Dual Smale for `n = 5`)**. -/
theorem degree5_equal_modulus_L2_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 5) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R) (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    1 ≤ polyPhiLp 5 2 P ∧
      (polyPhiLp 5 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 5) / (5 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 5) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hweq : ∀ j : Fin 4, ‖w j‖ = R⁻¹ := by
    intro j
    have hcr : (derivative P).eval (w j)⁻¹ = 0 := by rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    have hnj := heq (w j)⁻¹ hcr
    rw [norm_inv] at hnj; rw [← hnj, inv_inv]
  rw [polyPhiLp_eq_phiLp 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree5_equal_modulus_L2 w (inv_pos.mpr hR) hweq
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12, h23⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 4 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 5) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 5 w = polyFromInvCrits 5 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 5) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2], by rw [hwc 2, hwc 3]⟩

end DualSmaleLp
