/-
  DualSmaleLp/Degree6EqualModulusL2.lean

  Exact, pure algebraic Sum-of-Squares proof of the Equal-Modulus `L^2` Dual Smale
  Mean Value Inequality for ALL degree-6 polynomials (`n = 6`), with strict uniqueness
  of the extremal sextic `P_6`:
    ∀ P : ℂ[X], deg P = 6, P(0) = 0, P'(0) = 1, (∀ ζ, P'(ζ) = 0 → ‖ζ‖ = R) →
      1 ≤ Φ_{6,2}(P) ∧ (Φ_{6,2}(P) = 1 ↔ P is extremal).

  Proof architecture:
  1. Rotate unit-circle inverse critical points `w : Fin 5 → ℂ` so that `∏ j, w j = 1`.
     Then `e_3 = conj e_2` and `e_4 = conj e_1`, reducing `Φ_{6,2}(w) - 1` via Newton's
     identities to an exact 11-term degree-5 polynomial in `(e_1, conj e_1, e_2, conj e_2)`:
       Φ_{6,2}(w) - 1 = (3/25) e_1^5 - (41/50) e_1^3 e_2 + (57/50) e_1^2 conj(e_2)
         - (39/25) |e_1|^2 + (33/25) e_1 e_2^2 + c.c. - (23/4) |e_2|^2 + 24.
  2. Exact strictly-positive-definite 21-square rational SOS identity (`3` blocks of `7`
     squares grouped by `ℤ/5ℤ`-weight `W = 0, 1, 2`) verified purely by `ring`, with final
     positive square `D_last * ∑ j, ‖(conj e_1 / 5) * w j - 1‖^2` yielding immediate
     strict uniqueness `w 0 = w 1 = w 2 = w 3 = w 4`.
-/

import DualSmaleLp.Defs
import DualSmaleLp.EqualModulusL2

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Unit-Circle Newton Identities and 11-Term Formula for `n = 6` -/

private lemma unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; norm_num at hz

private lemma elemSym5_eval (w : Fin 5 → ℂ) :
    elemSym 5 w 1 = w 0 + w 1 + w 2 + w 3 + w 4 ∧
    elemSym 5 w 2 = w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 0 * w 4 + w 1 * w 2 +
      w 1 * w 3 + w 1 * w 4 + w 2 * w 3 + w 2 * w 4 + w 3 * w 4 ∧
    elemSym 5 w 3 = w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 1 * w 4 + w 0 * w 2 * w 3 +
      w 0 * w 2 * w 4 + w 0 * w 3 * w 4 + w 1 * w 2 * w 3 + w 1 * w 2 * w 4 +
      w 1 * w 3 * w 4 + w 2 * w 3 * w 4 ∧
    elemSym 5 w 4 = w 0 * w 1 * w 2 * w 3 + w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 3 * w 4 +
      w 0 * w 2 * w 3 * w 4 + w 1 * w 2 * w 3 * w 4 ∧
    elemSym 5 w 5 = w 0 * w 1 * w 2 * w 3 * w 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [elemSym] <;> ring

private lemma elemSym5_conj_duality (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    elemSym 5 w 5 = 1 ∧
    elemSym 5 w 4 = starRingEnd ℂ (elemSym 5 w 1) ∧
    elemSym 5 w 3 = starRingEnd ℂ (elemSym 5 w 2) := by
  have hw0 : w 0 ≠ 0 := unit_ne_zero (hunit 0)
  have hw1 : w 1 ≠ 0 := unit_ne_zero (hunit 1)
  have hw2 : w 2 ≠ 0 := unit_ne_zero (hunit 2)
  have hw3 : w 3 ≠ 0 := unit_ne_zero (hunit 3)
  have hw4 : w 4 ≠ 0 := unit_ne_zero (hunit 4)
  have hc0 : starRingEnd ℂ (w 0) = (w 0)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 0)
  have hc1 : starRingEnd ℂ (w 1) = (w 1)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 1)
  have hc2 : starRingEnd ℂ (w 2) = (w 2)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 2)
  have hc3 : starRingEnd ℂ (w 3) = (w 3)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 3)
  have hc4 : starRingEnd ℂ (w 4) = (w 4)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 4)
  have hp : w 0 * w 1 * w 2 * w 3 * w 4 = 1 := by
    rw [Fin.prod_univ_five] at hprod; linear_combination hprod
  obtain ⟨he1, he2, he3, he4, he5⟩ := elemSym5_eval w
  refine ⟨by rw [he5, hp], ?_, ?_⟩
  · rw [he4, he1]
    simp only [map_add, hc0, hc1, hc2, hc3, hc4]
    field_simp [hw0, hw1, hw2, hw3, hw4]
    linear_combination (w 1 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 4 + w 0 * w 1 * w 3 * w 4 +
      w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 3) * hp
  · rw [he3, he2]
    simp only [map_add, map_mul, hc0, hc1, hc2, hc3, hc4]
    field_simp [hw0, hw1, hw2, hw3, hw4]
    linear_combination (w 2 * w 3 * w 4 + w 1 * w 3 * w 4 + w 1 * w 2 * w 4 + w 1 * w 2 * w 3 +
      w 0 * w 3 * w 4 + w 0 * w 2 * w 4 + w 0 * w 2 * w 3 + w 0 * w 1 * w 4 + w 0 * w 1 * w 3 +
      w 0 * w 1 * w 2) * hp

private lemma newton_power_sums_5 (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    let e1 := elemSym 5 w 1
    let e1b := starRingEnd ℂ e1
    let e2 := elemSym 5 w 2
    let e2b := starRingEnd ℂ e2
    (∑ j : Fin 5, w j = e1) ∧
    (∑ j : Fin 5, w j ^ 2 = e1 ^ 2 - 2 * e2) ∧
    (∑ j : Fin 5, w j ^ 3 = e1 ^ 3 - 3 * e1 * e2 + 3 * e2b) ∧
    (∑ j : Fin 5, w j ^ 4 = e1 ^ 4 - 4 * e1 ^ 2 * e2 + 4 * e1 * e2b + 2 * e2 ^ 2 - 4 * e1b) ∧
    (∑ j : Fin 5, w j ^ 5 = e1 ^ 5 - 5 * e1 ^ 3 * e2 + 5 * e1 ^ 2 * e2b + 5 * e1 * e2 ^ 2 -
      5 * e1 * e1b - 5 * e2 * e2b + 5) := by
  intro e1 e1b e2 e2b
  obtain ⟨h5, h4, h3⟩ := elemSym5_conj_duality w hunit hprod
  obtain ⟨he1, he2, he3, he4, he5⟩ := elemSym5_eval w
  have he3' : e2b = w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 1 * w 4 + w 0 * w 2 * w 3 +
      w 0 * w 2 * w 4 + w 0 * w 3 * w 4 + w 1 * w 2 * w 3 + w 1 * w 2 * w 4 +
      w 1 * w 3 * w 4 + w 2 * w 3 * w 4 := by dsimp [e2b]; rw [← h3, he3]
  have he4' : e1b = w 0 * w 1 * w 2 * w 3 + w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 3 * w 4 +
      w 0 * w 2 * w 3 * w 4 + w 1 * w 2 * w 3 * w 4 := by dsimp [e1b]; rw [← h4, he4]
  have hp : w 0 * w 1 * w 2 * w 3 * w 4 = 1 := by rw [← he5, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_five]; dsimp [e1]; rw [he1]
  · rw [Fin.sum_univ_five]; dsimp [e1, e2]; rw [he1, he2]; ring
  · rw [Fin.sum_univ_five]; dsimp [e1, e2]; rw [he1, he2, he3']; ring
  · rw [Fin.sum_univ_five]; dsimp [e1, e2]; rw [he1, he2, he3', he4']; ring
  · rw [Fin.sum_univ_five]; dsimp [e1, e2]; rw [he1, he2, he3', he4']; linear_combination 5 * hp

private lemma newton_neg_power_sums_5 (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    let e1 := elemSym 5 w 1
    let e1b := starRingEnd ℂ e1
    let e2 := elemSym 5 w 2
    let e2b := starRingEnd ℂ e2
    (∑ j : Fin 5, (w j)⁻¹ = e1b) ∧
    (∑ j : Fin 5, (w j)⁻¹ ^ 2 = e1b ^ 2 - 2 * e2b) ∧
    (∑ j : Fin 5, (w j)⁻¹ ^ 3 = e1b ^ 3 - 3 * e1b * e2b + 3 * e2) ∧
    (∑ j : Fin 5, (w j)⁻¹ ^ 4 = e1b ^ 4 - 4 * e1b ^ 2 * e2b + 4 * e1b * e2 + 2 * e2b ^ 2 - 4 * e1) ∧
    (∑ j : Fin 5, (w j)⁻¹ ^ 5 = e1b ^ 5 - 5 * e1b ^ 3 * e2b + 5 * e1b ^ 2 * e2 + 5 * e1b * e2b ^ 2 -
      5 * e1b * e1 - 5 * e2b * e2 + 5) := by
  intro e1 e1b e2 e2b
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := newton_power_sums_5 w hunit hprod
  have hinv : ∀ (r : ℕ), ∑ j : Fin 5, (w j)⁻¹ ^ r = starRingEnd ℂ (∑ j : Fin 5, w j ^ r) := by
    intro r
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_pow, conj_eq_inv_of_norm_eq_one (hunit j)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hinv 1; simp only [pow_one] at h; rw [h, hp1]
  · rw [hinv 2, hp2]; simp only [map_sub, map_pow, map_mul, map_ofNat]; rfl
  · rw [hinv 3, hp3]; simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, starRingEnd_self_apply]; rfl
  · rw [hinv 4, hp4]; simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, starRingEnd_self_apply]; rfl
  · rw [hinv 5, hp5]; simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, starRingEnd_self_apply]; rfl

private lemma q6_mul_conj_laurent (e1 e1b e2 e2b z : ℂ) (hz : z ≠ 0) :
    (6 - 3 * e1 * z⁻¹ + 2 * e2 * z⁻¹ ^ 2 - (3 / 2 : ℂ) * e2b * z⁻¹ ^ 3 +
      (6 / 5 : ℂ) * e1b * z⁻¹ ^ 4 - z⁻¹ ^ 5) *
    (6 - 3 * e1b * z + 2 * e2b * z ^ 2 - (3 / 2 : ℂ) * e2 * z ^ 3 +
      (6 / 5 : ℂ) * e1 * z ^ 4 - z ^ 5) =
    (37 + (261 / 25 : ℂ) * e1 * e1b + (25 / 4 : ℂ) * e2 * e2b) +
    ((-96 / 5 : ℂ) * e1b - (39 / 5 : ℂ) * e1 * e2b - 3 * e2 ^ 2) * z +
    ((-96 / 5 : ℂ) * e1 - (39 / 5 : ℂ) * e1b * e2 - 3 * e2b ^ 2) * z⁻¹ +
    ((27 / 2 : ℂ) * e2b + (69 / 10 : ℂ) * e1 * e2) * z ^ 2 +
    ((27 / 2 : ℂ) * e2 + (69 / 10 : ℂ) * e1b * e2b) * z⁻¹ ^ 2 +
    (-11 * e2 - (18 / 5 : ℂ) * e1 ^ 2) * z ^ 3 +
    (-11 * e2b - (18 / 5 : ℂ) * e1b ^ 2) * z⁻¹ ^ 3 +
    ((51 / 5 : ℂ) * e1) * z ^ 4 +
    ((51 / 5 : ℂ) * e1b) * z⁻¹ ^ 4 +
    (-6 : ℂ) * z ^ 5 +
    (-6 : ℂ) * z⁻¹ ^ 5 := by
  field_simp [hz]
  ring

/-- Exact 11-term polynomial expression for `Φ_{6,2}(w) - 1` on the unit circle with `∏ w j = 1`. -/
theorem degree6_unit_circle_11term (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    let e1 := elemSym 5 w 1
    let e1b := starRingEnd ℂ e1
    let e2 := elemSym 5 w 2
    let e2b := starRingEnd ℂ e2
    ((phiL2 6 w - 1 : ℝ) : ℂ) =
      (3 / 25 : ℂ) * e1 ^ 5 - (41 / 50 : ℂ) * e1 ^ 3 * e2 + (57 / 50 : ℂ) * e1 ^ 2 * e2b -
      (39 / 25 : ℂ) * e1 * e1b + (33 / 25 : ℂ) * e1 * e2 ^ 2 +
      (3 / 25 : ℂ) * e1b ^ 5 - (41 / 50 : ℂ) * e1b ^ 3 * e2b + (57 / 50 : ℂ) * e1b ^ 2 * e2 +
      (33 / 25 : ℂ) * e1b * e2b ^ 2 - (23 / 4 : ℂ) * e2 * e2b + 24 := by
  intro e1 e1b e2 e2b
  obtain ⟨h5, h4, h3⟩ := elemSym5_conj_duality w hunit hprod
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := newton_power_sums_5 w hunit hprod
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := newton_neg_power_sums_5 w hunit hprod
  have hq : ∀ j : Fin 5, (6 : ℂ) * dualSmaleQuotient 6 w j =
      6 - 3 * e1 * (w j)⁻¹ + 2 * e2 * (w j)⁻¹ ^ 2 - (3 / 2 : ℂ) * e2b * (w j)⁻¹ ^ 3 +
      (6 / 5 : ℂ) * e1b * (w j)⁻¹ ^ 4 - (w j)⁻¹ ^ 5 := by
    intro j
    unfold dualSmaleQuotient
    have hsc : ∀ m, elemSym 5 (fun k => w k / w j) m = elemSym 5 w m * (w j)⁻¹ ^ m := by
      intro m
      have : (fun k => w k / w j) = (fun k => w k * (w j)⁻¹) := by ext k; rw [div_eq_mul_inv]
      rw [this, elemSym_mul_scale]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hsc,
      elemSym_zero_right, h3, h4, h5]
    dsimp only [e1, e1b, e2, e2b]
    norm_num
    ring
  have hphi_c : ((phiL2 6 w - 1 : ℝ) : ℂ) =
      (1 / 5 : ℂ) * (∑ j : Fin 5, ((‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 : ℝ) : ℂ)) - 1 := by
    unfold phiL2
    push_cast
    norm_num
  rw [hphi_c]
  have hterm : ∀ j : Fin 5, ((‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 : ℝ) : ℂ) =
      (6 - 3 * e1 * (w j)⁻¹ + 2 * e2 * (w j)⁻¹ ^ 2 - (3 / 2 : ℂ) * e2b * (w j)⁻¹ ^ 3 +
        (6 / 5 : ℂ) * e1b * (w j)⁻¹ ^ 4 - (w j)⁻¹ ^ 5) *
      (6 - 3 * e1b * w j + 2 * e2b * w j ^ 2 - (3 / 2 : ℂ) * e2 * w j ^ 3 +
        (6 / 5 : ℂ) * e1 * w j ^ 4 - w j ^ 5) := by
    intro j
    have hconj : starRingEnd ℂ
        (6 - 3 * e1 * (w j)⁻¹ + 2 * e2 * (w j)⁻¹ ^ 2 - (3 / 2 : ℂ) * e2b * (w j)⁻¹ ^ 3 +
          (6 / 5 : ℂ) * e1b * (w j)⁻¹ ^ 4 - (w j)⁻¹ ^ 5) =
        6 - 3 * e1b * w j + 2 * e2b * w j ^ 2 - (3 / 2 : ℂ) * e2 * w j ^ 3 +
          (6 / 5 : ℂ) * e1 * w j ^ 4 - w j ^ 5 := by
      simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_inv₀, map_ofNat,
        conj_eq_inv_of_norm_eq_one (hunit j), inv_inv]
      dsimp only [e1b, e2b]
      simp only [starRingEnd_self_apply]
    rw [ofReal_norm_sq_eq_mul_conj, hq j, hconj]
  have hsum : ∑ j : Fin 5, ((‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 : ℝ) : ℂ) =
      5 * (37 + (261 / 25 : ℂ) * e1 * e1b + (25 / 4 : ℂ) * e2 * e2b) +
      ((-96 / 5 : ℂ) * e1b - (39 / 5 : ℂ) * e1 * e2b - 3 * e2 ^ 2) * (∑ j : Fin 5, w j) +
      ((-96 / 5 : ℂ) * e1 - (39 / 5 : ℂ) * e1b * e2 - 3 * e2b ^ 2) * (∑ j : Fin 5, (w j)⁻¹) +
      ((27 / 2 : ℂ) * e2b + (69 / 10 : ℂ) * e1 * e2) * (∑ j : Fin 5, w j ^ 2) +
      ((27 / 2 : ℂ) * e2 + (69 / 10 : ℂ) * e1b * e2b) * (∑ j : Fin 5, (w j)⁻¹ ^ 2) +
      (-11 * e2 - (18 / 5 : ℂ) * e1 ^ 2) * (∑ j : Fin 5, w j ^ 3) +
      (-11 * e2b - (18 / 5 : ℂ) * e1b ^ 2) * (∑ j : Fin 5, (w j)⁻¹ ^ 3) +
      ((51 / 5 : ℂ) * e1) * (∑ j : Fin 5, w j ^ 4) +
      ((51 / 5 : ℂ) * e1b) * (∑ j : Fin 5, (w j)⁻¹ ^ 4) +
      (-6 : ℂ) * (∑ j : Fin 5, w j ^ 5) +
      (-6 : ℂ) * (∑ j : Fin 5, (w j)⁻¹ ^ 5) := by
    rw [Finset.sum_congr rfl (fun j _ => (hterm j).trans (q6_mul_conj_laurent e1 e1b e2 e2b (w j) (unit_ne_zero (hunit j))))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hsum, hp1, hp2, hp3, hp4, hp5, hm1, hm2, hm3, hm4, hm5]
  ring

/-! ### Part 2: Exact 21-Square Rational SOS Identity for `n = 6` Equal-Modulus `L^2` -/

/-- One 5-point squared norm `∑ j : Fin 5, ‖a0 + a1*w_j + a2*w_j^2 + a3*w_j^3 + a4*w_j^4‖^2`. -/
noncomputable def sq5 (w : Fin 5 → ℂ) (a0 a1 a2 a3 a4 : ℂ) : ℝ :=
  ∑ j : Fin 5, ‖a0 + a1 * w j + a2 * w j ^ 2 + a3 * w j ^ 3 + a4 * w j ^ 4‖ ^ 2

lemma sq5_nonneg (w : Fin 5 → ℂ) (a0 a1 a2 a3 a4 : ℂ) : 0 ≤ sq5 w a0 a1 a2 a3 a4 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Exact algebraic expansion of `sq5 w a0 a1 a2 a3 a4` in terms of `(e1, e1b, e2, e2b)`. -/
private noncomputable def quadForm5 (e1 e1b e2 e2b a0 a1 a2 a3 a4 a0b a1b a2b a3b a4b : ℂ) : ℂ :=
  let p1 := e1
  let p2 := e1 ^ 2 - 2 * e2
  let p3 := e1 ^ 3 - 3 * e1 * e2 + 3 * e2b
  let p4 := e1 ^ 4 - 4 * e1 ^ 2 * e2 + 4 * e1 * e2b + 2 * e2 ^ 2 - 4 * e1b
  let p1b := e1b
  let p2b := e1b ^ 2 - 2 * e2b
  let p3b := e1b ^ 3 - 3 * e1b * e2b + 3 * e2
  let p4b := e1b ^ 4 - 4 * e1b ^ 2 * e2b + 4 * e1b * e2 + 2 * e2b ^ 2 - 4 * e1
  5 * (a0 * a0b + a1 * a1b + a2 * a2b + a3 * a3b + a4 * a4b) +
  p1 * (a1 * a0b + a2 * a1b + a3 * a2b + a4 * a3b) +
  p1b * (a0 * a1b + a1 * a2b + a2 * a3b + a3 * a4b) +
  p2 * (a2 * a0b + a3 * a1b + a4 * a2b) +
  p2b * (a0 * a2b + a1 * a3b + a2 * a4b) +
  p3 * (a3 * a0b + a4 * a1b) +
  p3b * (a0 * a3b + a1 * a4b) +
  p4 * (a4 * a0b) +
  p4b * (a0 * a4b)

private lemma sq5_cast_eq (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) (a0 a1 a2 a3 a4 : ℂ) :
    ((sq5 w a0 a1 a2 a3 a4 : ℝ) : ℂ) =
      quadForm5 (elemSym 5 w 1) (starRingEnd ℂ (elemSym 5 w 1))
        (elemSym 5 w 2) (starRingEnd ℂ (elemSym 5 w 2))
        a0 a1 a2 a3 a4
        (starRingEnd ℂ a0) (starRingEnd ℂ a1) (starRingEnd ℂ a2) (starRingEnd ℂ a3) (starRingEnd ℂ a4) := by
  obtain ⟨hp1, hp2, hp3, hp4, _⟩ := newton_power_sums_5 w hunit hprod
  obtain ⟨hm1, hm2, hm3, hm4, _⟩ := newton_neg_power_sums_5 w hunit hprod
  unfold sq5
  push_cast
  have hterm : ∀ j : Fin 5,
      ((‖a0 + a1 * w j + a2 * w j ^ 2 + a3 * w j ^ 3 + a4 * w j ^ 4‖ : ℂ) ^ 2) =
      (a0 * starRingEnd ℂ a0 + a1 * starRingEnd ℂ a1 + a2 * starRingEnd ℂ a2 +
        a3 * starRingEnd ℂ a3 + a4 * starRingEnd ℂ a4) +
      (a1 * starRingEnd ℂ a0 + a2 * starRingEnd ℂ a1 + a3 * starRingEnd ℂ a2 +
        a4 * starRingEnd ℂ a3) * w j +
      (a0 * starRingEnd ℂ a1 + a1 * starRingEnd ℂ a2 + a2 * starRingEnd ℂ a3 +
        a3 * starRingEnd ℂ a4) * (w j)⁻¹ +
      (a2 * starRingEnd ℂ a0 + a3 * starRingEnd ℂ a1 + a4 * starRingEnd ℂ a2) * w j ^ 2 +
      (a0 * starRingEnd ℂ a2 + a1 * starRingEnd ℂ a3 + a2 * starRingEnd ℂ a4) * (w j)⁻¹ ^ 2 +
      (a3 * starRingEnd ℂ a0 + a4 * starRingEnd ℂ a1) * w j ^ 3 +
      (a0 * starRingEnd ℂ a3 + a1 * starRingEnd ℂ a4) * (w j)⁻¹ ^ 3 +
      (a4 * starRingEnd ℂ a0) * w j ^ 4 +
      (a0 * starRingEnd ℂ a4) * (w j)⁻¹ ^ 4 := by
    intro j
    have hwj : w j ≠ 0 := unit_ne_zero (hunit j)
    rw [ofReal_norm_pow_two_eq_mul_conj]
    simp only [map_add, map_mul, map_pow, conj_eq_inv_of_norm_eq_one (hunit j)]
    field_simp [hwj]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4]
  unfold quadForm5
  ring

/-- Weight-0 residual block (6 squares). -/
noncomputable def deg6Block0Rest (w : Fin 5 → ℂ) : ℝ :=
  let e1 := elemSym 5 w 1
  let e1b := starRingEnd ℂ e1
  let e2 := elemSym 5 w 2
  let e2b := starRingEnd ℂ e2
  ((12971159 : ℝ) / (3650000 : ℝ)) * sq5 w (((20304407 : ℂ) / (25942318 : ℂ)) + ((15622 : ℂ) / (12971159 : ℂ)) * e1 * e1b) (((-78457709 : ℂ) / (129711590 : ℂ)) * e1b) (((10288355 : ℂ) / (25942318 : ℂ)) * e2b + ((3495531 : ℂ) / (129711590 : ℂ)) * e1b ^ 2) (((-32896973 : ℂ) / (129711590 : ℂ)) * e2 + ((-925495 : ℂ) / (25942318 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1) +
  ((6504106444041 : ℝ) / (9468946070000 : ℝ)) * sq5 w (((-28593895919243 : ℂ) / (65041064440410 : ℂ)) + ((128379615218 : ℂ) / (10840177406735 : ℂ)) * e1 * e1b) (((7741034339081 : ℂ) / (108401774067350 : ℂ)) * e1b) (((-848569012983 : ℂ) / (4336070962694 : ℂ)) * e2b + ((21496015432483 : ℂ) / (325205322202050 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-788292520481 : ℂ) / (21680354813470 : ℂ)) * e1 ^ 2) ((0 : ℂ)) +
  ((26596379206726137 : ℝ) / (7913329506916550 : ℝ)) * sq5 w (((812254707332979589 : ℂ) / (1773091947115075800 : ℂ)) + ((-37523143186590878 : ℂ) / (3324547400840767125 : ℂ)) * e1 * e1b) (((-785769926266284589 : ℂ) / (8865459735575379000 : ℂ)) * e1b) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-125518316806313131 : ℂ) / (5319275841345227400 : ℂ)) * e1b ^ 2) (((-50656435794923267 : ℂ) / (8865459735575379000 : ℂ)) * e1 ^ 2) ((0 : ℂ)) +
  ((2849583860205929681 : ℝ) / (236412259615343440000 : ℝ)) * sq5 w (((-6338612997181491887 : ℂ) / (14247919301029648405 : ℂ)) + ((-835158690635228288 : ℂ) / (213718789515444726075 : ℂ)) * e1 * e1b) (((10162925022372228487 : ℂ) / (71239596505148242025 : ℂ)) * e1b) (((-2001636021019400543 : ℂ) / (42743757903088945215 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ)) +
  ((15873286052581626443 : ℝ) / (8548751580617789043000 : ℝ)) * sq5 w (((-60781769921536472246 : ℂ) / (79366430262908132215 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) (((-19135407633278090184 : ℂ) / (396832151314540661075 : ℂ)) * e1b) (((110149458381286043 : ℂ) / (396832151314540661075 : ℂ)) * e1b ^ 2) ((0 : ℂ)) ((0 : ℂ)) +
  ((486010784543444462523 : ℝ) / (79366430262908132215000 : ℝ)) * sq5 w (((-123817403862858613901 : ℂ) / (186927224824401716355 : ℂ))) (((-63109820961543102454 : ℂ) / (934636124122008581775 : ℂ)) * e1b) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ)) ((0 : ℂ))

/-- Weight-1 block (7 squares). -/
noncomputable def deg6Block1 (w : Fin 5 → ℂ) : ℝ :=
  let e1 := elemSym 5 w 1
  let e1b := starRingEnd ℂ e1
  let e2 := elemSym 5 w 2
  let e2b := starRingEnd ℂ e2
  ((17 : ℝ) / (100 : ℝ)) * sq5 w (((1 : ℂ) / (5 : ℂ)) * e1) (((-599 : ℂ) / (850 : ℂ)) + ((-181 : ℂ) / (4250 : ℂ)) * e1 * e1b) (((133 : ℂ) / (850 : ℂ)) * e1b) (((641 : ℂ) / (2125 : ℂ)) * e2b + ((-12 : ℂ) / (125 : ℂ)) * e1b ^ 2) (((-107 : ℂ) / (4250 : ℂ)) * e1 ^ 2) +
  ((84651 : ℝ) / (170000 : ℝ)) * sq5 w ((0 : ℂ)) (((-441383 : ℂ) / (423255 : ℂ)) + ((18111 : ℂ) / (705425 : ℂ)) * e1 * e1b) (((1 : ℂ) / (5 : ℂ)) * e1b) (((-499031 : ℂ) / (2116275 : ℂ)) * e2b + ((5814 : ℂ) / (100775 : ℂ)) * e1b ^ 2) (((255 : ℂ) / (28217 : ℂ)) * e2 + ((6387 : ℂ) / (705425 : ℂ)) * e1 ^ 2) +
  ((7786951 : ℝ) / (14108500 : ℝ)) * sq5 w ((0 : ℂ)) (((-565365 : ℂ) / (7786951 : ℂ)) + ((1103761 : ℂ) / (389347550 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((-18140347 : ℂ) / (155739020 : ℂ)) * e2b + ((18682349 : ℂ) / (389347550 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-3217787 : ℂ) / (77869510 : ℂ)) * e1 ^ 2) +
  ((41475963313 : ℝ) / (1168042650000 : ℝ)) * sq5 w ((0 : ℂ)) (((485623562 : ℂ) / (41475963313 : ℂ)) + ((-2056918161 : ℂ) / (207379816565 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-5960738013 : ℂ) / (207379816565 : ℂ)) * e1b ^ 2) (((-374661201 : ℂ) / (207379816565 : ℂ)) * e1 ^ 2) +
  ((10502707161 : ℝ) / (5184495414125 : ℝ)) * sq5 w ((0 : ℂ)) (((-93047550155 : ℂ) / (84021657288 : ℂ)) + ((-2110721411 : ℂ) / (420108286440 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((3263249987 : ℂ) / (350090238700 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) +
  ((97677214319 : ℝ) / (84021657288000 : ℝ)) * sq5 w ((0 : ℂ)) (((-134083003085 : ℂ) / (97677214319 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((36405788766 : ℂ) / (2441930357975 : ℂ)) * e1b ^ 2) ((0 : ℂ)) +
  ((101208713283 : ℝ) / (48838607159500 : ℝ)) * sq5 w ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ))

/-- Weight-2 block (7 squares). -/
noncomputable def deg6Block2 (w : Fin 5 → ℂ) : ℝ :=
  let e1 := elemSym 5 w 1
  let e1b := starRingEnd ℂ e1
  let e2 := elemSym 5 w 2
  let e2b := starRingEnd ℂ e2
  ((82 : ℝ) / (125 : ℝ)) * sq5 w (((-141 : ℂ) / (3280 : ℂ)) * e2 + ((31 : ℂ) / (16400 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1) (((-781 : ℂ) / (656 : ℂ)) + ((23 : ℂ) / (8200 : ℂ)) * e1 * e1b) (((421 : ℂ) / (3280 : ℂ)) * e1b) (((-51 : ℂ) / (3280 : ℂ)) * e2b + ((11 : ℂ) / (16400 : ℂ)) * e1b ^ 2) +
  ((50619 : ℝ) / (131200 : ℝ)) * sq5 w (((1727 : ℂ) / (84365 : ℂ)) * e2 + ((-389 : ℂ) / (421825 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((-781 : ℂ) / (1077 : ℂ)) + ((46 : ℂ) / (26925 : ℂ)) * e1 * e1b) (((1 : ℂ) / (5 : ℂ)) * e1b) (((-947 : ℂ) / (16873 : ℂ)) * e2b + ((1047 : ℂ) / (421825 : ℂ)) * e1b ^ 2) +
  ((106359 : ℝ) / (8436500 : ℝ)) * sq5 w (((1 : ℂ) / (10 : ℂ)) * e2 + ((-13333 : ℂ) / (354530 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((42817 : ℂ) / (212718 : ℂ)) + ((-30362 : ℂ) / (2658975 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((674 : ℂ) / (177265 : ℂ)) * e2b + ((-4 : ℂ) / (7325 : ℂ)) * e1b ^ 2) +
  ((44631 : ℝ) / (3545300 : ℝ)) * sq5 w (((1646 : ℂ) / (1859625 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((911 : ℂ) / (4698 : ℂ)) + ((-646 : ℂ) / (58725 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-139997 : ℂ) / (3719250 : ℂ)) * e1b ^ 2) +
  ((58507 : ℝ) / (49590000 : ℝ)) * sq5 w (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((-328985 : ℂ) / (175521 : ℂ)) + ((26752 : ℂ) / (877605 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((6568 : ℂ) / (1462675 : ℂ)) * e1b ^ 2) +
  ((10282 : ℝ) / (7313375 : ℝ)) * sq5 w ((0 : ℂ)) ((0 : ℂ)) (((-24179 : ℂ) / (15423 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((8756 : ℂ) / (385575 : ℂ)) * e1b ^ 2) +
  ((65869 : ℝ) / (92538000 : ℝ)) * sq5 w ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2)

/-- The 20-square nonnegative residual part of the degree-6 unit-circle SOS certificate. -/
noncomputable def deg6UnitSosRest (w : Fin 5 → ℂ) : ℝ :=
  deg6Block0Rest w + deg6Block1 w + deg6Block2 w

lemma deg6UnitSosRest_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6UnitSosRest w := by
  have hsq : ∀ a0 a1 a2 a3 a4, 0 ≤ sq5 w a0 a1 a2 a3 a4 := fun a0 a1 a2 a3 a4 => sq5_nonneg w a0 a1 a2 a3 a4
  unfold deg6UnitSosRest deg6Block0Rest deg6Block1 deg6Block2
  dsimp only
  have : ∀ (c : ℝ) (x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact this _ _ (by norm_num) (hsq _ _ _ _ _))

private noncomputable def deg6Block0Alg (e1 e1b e2 e2b : ℂ) : ℂ :=
  ((12971159 : ℂ) / (3650000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((20304407 : ℂ) / (25942318 : ℂ)) + ((15622 : ℂ) / (12971159 : ℂ)) * e1 * e1b) (((-78457709 : ℂ) / (129711590 : ℂ)) * e1b) (((10288355 : ℂ) / (25942318 : ℂ)) * e2b + ((3495531 : ℂ) / (129711590 : ℂ)) * e1b ^ 2) (((-32896973 : ℂ) / (129711590 : ℂ)) * e2 + ((-925495 : ℂ) / (25942318 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1)
    (((20304407 : ℂ) / (25942318 : ℂ)) + ((15622 : ℂ) / (12971159 : ℂ)) * e1b * e1) (((-78457709 : ℂ) / (129711590 : ℂ)) * e1) (((10288355 : ℂ) / (25942318 : ℂ)) * e2 + ((3495531 : ℂ) / (129711590 : ℂ)) * e1 ^ 2) (((-32896973 : ℂ) / (129711590 : ℂ)) * e2b + ((-925495 : ℂ) / (25942318 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1b) +
  ((6504106444041 : ℂ) / (9468946070000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((-28593895919243 : ℂ) / (65041064440410 : ℂ)) + ((128379615218 : ℂ) / (10840177406735 : ℂ)) * e1 * e1b) (((7741034339081 : ℂ) / (108401774067350 : ℂ)) * e1b) (((-848569012983 : ℂ) / (4336070962694 : ℂ)) * e2b + ((21496015432483 : ℂ) / (325205322202050 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-788292520481 : ℂ) / (21680354813470 : ℂ)) * e1 ^ 2) ((0 : ℂ))
    (((-28593895919243 : ℂ) / (65041064440410 : ℂ)) + ((128379615218 : ℂ) / (10840177406735 : ℂ)) * e1b * e1) (((7741034339081 : ℂ) / (108401774067350 : ℂ)) * e1) (((-848569012983 : ℂ) / (4336070962694 : ℂ)) * e2 + ((21496015432483 : ℂ) / (325205322202050 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-788292520481 : ℂ) / (21680354813470 : ℂ)) * e1b ^ 2) ((0 : ℂ)) +
  ((26596379206726137 : ℂ) / (7913329506916550 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((812254707332979589 : ℂ) / (1773091947115075800 : ℂ)) + ((-37523143186590878 : ℂ) / (3324547400840767125 : ℂ)) * e1 * e1b) (((-785769926266284589 : ℂ) / (8865459735575379000 : ℂ)) * e1b) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-125518316806313131 : ℂ) / (5319275841345227400 : ℂ)) * e1b ^ 2) (((-50656435794923267 : ℂ) / (8865459735575379000 : ℂ)) * e1 ^ 2) ((0 : ℂ))
    (((812254707332979589 : ℂ) / (1773091947115075800 : ℂ)) + ((-37523143186590878 : ℂ) / (3324547400840767125 : ℂ)) * e1b * e1) (((-785769926266284589 : ℂ) / (8865459735575379000 : ℂ)) * e1) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-125518316806313131 : ℂ) / (5319275841345227400 : ℂ)) * e1 ^ 2) (((-50656435794923267 : ℂ) / (8865459735575379000 : ℂ)) * e1b ^ 2) ((0 : ℂ)) +
  ((2849583860205929681 : ℂ) / (236412259615343440000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((-6338612997181491887 : ℂ) / (14247919301029648405 : ℂ)) + ((-835158690635228288 : ℂ) / (213718789515444726075 : ℂ)) * e1 * e1b) (((10162925022372228487 : ℂ) / (71239596505148242025 : ℂ)) * e1b) (((-2001636021019400543 : ℂ) / (42743757903088945215 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ))
    (((-6338612997181491887 : ℂ) / (14247919301029648405 : ℂ)) + ((-835158690635228288 : ℂ) / (213718789515444726075 : ℂ)) * e1b * e1) (((10162925022372228487 : ℂ) / (71239596505148242025 : ℂ)) * e1) (((-2001636021019400543 : ℂ) / (42743757903088945215 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ)) +
  ((15873286052581626443 : ℂ) / (8548751580617789043000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((-60781769921536472246 : ℂ) / (79366430262908132215 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) (((-19135407633278090184 : ℂ) / (396832151314540661075 : ℂ)) * e1b) (((110149458381286043 : ℂ) / (396832151314540661075 : ℂ)) * e1b ^ 2) ((0 : ℂ)) ((0 : ℂ))
    (((-60781769921536472246 : ℂ) / (79366430262908132215 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1b * e1) (((-19135407633278090184 : ℂ) / (396832151314540661075 : ℂ)) * e1) (((110149458381286043 : ℂ) / (396832151314540661075 : ℂ)) * e1 ^ 2) ((0 : ℂ)) ((0 : ℂ)) +
  ((486010784543444462523 : ℂ) / (79366430262908132215000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((-123817403862858613901 : ℂ) / (186927224824401716355 : ℂ))) (((-63109820961543102454 : ℂ) / (934636124122008581775 : ℂ)) * e1b) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ)) ((0 : ℂ))
    (((-123817403862858613901 : ℂ) / (186927224824401716355 : ℂ))) (((-63109820961543102454 : ℂ) / (934636124122008581775 : ℂ)) * e1) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ)) ((0 : ℂ)) +
  ((1131453020614235475623 : ℂ) / (934636124122008581775000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((-1 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * e1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))
    ((-1 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * e1) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

private noncomputable def deg6Block1Alg (e1 e1b e2 e2b : ℂ) : ℂ :=
  ((17 : ℂ) / (100 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((1 : ℂ) / (5 : ℂ)) * e1) (((-599 : ℂ) / (850 : ℂ)) + ((-181 : ℂ) / (4250 : ℂ)) * e1 * e1b) (((133 : ℂ) / (850 : ℂ)) * e1b) (((641 : ℂ) / (2125 : ℂ)) * e2b + ((-12 : ℂ) / (125 : ℂ)) * e1b ^ 2) (((-107 : ℂ) / (4250 : ℂ)) * e1 ^ 2)
    (((1 : ℂ) / (5 : ℂ)) * e1b) (((-599 : ℂ) / (850 : ℂ)) + ((-181 : ℂ) / (4250 : ℂ)) * e1b * e1) (((133 : ℂ) / (850 : ℂ)) * e1) (((641 : ℂ) / (2125 : ℂ)) * e2 + ((-12 : ℂ) / (125 : ℂ)) * e1 ^ 2) (((-107 : ℂ) / (4250 : ℂ)) * e1b ^ 2) +
  ((84651 : ℂ) / (170000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) (((-441383 : ℂ) / (423255 : ℂ)) + ((18111 : ℂ) / (705425 : ℂ)) * e1 * e1b) (((1 : ℂ) / (5 : ℂ)) * e1b) (((-499031 : ℂ) / (2116275 : ℂ)) * e2b + ((5814 : ℂ) / (100775 : ℂ)) * e1b ^ 2) (((255 : ℂ) / (28217 : ℂ)) * e2 + ((6387 : ℂ) / (705425 : ℂ)) * e1 ^ 2)
    ((0 : ℂ)) (((-441383 : ℂ) / (423255 : ℂ)) + ((18111 : ℂ) / (705425 : ℂ)) * e1b * e1) (((1 : ℂ) / (5 : ℂ)) * e1) (((-499031 : ℂ) / (2116275 : ℂ)) * e2 + ((5814 : ℂ) / (100775 : ℂ)) * e1 ^ 2) (((255 : ℂ) / (28217 : ℂ)) * e2b + ((6387 : ℂ) / (705425 : ℂ)) * e1b ^ 2) +
  ((7786951 : ℂ) / (14108500 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) (((-565365 : ℂ) / (7786951 : ℂ)) + ((1103761 : ℂ) / (389347550 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((-18140347 : ℂ) / (155739020 : ℂ)) * e2b + ((18682349 : ℂ) / (389347550 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-3217787 : ℂ) / (77869510 : ℂ)) * e1 ^ 2)
    ((0 : ℂ)) (((-565365 : ℂ) / (7786951 : ℂ)) + ((1103761 : ℂ) / (389347550 : ℂ)) * e1b * e1) ((0 : ℂ)) (((-18140347 : ℂ) / (155739020 : ℂ)) * e2 + ((18682349 : ℂ) / (389347550 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-3217787 : ℂ) / (77869510 : ℂ)) * e1b ^ 2) +
  ((41475963313 : ℂ) / (1168042650000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) (((485623562 : ℂ) / (41475963313 : ℂ)) + ((-2056918161 : ℂ) / (207379816565 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-5960738013 : ℂ) / (207379816565 : ℂ)) * e1b ^ 2) (((-374661201 : ℂ) / (207379816565 : ℂ)) * e1 ^ 2)
    ((0 : ℂ)) (((485623562 : ℂ) / (41475963313 : ℂ)) + ((-2056918161 : ℂ) / (207379816565 : ℂ)) * e1b * e1) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-5960738013 : ℂ) / (207379816565 : ℂ)) * e1 ^ 2) (((-374661201 : ℂ) / (207379816565 : ℂ)) * e1b ^ 2) +
  ((10502707161 : ℂ) / (5184495414125 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) (((-93047550155 : ℂ) / (84021657288 : ℂ)) + ((-2110721411 : ℂ) / (420108286440 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((3263249987 : ℂ) / (350090238700 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2)
    ((0 : ℂ)) (((-93047550155 : ℂ) / (84021657288 : ℂ)) + ((-2110721411 : ℂ) / (420108286440 : ℂ)) * e1b * e1) ((0 : ℂ)) (((3263249987 : ℂ) / (350090238700 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) +
  ((97677214319 : ℂ) / (84021657288000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) (((-134083003085 : ℂ) / (97677214319 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((36405788766 : ℂ) / (2441930357975 : ℂ)) * e1b ^ 2) ((0 : ℂ))
    ((0 : ℂ)) (((-134083003085 : ℂ) / (97677214319 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1b * e1) ((0 : ℂ)) (((36405788766 : ℂ) / (2441930357975 : ℂ)) * e1 ^ 2) ((0 : ℂ)) +
  ((101208713283 : ℂ) / (48838607159500 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ))
    ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ))

private noncomputable def deg6Block2Alg (e1 e1b e2 e2b : ℂ) : ℂ :=
  ((82 : ℂ) / (125 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((-141 : ℂ) / (3280 : ℂ)) * e2 + ((31 : ℂ) / (16400 : ℂ)) * e1 ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1) (((-781 : ℂ) / (656 : ℂ)) + ((23 : ℂ) / (8200 : ℂ)) * e1 * e1b) (((421 : ℂ) / (3280 : ℂ)) * e1b) (((-51 : ℂ) / (3280 : ℂ)) * e2b + ((11 : ℂ) / (16400 : ℂ)) * e1b ^ 2)
    (((-141 : ℂ) / (3280 : ℂ)) * e2b + ((31 : ℂ) / (16400 : ℂ)) * e1b ^ 2) (((1 : ℂ) / (5 : ℂ)) * e1b) (((-781 : ℂ) / (656 : ℂ)) + ((23 : ℂ) / (8200 : ℂ)) * e1b * e1) (((421 : ℂ) / (3280 : ℂ)) * e1) (((-51 : ℂ) / (3280 : ℂ)) * e2 + ((11 : ℂ) / (16400 : ℂ)) * e1 ^ 2) +
  ((50619 : ℂ) / (131200 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((1727 : ℂ) / (84365 : ℂ)) * e2 + ((-389 : ℂ) / (421825 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((-781 : ℂ) / (1077 : ℂ)) + ((46 : ℂ) / (26925 : ℂ)) * e1 * e1b) (((1 : ℂ) / (5 : ℂ)) * e1b) (((-947 : ℂ) / (16873 : ℂ)) * e2b + ((1047 : ℂ) / (421825 : ℂ)) * e1b ^ 2)
    (((1727 : ℂ) / (84365 : ℂ)) * e2b + ((-389 : ℂ) / (421825 : ℂ)) * e1b ^ 2) ((0 : ℂ)) (((-781 : ℂ) / (1077 : ℂ)) + ((46 : ℂ) / (26925 : ℂ)) * e1b * e1) (((1 : ℂ) / (5 : ℂ)) * e1) (((-947 : ℂ) / (16873 : ℂ)) * e2 + ((1047 : ℂ) / (421825 : ℂ)) * e1 ^ 2) +
  ((106359 : ℂ) / (8436500 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((1 : ℂ) / (10 : ℂ)) * e2 + ((-13333 : ℂ) / (354530 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((42817 : ℂ) / (212718 : ℂ)) + ((-30362 : ℂ) / (2658975 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((674 : ℂ) / (177265 : ℂ)) * e2b + ((-4 : ℂ) / (7325 : ℂ)) * e1b ^ 2)
    (((1 : ℂ) / (10 : ℂ)) * e2b + ((-13333 : ℂ) / (354530 : ℂ)) * e1b ^ 2) ((0 : ℂ)) (((42817 : ℂ) / (212718 : ℂ)) + ((-30362 : ℂ) / (2658975 : ℂ)) * e1b * e1) ((0 : ℂ)) (((674 : ℂ) / (177265 : ℂ)) * e2 + ((-4 : ℂ) / (7325 : ℂ)) * e1 ^ 2) +
  ((44631 : ℂ) / (3545300 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((1646 : ℂ) / (1859625 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((911 : ℂ) / (4698 : ℂ)) + ((-646 : ℂ) / (58725 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2b + ((-139997 : ℂ) / (3719250 : ℂ)) * e1b ^ 2)
    (((1646 : ℂ) / (1859625 : ℂ)) * e1b ^ 2) ((0 : ℂ)) (((911 : ℂ) / (4698 : ℂ)) + ((-646 : ℂ) / (58725 : ℂ)) * e1b * e1) ((0 : ℂ)) (((1 : ℂ) / (10 : ℂ)) * e2 + ((-139997 : ℂ) / (3719250 : ℂ)) * e1 ^ 2) +
  ((58507 : ℂ) / (49590000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2) ((0 : ℂ)) (((-328985 : ℂ) / (175521 : ℂ)) + ((26752 : ℂ) / (877605 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((6568 : ℂ) / (1462675 : ℂ)) * e1b ^ 2)
    (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2) ((0 : ℂ)) (((-328985 : ℂ) / (175521 : ℂ)) + ((26752 : ℂ) / (877605 : ℂ)) * e1b * e1) ((0 : ℂ)) (((6568 : ℂ) / (1462675 : ℂ)) * e1 ^ 2) +
  ((10282 : ℂ) / (7313375 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) ((0 : ℂ)) (((-24179 : ℂ) / (15423 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1 * e1b) ((0 : ℂ)) (((8756 : ℂ) / (385575 : ℂ)) * e1b ^ 2)
    ((0 : ℂ)) ((0 : ℂ)) (((-24179 : ℂ) / (15423 : ℂ)) + ((1 : ℂ) / (25 : ℂ)) * e1b * e1) ((0 : ℂ)) (((8756 : ℂ) / (385575 : ℂ)) * e1 ^ 2) +
  ((65869 : ℂ) / (92538000 : ℂ)) * quadForm5 e1 e1b e2 e2b
    ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1b ^ 2)
    ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * e1 ^ 2)

set_option maxHeartbeats 1200000 in
private lemma deg6Block0Alg_eq (e1 e1b e2 e2b : ℂ) :
    deg6Block0Alg e1 e1b e2 e2b = ((1889 : ℂ) / (125 : ℂ)) + ((-16896 : ℂ) / (3125 : ℂ)) * e2 * e2b + ((642331 : ℂ) / (500000 : ℂ)) * e1b * e2b ^ 2 + ((55213 : ℂ) / (50000 : ℂ)) * e1b ^ 2 * e2 + ((-201509 : ℂ) / (250000 : ℂ)) * e1b ^ 3 * e2b + ((75193 : ℂ) / (625000 : ℂ)) * e1b ^ 5 + ((642331 : ℂ) / (500000 : ℂ)) * e1 * e2 ^ 2 + ((-5913 : ℂ) / (6250 : ℂ)) * e1 * e1b + ((41 : ℂ) / (3125 : ℂ)) * e1 * e1b * e2 * e2b + ((79 : ℂ) / (31250 : ℂ)) * e1 * e1b ^ 2 * e2b ^ 2 + ((-2541 : ℂ) / (625000 : ℂ)) * e1 * e1b ^ 3 * e2 + ((-234 : ℂ) / (78125 : ℂ)) * e1 * e1b ^ 4 * e2b + ((389 : ℂ) / (625000 : ℂ)) * e1 * e1b ^ 6 + ((55213 : ℂ) / (50000 : ℂ)) * e1 ^ 2 * e2b + ((79 : ℂ) / (31250 : ℂ)) * e1 ^ 2 * e1b * e2 ^ 2 + ((-281 : ℂ) / (6250 : ℂ)) * e1 ^ 2 * e1b ^ 2 + ((-201509 : ℂ) / (250000 : ℂ)) * e1 ^ 3 * e2 + ((-2541 : ℂ) / (625000 : ℂ)) * e1 ^ 3 * e1b * e2b + ((969 : ℂ) / (312500 : ℂ)) * e1 ^ 3 * e1b ^ 3 + ((-234 : ℂ) / (78125 : ℂ)) * e1 ^ 4 * e1b * e2 + ((75193 : ℂ) / (625000 : ℂ)) * e1 ^ 5 + ((389 : ℂ) / (625000 : ℂ)) * e1 ^ 6 * e1b := by
  unfold deg6Block0Alg quadForm5
  ring

set_option maxHeartbeats 1200000 in
private lemma deg6Block1Alg_eq (e1 e1b e2 e2b : ℂ) :
    deg6Block1Alg e1 e1b e2 e2b = ((1589 : ℂ) / (500 : ℂ)) + ((-3337 : ℂ) / (25000 : ℂ)) * e2 * e2b + ((23789 : ℂ) / (500000 : ℂ)) * e1b * e2b ^ 2 + ((999 : ℂ) / (50000 : ℂ)) * e1b ^ 2 * e2 + ((-3623 : ℂ) / (250000 : ℂ)) * e1b ^ 3 * e2b + ((-193 : ℂ) / (625000 : ℂ)) * e1b ^ 5 + ((23789 : ℂ) / (500000 : ℂ)) * e1 * e2 ^ 2 + ((-696 : ℂ) / (3125 : ℂ)) * e1 * e1b + ((-239 : ℂ) / (6250 : ℂ)) * e1 * e1b * e2 * e2b + ((-79 : ℂ) / (31250 : ℂ)) * e1 * e1b ^ 2 * e2b ^ 2 + ((1109 : ℂ) / (125000 : ℂ)) * e1 * e1b ^ 3 * e2 + ((234 : ℂ) / (78125 : ℂ)) * e1 * e1b ^ 4 * e2b + ((-389 : ℂ) / (625000 : ℂ)) * e1 * e1b ^ 6 + ((999 : ℂ) / (50000 : ℂ)) * e1 ^ 2 * e2b + ((-79 : ℂ) / (31250 : ℂ)) * e1 ^ 2 * e1b * e2 ^ 2 + ((883 : ℂ) / (62500 : ℂ)) * e1 ^ 2 * e1b ^ 2 + ((-3623 : ℂ) / (250000 : ℂ)) * e1 ^ 3 * e2 + ((1109 : ℂ) / (125000 : ℂ)) * e1 ^ 3 * e1b * e2b + ((-1091 : ℂ) / (312500 : ℂ)) * e1 ^ 3 * e1b ^ 3 + ((234 : ℂ) / (78125 : ℂ)) * e1 ^ 4 * e1b * e2 + ((-193 : ℂ) / (625000 : ℂ)) * e1 ^ 5 + ((-389 : ℂ) / (625000 : ℂ)) * e1 ^ 6 * e1b := by
  unfold deg6Block1Alg quadForm5
  ring

set_option maxHeartbeats 1200000 in
private lemma deg6Block2Alg_eq (e1 e1b e2 e2b : ℂ) :
    deg6Block2Alg e1 e1b e2 e2b = ((571 : ℂ) / (100 : ℂ)) + ((-1049 : ℂ) / (5000 : ℂ)) * e2 * e2b + ((-153 : ℂ) / (12500 : ℂ)) * e1b * e2b ^ 2 + ((197 : ℂ) / (12500 : ℂ)) * e1b ^ 2 * e2 + ((33 : ℂ) / (62500 : ℂ)) * e1b ^ 3 * e2b + ((-153 : ℂ) / (12500 : ℂ)) * e1 * e2 ^ 2 + ((-489 : ℂ) / (1250 : ℂ)) * e1 * e1b + ((157 : ℂ) / (6250 : ℂ)) * e1 * e1b * e2 * e2b + ((-751 : ℂ) / (156250 : ℂ)) * e1 * e1b ^ 3 * e2 + ((197 : ℂ) / (12500 : ℂ)) * e1 ^ 2 * e2b + ((1927 : ℂ) / (62500 : ℂ)) * e1 ^ 2 * e1b ^ 2 + ((33 : ℂ) / (62500 : ℂ)) * e1 ^ 3 * e2 + ((-751 : ℂ) / (156250 : ℂ)) * e1 ^ 3 * e1b * e2b + ((61 : ℂ) / (156250 : ℂ)) * e1 ^ 3 * e1b ^ 3 := by
  unfold deg6Block2Alg quadForm5
  ring

private lemma deg6_unit_poly_eq_sos_alg (e1 e1b e2 e2b : ℂ) :
    (3 / 25 : ℂ) * e1 ^ 5 - (41 / 50 : ℂ) * e1 ^ 3 * e2 + (57 / 50 : ℂ) * e1 ^ 2 * e2b -
      (39 / 25 : ℂ) * e1 * e1b + (33 / 25 : ℂ) * e1 * e2 ^ 2 +
      (3 / 25 : ℂ) * e1b ^ 5 - (41 / 50 : ℂ) * e1b ^ 3 * e2b + (57 / 50 : ℂ) * e1b ^ 2 * e2 +
      (33 / 25 : ℂ) * e1b * e2b ^ 2 - (23 / 4 : ℂ) * e2 * e2b + 24 =
    deg6Block0Alg e1 e1b e2 e2b + deg6Block1Alg e1 e1b e2 e2b + deg6Block2Alg e1 e1b e2 e2b := by
  rw [deg6Block0Alg_eq, deg6Block1Alg_eq, deg6Block2Alg_eq]
  ring

private lemma deg6Block0_cast (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    ((deg6Block0Rest w + ((1131453020614235475623 : ℝ) / (934636124122008581775000 : ℝ)) * sq5 w (-1 : ℂ) (((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 w 1)) 0 0 0 : ℝ) : ℂ) =
      deg6Block0Alg (elemSym 5 w 1) (starRingEnd ℂ (elemSym 5 w 1))
        (elemSym 5 w 2) (starRingEnd ℂ (elemSym 5 w 2)) := by
  unfold deg6Block0Rest deg6Block0Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    sq5_cast_eq w hunit hprod]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply]

private lemma deg6Block1_cast (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    ((deg6Block1 w : ℝ) : ℂ) =
      deg6Block1Alg (elemSym 5 w 1) (starRingEnd ℂ (elemSym 5 w 1))
        (elemSym 5 w 2) (starRingEnd ℂ (elemSym 5 w 2)) := by
  unfold deg6Block1 deg6Block1Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    sq5_cast_eq w hunit hprod]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply]

private lemma deg6Block2_cast (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    ((deg6Block2 w : ℝ) : ℂ) =
      deg6Block2Alg (elemSym 5 w 1) (starRingEnd ℂ (elemSym 5 w 1))
        (elemSym 5 w 2) (starRingEnd ℂ (elemSym 5 w 2)) := by
  unfold deg6Block2 deg6Block2Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    sq5_cast_eq w hunit hprod]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply]

/-- **Exact Degree-6 Unit-Circle 21-Square Rational SOS Identity** (for `‖w j‖ = 1`, `∏ w j = 1`):
    `Φ_{6,2}(w) - 1 = deg6UnitSosRest w + D_last * ∑ j, ‖(conj e1 / 5) * w j - 1‖^2`. -/
theorem degree6_unit_circle_sos_identity (w : Fin 5 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 5, w j = 1) :
    phiL2 6 w - 1 = deg6UnitSosRest w +
      ((1131453020614235475623 : ℝ) / (934636124122008581775000 : ℝ)) * ∑ j : Fin 5, ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 w 1) * w j - 1‖ ^ 2 := by
  have hlast_sq : ∑ j : Fin 5, ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 w 1) * w j - 1‖ ^ 2 =
      sq5 w (-1 : ℂ) (((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 w 1)) 0 0 0 := by
    unfold sq5
    apply Finset.sum_congr rfl; intro j _; congr 2; ring
  rw [hlast_sq]
  apply Complex.ofReal_injective
  rw [degree6_unit_circle_11term w hunit hprod]
  rw [deg6_unit_poly_eq_sos_alg]
  rw [← deg6Block0_cast w hunit hprod, ← deg6Block1_cast w hunit hprod, ← deg6Block2_cast w hunit hprod]
  unfold deg6UnitSosRest
  push_cast
  ring

/-! ### Part 3: Equal-Modulus `L^2` Theorem for `n = 6` and Literal `P : ℂ[X]` Lift -/

/-- **Equal-Modulus `L^2` Dual Smale Theorem for `n = 6` (on `w : Fin 5 → ℂ`)**,
    with strict equality iff `w 0 = w 1 = w 2 = w 3 = w 4`. -/
theorem degree6_equal_modulus_L2 (w : Fin 5 → ℂ) {R : ℝ} (hR : 0 < R) (heq : ∀ j, ‖w j‖ = R) :
    1 ≤ phiL2 6 w ∧ (phiL2 6 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4) := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  set z : Fin 5 → ℂ := fun k => (R : ℂ)⁻¹ * w k
  have hunit_z : ∀ j, ‖z j‖ = 1 := by
    intro j
    simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      heq j, inv_mul_cancel₀ (ne_of_gt hR)]
  set θ : Fin 5 → ℝ := fun k => Complex.arg (z k)
  set avg : ℝ := (θ 0 + θ 1 + θ 2 + θ 3 + θ 4) / 5
  set c : ℂ := Complex.exp (((-avg : ℝ) : ℂ) * Complex.I)
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  set u : Fin 5 → ℂ := fun k => c * z k
  have hunit_u : ∀ j, ‖u j‖ = 1 := by
    intro j
    dsimp only [u, c]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hunit_z j, mul_one]
  have hprod_u : ∏ j : Fin 5, u j = 1 := by
    have hcu : ∀ k : Fin 5, u k = Complex.exp (((θ k - avg : ℝ) : ℂ) * Complex.I) := by
      intro k
      dsimp only [u, c, θ]
      conv_lhs => rw [← unit_eq_exp_arg (hunit_z k)]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Fin.prod_univ_five, hcu 0, hcu 1, hcu 2, hcu 3, hcu 4,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : (((θ 0 - avg : ℝ) : ℂ) * Complex.I) + (((θ 1 - avg : ℝ) : ℂ) * Complex.I) +
        (((θ 2 - avg : ℝ) : ℂ) * Complex.I) + (((θ 3 - avg : ℝ) : ℂ) * Complex.I) +
        (((θ 4 - avg : ℝ) : ℂ) * Complex.I) = 0 := by
      dsimp only [avg]; push_cast; ring
    rw [hzero, Complex.exp_zero]
  have hsc : phiL2 6 w = phiL2 6 u := by
    rw [← phiL2_scale (n := 6) w (inv_ne_zero hRne), ← phiL2_scale (n := 6) z hc0]
  rw [hsc]
  have hid := degree6_unit_circle_sos_identity u hunit_u hprod_u
  have hrest := deg6UnitSosRest_nonneg u
  have hDpos : (0 : ℝ) < ((1131453020614235475623 : ℝ) / (934636124122008581775000 : ℝ)) := by norm_num
  have hsum_nn : 0 ≤ ∑ j : Fin 5, ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u j - 1‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hge : 1 ≤ phiL2 6 u := by nlinarith
  refine ⟨hge, ?_⟩
  constructor
  · intro h1
    have hsum0 : ∑ j : Fin 5, ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u j - 1‖ ^ 2 = 0 := by
      nlinarith
    have hall : ∀ j : Fin 5, ((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u j = 1 := by
      intro j
      have hle : ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u j - 1‖ ^ 2 = 0 := by
        have hmem := Finset.single_le_sum (f := fun k : Fin 5 => ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u k - 1‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hnn : 0 ≤ ‖((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) * u j - 1‖ ^ 2 := sq_nonneg _
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hle))
    have hfac_ne : ((1 : ℂ) / (5 : ℂ)) * starRingEnd ℂ (elemSym 5 u 1) ≠ 0 := by
      intro h0
      have := hall 0
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hu_eq : ∀ i j : Fin 5, u i = u j := by
      intro i j
      exact mul_left_cancel₀ hfac_ne ((hall i).trans (hall j).symm)
    have hw_eq : ∀ i j : Fin 5, w i = w j := by
      intro i j
      have hzi : z i = z j := mul_left_cancel₀ hc0 (hu_eq i j)
      exact mul_left_cancel₀ (inv_ne_zero hRne) hzi
    exact ⟨hw_eq 0 1, hw_eq 1 2, hw_eq 2 3, hw_eq 3 4⟩
  · rintro ⟨h01, h12, h23, h34⟩
    have hu01 : u 0 = u 1 := by simp [u, z, h01]
    have hu12 : u 1 = u 2 := by simp [u, z, h12]
    have hu23 : u 2 = u 3 := by simp [u, z, h23]
    have hu34 : u 3 = u 4 := by simp [u, z, h34]
    have hu_const : u = fun _ : Fin 5 => u 0 := by
      ext k; fin_cases k
      · rfl
      · exact hu01.symm
      · exact (hu01.trans hu12).symm
      · exact (hu01.trans (hu12.trans hu23)).symm
      · exact (hu01.trans (hu12.trans (hu23.trans hu34))).symm
    have hq_const : ∀ j : Fin 5, (6 : ℂ) * dualSmaleQuotient 6 u j = 1 := by
      intro j
      have hu0 : u 0 ≠ 0 := unit_ne_zero (hunit_u 0)
      unfold dualSmaleQuotient
      rw [hu_const]
      have hdiv : (fun _ : Fin 5 => u 0 / u 0) = (fun _ : Fin 5 => (1 : ℂ)) := by
        ext _; exact div_self hu0
      rw [hdiv]
      simp [Finset.sum_range_succ, elemSym_const]
      norm_num [Nat.choose]
    unfold phiL2
    have h6 : ((6 : ℕ) : ℂ) = 6 := by norm_num
    simp_rw [h6, hq_const, norm_one]
    norm_num

/-- **LITERAL `P : ℂ[X]` THEOREM (Equal-Modulus `L^2` Dual Smale for `n = 6`)**:
    For EVERY normalized degree-6 polynomial `P : ℂ[X]` whose critical points all lie on a
    circle `‖ζ‖ = R` (`R > 0`):
      1. `1 ≤ polyPhiLp 6 2 P`, and
      2. `polyPhiLp 6 2 P = 1` iff `P` is the unique extremal sextic. -/
theorem degree6_equal_modulus_L2_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 6) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R) (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    1 ≤ polyPhiLp 6 2 P ∧
      (polyPhiLp 6 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 6) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hweq : ∀ j : Fin 5, ‖w j‖ = R⁻¹ := by
    intro j
    have hcr : (derivative P).eval (w j)⁻¹ = 0 := by rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    have hnj := heq (w j)⁻¹ hcr
    rw [norm_inv] at hnj; rw [← hnj, inv_inv]
  rw [polyPhiLp_eq_phiLp (n := 6) 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree6_equal_modulus_L2 w (inv_pos.mpr hR) hweq
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12, h23, h34⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 5 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 6) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 6 w = polyFromInvCrits 6 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 6) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2], by rw [hwc 2, hwc 3], by rw [hwc 3, hwc 4]⟩

end DualSmaleLp
