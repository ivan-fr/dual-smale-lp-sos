/-
  DualSmaleLp/Degree7EqualModulusL2.lean

  Exact, pure algebraic Sum-of-Squares proof of the Equal-Modulus `L^2` Dual Smale
  Mean Value Inequality for ALL degree-7 polynomials (`n = 7`), with strict uniqueness
  of the extremal septic `P_7`:
    ∀ P : ℂ[X], deg P = 7, P(0) = 0, P'(0) = 1, (∀ ζ, P'(ζ) = 0 → ‖ζ‖ = R) →
      1 ≤ Φ_{7,2}(P) ∧ (Φ_{7,2}(P) = 1 ↔ P is extremal).

  Proof architecture:
  1. Rotate unit-circle inverse critical points `w : Fin 6 → ℂ` so that `∏ j, w j = 1`.
     Then `e_6 = 1`, `e_5 = conj e_1`, `e_4 = conj e_2`, and `e_3 = conj e_3 ∈ ℝ`,
     reducing `Φ_{7,2}(w) - 1` via Newton's identities to an exact 18-term degree-6
     polynomial in the normalized coordinates
       `(E1, E1b, E2, E2b, E3) = (e_1/6, conj e_1/6, e_2/15, conj e_2/15, e_3/20)`.
  2. Exact strictly-positive-definite 36-square rational SOS identity (`3` weight blocks
     `W = 0, 1, 2` under the `ℤ/6ℤ` grading, 12 squares per block, factored into twelve
     3-square lemmas verified purely by `ring`), with final positive square
     `D_last * ∑ j, ‖(conj e_1 / 6) * w j - 1‖^2` yielding immediate 1-line strict
     uniqueness `w 0 = w 1 = w 2 = w 3 = w 4 = w 5`.
-/

import DualSmaleLp.Defs
import DualSmaleLp.EqualModulusL2

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Unit-Circle Newton Identities and 18-Term Formula for `n = 7` -/

private lemma unit_ne_zero_7 {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; norm_num at hz

private lemma elemSym6_eval (w : Fin 6 → ℂ) :
    elemSym 6 w 1 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ∧
    elemSym 6 w 2 =
      w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 0 * w 4 + w 0 * w 5 +
      w 1 * w 2 + w 1 * w 3 + w 1 * w 4 + w 1 * w 5 +
      w 2 * w 3 + w 2 * w 4 + w 2 * w 5 +
      w 3 * w 4 + w 3 * w 5 + w 4 * w 5 ∧
    elemSym 6 w 3 =
      w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 1 * w 4 + w 0 * w 1 * w 5 +
      w 0 * w 2 * w 3 + w 0 * w 2 * w 4 + w 0 * w 2 * w 5 +
      w 0 * w 3 * w 4 + w 0 * w 3 * w 5 + w 0 * w 4 * w 5 +
      w 1 * w 2 * w 3 + w 1 * w 2 * w 4 + w 1 * w 2 * w 5 +
      w 1 * w 3 * w 4 + w 1 * w 3 * w 5 + w 1 * w 4 * w 5 +
      w 2 * w 3 * w 4 + w 2 * w 3 * w 5 + w 2 * w 4 * w 5 + w 3 * w 4 * w 5 ∧
    elemSym 6 w 4 =
      w 0 * w 1 * w 2 * w 3 + w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 5 +
      w 0 * w 1 * w 3 * w 4 + w 0 * w 1 * w 3 * w 5 + w 0 * w 1 * w 4 * w 5 +
      w 0 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 5 + w 0 * w 2 * w 4 * w 5 +
      w 0 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 + w 1 * w 2 * w 3 * w 5 +
      w 1 * w 2 * w 4 * w 5 + w 1 * w 3 * w 4 * w 5 + w 2 * w 3 * w 4 * w 5 ∧
    elemSym 6 w 5 =
      w 0 * w 1 * w 2 * w 3 * w 4 + w 0 * w 1 * w 2 * w 3 * w 5 +
      w 0 * w 1 * w 2 * w 4 * w 5 + w 0 * w 1 * w 3 * w 4 * w 5 +
      w 0 * w 2 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 * w 5 ∧
    elemSym 6 w 6 = w 0 * w 1 * w 2 * w 3 * w 4 * w 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [elemSym] <;> ring

private lemma elemSym6_conj_duality (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    elemSym 6 w 6 = 1 ∧
    elemSym 6 w 5 = starRingEnd ℂ (elemSym 6 w 1) ∧
    elemSym 6 w 4 = starRingEnd ℂ (elemSym 6 w 2) ∧
    elemSym 6 w 3 = starRingEnd ℂ (elemSym 6 w 3) := by
  have hw0 : w 0 ≠ 0 := unit_ne_zero_7 (hunit 0)
  have hw1 : w 1 ≠ 0 := unit_ne_zero_7 (hunit 1)
  have hw2 : w 2 ≠ 0 := unit_ne_zero_7 (hunit 2)
  have hw3 : w 3 ≠ 0 := unit_ne_zero_7 (hunit 3)
  have hw4 : w 4 ≠ 0 := unit_ne_zero_7 (hunit 4)
  have hw5 : w 5 ≠ 0 := unit_ne_zero_7 (hunit 5)
  have hc0 : starRingEnd ℂ (w 0) = (w 0)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 0)
  have hc1 : starRingEnd ℂ (w 1) = (w 1)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 1)
  have hc2 : starRingEnd ℂ (w 2) = (w 2)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 2)
  have hc3 : starRingEnd ℂ (w 3) = (w 3)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 3)
  have hc4 : starRingEnd ℂ (w 4) = (w 4)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 4)
  have hc5 : starRingEnd ℂ (w 5) = (w 5)⁻¹ := conj_eq_inv_of_norm_eq_one (hunit 5)
  have hp : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 = 1 := by
    rw [Fin.prod_univ_six] at hprod; linear_combination hprod
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := elemSym6_eval w
  refine ⟨by rw [he6, hp], ?_, ?_, ?_⟩
  · rw [he5, he1]
    simp only [map_add, hc0, hc1, hc2, hc3, hc4, hc5]
    field_simp [hw0, hw1, hw2, hw3, hw4, hw5]
    linear_combination (w 1 * w 2 * w 3 * w 4 * w 5 + w 0 * w 2 * w 3 * w 4 * w 5 +
      w 0 * w 1 * w 3 * w 4 * w 5 + w 0 * w 1 * w 2 * w 4 * w 5 +
      w 0 * w 1 * w 2 * w 3 * w 5 + w 0 * w 1 * w 2 * w 3 * w 4) * hp
  · rw [he4, he2]
    simp only [map_add, map_mul, hc0, hc1, hc2, hc3, hc4, hc5]
    field_simp [hw0, hw1, hw2, hw3, hw4, hw5]
    linear_combination (w 0 * w 1 * w 2 * w 3 + w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 5 +
      w 0 * w 1 * w 3 * w 4 + w 0 * w 1 * w 3 * w 5 + w 0 * w 1 * w 4 * w 5 +
      w 0 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 5 + w 0 * w 2 * w 4 * w 5 +
      w 0 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 + w 1 * w 2 * w 3 * w 5 +
      w 1 * w 2 * w 4 * w 5 + w 1 * w 3 * w 4 * w 5 + w 2 * w 3 * w 4 * w 5) * hp
  · rw [he3]
    simp only [map_add, map_mul, hc0, hc1, hc2, hc3, hc4, hc5]
    field_simp [hw0, hw1, hw2, hw3, hw4, hw5]
    linear_combination (w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 1 * w 4 + w 0 * w 1 * w 5 +
      w 0 * w 2 * w 3 + w 0 * w 2 * w 4 + w 0 * w 2 * w 5 +
      w 0 * w 3 * w 4 + w 0 * w 3 * w 5 + w 0 * w 4 * w 5 +
      w 1 * w 2 * w 3 + w 1 * w 2 * w 4 + w 1 * w 2 * w 5 +
      w 1 * w 3 * w 4 + w 1 * w 3 * w 5 + w 1 * w 4 * w 5 +
      w 2 * w 3 * w 4 + w 2 * w 3 * w 5 + w 2 * w 4 * w 5 + w 3 * w 4 * w 5) * hp


set_option maxHeartbeats 1200000 in
private lemma newton_power_sums_6 (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    let E1 := elemSym 6 w 1 / 6
    let E1b := starRingEnd ℂ E1
    let E2 := elemSym 6 w 2 / 15
    let E2b := starRingEnd ℂ E2
    let E3 := elemSym 6 w 3 / 20
    (∑ j : Fin 6, w j = (6 : ℂ) * E1) ∧
    (∑ j : Fin 6, w j ^ 2 = (36 : ℂ) * E1 ^ 2 + (-30 : ℂ) * E2) ∧
    (∑ j : Fin 6, w j ^ 3 = (216 : ℂ) * E1 ^ 3 + (-270 : ℂ) * E1 * E2 + (60 : ℂ) * E3) ∧
    (∑ j : Fin 6, w j ^ 4 = (1296 : ℂ) * E1 ^ 4 + (-2160 : ℂ) * E1 ^ 2 * E2 + (480 : ℂ) * E1 * E3 + (450 : ℂ) * E2 ^ 2 + (-60 : ℂ) * E2b) ∧
    (∑ j : Fin 6, w j ^ 5 = (7776 : ℂ) * E1 ^ 5 + (-16200 : ℂ) * E1 ^ 3 * E2 + (3600 : ℂ) * E1 ^ 2 * E3 + (6750 : ℂ) * E1 * E2 ^ 2 + (-450 : ℂ) * E1 * E2b + (30 : ℂ) * E1b + (-1500 : ℂ) * E2 * E3) ∧
    (∑ j : Fin 6, w j ^ 6 = (46656 : ℂ) * E1 ^ 6 + (-116640 : ℂ) * E1 ^ 4 * E2 + (25920 : ℂ) * E1 ^ 3 * E3 + (72900 : ℂ) * E1 ^ 2 * E2 ^ 2 + (-3240 : ℂ) * E1 ^ 2 * E2b + (216 : ℂ) * E1 * E1b + (-21600 : ℂ) * E1 * E2 * E3 + (-6750 : ℂ) * E2 ^ 3 + (1350 : ℂ) * E2 * E2b + (1200 : ℂ) * E3 ^ 2 + (-6 : ℂ)) := by
  intro E1 E1b E2 E2b E3
  obtain ⟨h6, h5, h4, h3⟩ := elemSym6_conj_duality w hunit hprod
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := elemSym6_eval w
  have hE1 : elemSym 6 w 1 = 6 * E1 := by dsimp [E1]; ring
  have hE2 : elemSym 6 w 2 = 15 * E2 := by dsimp [E2]; ring
  have hE3 : elemSym 6 w 3 = 20 * E3 := by dsimp [E3]; ring
  have hE2b : elemSym 6 w 4 = 15 * E2b := by
    rw [h4]; dsimp [E2b, E2]; rw [map_div₀, map_ofNat]; ring
  have hE1b : elemSym 6 w 5 = 6 * E1b := by
    rw [h5]; dsimp [E1b, E1]; rw [map_div₀, map_ofNat]; ring
  have h1' : 6 * E1 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by rw [← hE1, he1]
  have h2' : 15 * E2 = w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 0 * w 4 + w 0 * w 5 +
      w 1 * w 2 + w 1 * w 3 + w 1 * w 4 + w 1 * w 5 +
      w 2 * w 3 + w 2 * w 4 + w 2 * w 5 + w 3 * w 4 + w 3 * w 5 + w 4 * w 5 := by rw [← hE2, he2]
  have h3' : 20 * E3 = w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 1 * w 4 + w 0 * w 1 * w 5 +
      w 0 * w 2 * w 3 + w 0 * w 2 * w 4 + w 0 * w 2 * w 5 +
      w 0 * w 3 * w 4 + w 0 * w 3 * w 5 + w 0 * w 4 * w 5 +
      w 1 * w 2 * w 3 + w 1 * w 2 * w 4 + w 1 * w 2 * w 5 +
      w 1 * w 3 * w 4 + w 1 * w 3 * w 5 + w 1 * w 4 * w 5 +
      w 2 * w 3 * w 4 + w 2 * w 3 * w 5 + w 2 * w 4 * w 5 + w 3 * w 4 * w 5 := by rw [← hE3, he3]
  have h4' : 15 * E2b = w 0 * w 1 * w 2 * w 3 + w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 5 +
      w 0 * w 1 * w 3 * w 4 + w 0 * w 1 * w 3 * w 5 + w 0 * w 1 * w 4 * w 5 +
      w 0 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 5 + w 0 * w 2 * w 4 * w 5 +
      w 0 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 + w 1 * w 2 * w 3 * w 5 +
      w 1 * w 2 * w 4 * w 5 + w 1 * w 3 * w 4 * w 5 + w 2 * w 3 * w 4 * w 5 := by rw [← hE2b, he4]
  have h5' : 6 * E1b = w 0 * w 1 * w 2 * w 3 * w 4 + w 0 * w 1 * w 2 * w 3 * w 5 +
      w 0 * w 1 * w 2 * w 4 * w 5 + w 0 * w 1 * w 3 * w 4 * w 5 +
      w 0 * w 2 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 * w 5 := by rw [← hE1b, he5]
  have h6' : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 = 1 := by rw [← he6, h6]
  -- Prove Newton recurrence p_k from characteristic polynomial ∏ (z - w_i) = 0!
  have hfac : ∀ z : ℂ, (z - w 0) * (z - w 1) * (z - w 2) * (z - w 3) * (z - w 4) * (z - w 5) =
      z ^ 6 - 6 * E1 * z ^ 5 + 15 * E2 * z ^ 4 - 20 * E3 * z ^ 3 +
      15 * E2b * z ^ 2 - 6 * E1b * z + 1 := by
    intro z; rw [h1', h2', h3', h4', h5', ← h6']; ring
  have hchar : ∀ j : Fin 6, w j ^ 6 - 6 * E1 * w j ^ 5 + 15 * E2 * w j ^ 4 - 20 * E3 * w j ^ 3 +
      15 * E2b * w j ^ 2 - 6 * E1b * w j + 1 = 0 := by
    intro j; rw [← hfac (w j)]; fin_cases j <;> simp
  have hp1 : ∑ j : Fin 6, w j = 6 * E1 := by rw [Fin.sum_univ_six, h1']
  have hp2 : ∑ j : Fin 6, w j ^ 2 = (6 * E1) ^ 2 - 2 * (15 * E2) := by
    rw [Fin.sum_univ_six, h1', h2']; ring
  have hp3 : ∑ j : Fin 6, w j ^ 3 = (6 * E1) * (∑ j : Fin 6, w j ^ 2) -
      (15 * E2) * (∑ j : Fin 6, w j) + 3 * (20 * E3) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, h1', h2', h3']; ring
  have hp4 : ∑ j : Fin 6, w j ^ 4 = (6 * E1) * (∑ j : Fin 6, w j ^ 3) -
      (15 * E2) * (∑ j : Fin 6, w j ^ 2) + (20 * E3) * (∑ j : Fin 6, w j) - 4 * (15 * E2b) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, h1', h2', h3', h4']; ring
  have hp5 : ∑ j : Fin 6, w j ^ 5 = (6 * E1) * (∑ j : Fin 6, w j ^ 4) -
      (15 * E2) * (∑ j : Fin 6, w j ^ 3) + (20 * E3) * (∑ j : Fin 6, w j ^ 2) -
      (15 * E2b) * (∑ j : Fin 6, w j) + 5 * (6 * E1b) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six,
      h1', h2', h3', h4', h5']; ring
  have hp6 : ∑ j : Fin 6, w j ^ 6 = (6 * E1) * (∑ j : Fin 6, w j ^ 5) -
      (15 * E2) * (∑ j : Fin 6, w j ^ 4) + (20 * E3) * (∑ j : Fin 6, w j ^ 3) -
      (15 * E2b) * (∑ j : Fin 6, w j ^ 2) + (6 * E1b) * (∑ j : Fin 6, w j) - 6 := by
    have hsum0 : ∑ j : Fin 6, (w j ^ 6 - 6 * E1 * w j ^ 5 + 15 * E2 * w j ^ 4 - 20 * E3 * w j ^ 3 +
        15 * E2b * w j ^ 2 - 6 * E1b * w j + 1) = 0 := Finset.sum_eq_zero (fun j _ => hchar j)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hsum0
    linear_combination hsum0
  refine ⟨hp1, by rw [hp2]; ring, by rw [hp3, hp2, hp1]; ring,
    by rw [hp4, hp3, hp2, hp1]; ring, by rw [hp5, hp4, hp3, hp2, hp1]; ring,
    by rw [hp6, hp5, hp4, hp3, hp2, hp1]; ring⟩

private lemma newton_neg_power_sums_6 (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    let E1 := elemSym 6 w 1 / 6
    let E1b := starRingEnd ℂ E1
    let E2 := elemSym 6 w 2 / 15
    let E2b := starRingEnd ℂ E2
    let E3 := elemSym 6 w 3 / 20
    (∑ j : Fin 6, (w j)⁻¹ = (6 : ℂ) * E1b) ∧
    (∑ j : Fin 6, (w j)⁻¹ ^ 2 = (36 : ℂ) * E1b ^ 2 + (-30 : ℂ) * E2b) ∧
    (∑ j : Fin 6, (w j)⁻¹ ^ 3 = (216 : ℂ) * E1b ^ 3 + (-270 : ℂ) * E1b * E2b + (60 : ℂ) * E3) ∧
    (∑ j : Fin 6, (w j)⁻¹ ^ 4 = (1296 : ℂ) * E1b ^ 4 + (-2160 : ℂ) * E1b ^ 2 * E2b + (480 : ℂ) * E1b * E3 + (-60 : ℂ) * E2 + (450 : ℂ) * E2b ^ 2) ∧
    (∑ j : Fin 6, (w j)⁻¹ ^ 5 = (30 : ℂ) * E1 + (7776 : ℂ) * E1b ^ 5 + (-16200 : ℂ) * E1b ^ 3 * E2b + (3600 : ℂ) * E1b ^ 2 * E3 + (-450 : ℂ) * E1b * E2 + (6750 : ℂ) * E1b * E2b ^ 2 + (-1500 : ℂ) * E2b * E3) ∧
    (∑ j : Fin 6, (w j)⁻¹ ^ 6 = (216 : ℂ) * E1 * E1b + (46656 : ℂ) * E1b ^ 6 + (-116640 : ℂ) * E1b ^ 4 * E2b + (25920 : ℂ) * E1b ^ 3 * E3 + (-3240 : ℂ) * E1b ^ 2 * E2 + (72900 : ℂ) * E1b ^ 2 * E2b ^ 2 + (-21600 : ℂ) * E1b * E2b * E3 + (1350 : ℂ) * E2 * E2b + (-6750 : ℂ) * E2b ^ 3 + (1200 : ℂ) * E3 ^ 2 + (-6 : ℂ)) := by
  intro E1 E1b E2 E2b E3
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ E3 = E3 := by
    dsimp [E3]; rw [map_div₀, map_ofNat, ← h3]
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := newton_power_sums_6 w hunit hprod
  have hinv : ∀ (r : ℕ), ∑ j : Fin 6, (w j)⁻¹ ^ r = starRingEnd ℂ (∑ j : Fin 6, w j ^ r) := by
    intro r; rw [map_sum]; apply Finset.sum_congr rfl; intro j _
    rw [map_pow, conj_eq_inv_of_norm_eq_one (hunit j)]
  have hE3c' : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := hE3c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hinv 1; simp only [pow_one] at h; rw [h, hp1]; simp only [map_mul, map_ofNat]; rfl
  · rw [hinv 2, hp2]; dsimp only [E1b, E2b, E1, E2, E3]; simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, hE3c']
  · rw [hinv 3, hp3]; dsimp only [E1b, E2b, E1, E2, E3]; simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, hE3c']
  · rw [hinv 4, hp4]; dsimp only [E1b, E2b, E1, E2, E3]; simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, hE3c']; ring
  · rw [hinv 5, hp5]; dsimp only [E1b, E2b, E1, E2, E3]; simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, hE3c']; ring
  · rw [hinv 6, hp6]; dsimp only [E1b, E2b, E1, E2, E3]; simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, hE3c']; ring


private lemma q7_mul_conj_laurent (E1 E1b E2 E2b E3 z : ℂ) (hz : z ≠ 0) :
    (7 - 21 * E1 * z⁻¹ + 35 * E2 * z⁻¹ ^ 2 - 35 * E3 * z⁻¹ ^ 3 +
      21 * E2b * z⁻¹ ^ 4 - 7 * E1b * z⁻¹ ^ 5 + z⁻¹ ^ 6) *
    (7 - 21 * E1b * z + 35 * E2b * z ^ 2 - 35 * E3 * z ^ 3 +
      21 * E2 * z ^ 4 - 7 * E1 * z ^ 5 + z ^ 6) =
    ((490 : ℂ) * E1 * E1b + (1666 : ℂ) * E2 * E2b + (1225 : ℂ) * E3 ^ 2 + (50 : ℂ)) +
    ((-882 : ℂ) * E1 * E2b + (-154 : ℂ) * E1b + (-1960 : ℂ) * E2 * E3) * z ^ 1 +
    ((-154 : ℂ) * E1 + (-882 : ℂ) * E1b * E2 + (-1960 : ℂ) * E2b * E3) * z⁻¹ ^ 1 +
    ((980 : ℂ) * E1 * E3 + (735 : ℂ) * E2 ^ 2 + (266 : ℂ) * E2b) * z ^ 2 +
    ((980 : ℂ) * E1b * E3 + (266 : ℂ) * E2 + (735 : ℂ) * E2b ^ 2) * z⁻¹ ^ 2 +
    ((-686 : ℂ) * E1 * E2 + (-280 : ℂ) * E3) * z ^ 3 +
    ((-686 : ℂ) * E1b * E2b + (-280 : ℂ) * E3) * z⁻¹ ^ 3 +
    ((147 : ℂ) * E1 ^ 2 + (182 : ℂ) * E2) * z ^ 4 +
    ((147 : ℂ) * E1b ^ 2 + (182 : ℂ) * E2b) * z⁻¹ ^ 4 +
    ((-70 : ℂ) * E1) * z ^ 5 +
    ((-70 : ℂ) * E1b) * z⁻¹ ^ 5 +
    ((7 : ℂ)) * z ^ 6 +
    ((7 : ℂ)) * z⁻¹ ^ 6 := by
  field_simp [hz]
  ring


/-- Exact 18-term polynomial expression for `Φ_{7,2}(w) - 1` on the unit circle with `∏ w j = 1`. -/
theorem degree7_unit_circle_18term (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    let E1 := elemSym 6 w 1 / 6
    let E1b := starRingEnd ℂ E1
    let E2 := elemSym 6 w 2 / 15
    let E2b := starRingEnd ℂ E2
    let E3 := elemSym 6 w 3 / 20
    ((phiL2 7 w - 1 : ℝ) : ℂ) = (-4536 : ℂ) * E1 ^ 6 + (14616 : ℂ) * E1 ^ 4 * E2 + (-4200 : ℂ) * E1 ^ 3 * E3 + (-12915 : ℂ) * E1 ^ 2 * E2 ^ 2 + (714 : ℂ) * E1 ^ 2 * E2b + (-14 : ℂ) * E1 * E1b + (5740 : ℂ) * E1 * E2 * E3 + (-4536 : ℂ) * E1b ^ 6 + (14616 : ℂ) * E1b ^ 4 * E2b + (-4200 : ℂ) * E1b ^ 3 * E3 + (714 : ℂ) * E1b ^ 2 * E2 + (-12915 : ℂ) * E1b ^ 2 * E2b ^ 2 + (5740 : ℂ) * E1b * E2b * E3 + (2100 : ℂ) * E2 ^ 3 + (-1484 : ℂ) * E2 * E2b + (2100 : ℂ) * E2b ^ 3 + (-1575 : ℂ) * E3 ^ 2 + (35 : ℂ) := by
  intro E1 E1b E2 E2b E3
  obtain ⟨h6, h5, h4, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ E3 = E3 := by dsimp [E3]; rw [map_div₀, map_ofNat, ← h3]
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := newton_power_sums_6 w hunit hprod
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := newton_neg_power_sums_6 w hunit hprod
  have hq : ∀ j : Fin 6, (7 : ℂ) * dualSmaleQuotient 7 w j =
      7 - 21 * E1 * (w j)⁻¹ + 35 * E2 * (w j)⁻¹ ^ 2 - 35 * E3 * (w j)⁻¹ ^ 3 +
      21 * E2b * (w j)⁻¹ ^ 4 - 7 * E1b * (w j)⁻¹ ^ 5 + (w j)⁻¹ ^ 6 := by
    intro j
    unfold dualSmaleQuotient
    have hsc : ∀ m, elemSym 6 (fun k => w k / w j) m = elemSym 6 w m * (w j)⁻¹ ^ m := by
      intro m
      have : (fun k => w k / w j) = (fun k => w k * (w j)⁻¹) := by ext k; rw [div_eq_mul_inv]
      rw [this, elemSym_mul_scale]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hsc,
      elemSym_zero_right, h4, h5, h6]
    have hE1b' : starRingEnd ℂ (elemSym 6 w 1) = 6 * E1b := by dsimp [E1b, E1]; rw [map_div₀, map_ofNat]; ring
    have hE2b' : starRingEnd ℂ (elemSym 6 w 2) = 15 * E2b := by dsimp [E2b, E2]; rw [map_div₀, map_ofNat]; ring
    have hE1' : elemSym 6 w 1 = 6 * E1 := by dsimp [E1]; ring
    have hE2' : elemSym 6 w 2 = 15 * E2 := by dsimp [E2]; ring
    have hE3' : elemSym 6 w 3 = 20 * E3 := by dsimp [E3]; ring
    rw [hE1b', hE2b', hE1', hE2', hE3']
    norm_num
    ring
  have hphi_c : ((phiL2 7 w - 1 : ℝ) : ℂ) =
      (1 / 6 : ℂ) * (∑ j : Fin 6, ((‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 : ℝ) : ℂ)) - 1 := by
    unfold phiL2; push_cast; norm_num
  rw [hphi_c]
  have hterm : ∀ j : Fin 6, ((‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 : ℝ) : ℂ) =
      (7 - 21 * E1 * (w j)⁻¹ + 35 * E2 * (w j)⁻¹ ^ 2 - 35 * E3 * (w j)⁻¹ ^ 3 +
        21 * E2b * (w j)⁻¹ ^ 4 - 7 * E1b * (w j)⁻¹ ^ 5 + (w j)⁻¹ ^ 6) *
      (7 - 21 * E1b * w j + 35 * E2b * w j ^ 2 - 35 * E3 * w j ^ 3 +
        21 * E2 * w j ^ 4 - 7 * E1 * w j ^ 5 + w j ^ 6) := by
    intro j
    have hconj : starRingEnd ℂ
        (7 - 21 * E1 * (w j)⁻¹ + 35 * E2 * (w j)⁻¹ ^ 2 - 35 * E3 * (w j)⁻¹ ^ 3 +
          21 * E2b * (w j)⁻¹ ^ 4 - 7 * E1b * (w j)⁻¹ ^ 5 + (w j)⁻¹ ^ 6) =
        7 - 21 * E1b * w j + 35 * E2b * w j ^ 2 - 35 * E3 * w j ^ 3 +
          21 * E2 * w j ^ 4 - 7 * E1 * w j ^ 5 + w j ^ 6 := by
      simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_inv₀, map_ofNat,
        conj_eq_inv_of_norm_eq_one (hunit j), inv_inv, hE3c]
      dsimp only [E1b, E2b]
      simp only [starRingEnd_self_apply]
    rw [ofReal_norm_sq_eq_mul_conj, hq j, hconj]
  have hsum : ∑ j : Fin 6, ((‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 : ℝ) : ℂ) =
      6 * ((490 : ℂ) * E1 * E1b + (1666 : ℂ) * E2 * E2b + (1225 : ℂ) * E3 ^ 2 + (50 : ℂ)) +
      ((-882 : ℂ) * E1 * E2b + (-154 : ℂ) * E1b + (-1960 : ℂ) * E2 * E3) * (∑ j : Fin 6, w j) +
      ((-154 : ℂ) * E1 + (-882 : ℂ) * E1b * E2 + (-1960 : ℂ) * E2b * E3) * (∑ j : Fin 6, (w j)⁻¹) +
      ((980 : ℂ) * E1 * E3 + (735 : ℂ) * E2 ^ 2 + (266 : ℂ) * E2b) * (∑ j : Fin 6, w j ^ 2) +
      ((980 : ℂ) * E1b * E3 + (266 : ℂ) * E2 + (735 : ℂ) * E2b ^ 2) * (∑ j : Fin 6, (w j)⁻¹ ^ 2) +
      ((-686 : ℂ) * E1 * E2 + (-280 : ℂ) * E3) * (∑ j : Fin 6, w j ^ 3) +
      ((-686 : ℂ) * E1b * E2b + (-280 : ℂ) * E3) * (∑ j : Fin 6, (w j)⁻¹ ^ 3) +
      ((147 : ℂ) * E1 ^ 2 + (182 : ℂ) * E2) * (∑ j : Fin 6, w j ^ 4) +
      ((147 : ℂ) * E1b ^ 2 + (182 : ℂ) * E2b) * (∑ j : Fin 6, (w j)⁻¹ ^ 4) +
      ((-70 : ℂ) * E1) * (∑ j : Fin 6, w j ^ 5) +
      ((-70 : ℂ) * E1b) * (∑ j : Fin 6, (w j)⁻¹ ^ 5) +
      ((7 : ℂ)) * (∑ j : Fin 6, w j ^ 6) +
      ((7 : ℂ)) * (∑ j : Fin 6, (w j)⁻¹ ^ 6) := by
    rw [Finset.sum_congr rfl (fun j _ => (hterm j).trans (q7_mul_conj_laurent E1 E1b E2 E2b E3 (w j) (unit_ne_zero_7 (hunit j))))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hsum, hp1, hp2, hp3, hp4, hp5, hp6, hm1, hm2, hm3, hm4, hm5, hm6]
  ring


/-! ### Part 2: Exact 36-Square Rational `ℤ/6ℤ`-Graded SOS Identity for `n = 7` -/

/-- One 6-point squared norm `∑ j : Fin 6, ‖a0 + a1*w_j + ... + a5*w_j^5‖^2`. -/
noncomputable def sq6 (w : Fin 6 → ℂ) (a0 a1 a2 a3 a4 a5 : ℂ) : ℝ :=
  ∑ j : Fin 6, ‖a0 + a1 * w j + a2 * w j ^ 2 + a3 * w j ^ 3 + a4 * w j ^ 4 + a5 * w j ^ 5‖ ^ 2

lemma sq6_nonneg (w : Fin 6 → ℂ) (a0 a1 a2 a3 a4 a5 : ℂ) : 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Exact algebraic expansion of `sq6` in normalized `(E1, E1b, E2, E2b, E3)`. -/
private noncomputable def quadForm6 (E1 E1b E2 E2b E3 a0 a1 a2 a3 a4 a5 a0b a1b a2b a3b a4b a5b : ℂ) : ℂ :=
  let p1 := (6 : ℂ) * E1
  let p2 := (36 : ℂ) * E1 ^ 2 + (-30 : ℂ) * E2
  let p3 := (216 : ℂ) * E1 ^ 3 + (-270 : ℂ) * E1 * E2 + (60 : ℂ) * E3
  let p4 := (1296 : ℂ) * E1 ^ 4 + (-2160 : ℂ) * E1 ^ 2 * E2 + (480 : ℂ) * E1 * E3 + (450 : ℂ) * E2 ^ 2 + (-60 : ℂ) * E2b
  let p5 := (7776 : ℂ) * E1 ^ 5 + (-16200 : ℂ) * E1 ^ 3 * E2 + (3600 : ℂ) * E1 ^ 2 * E3 + (6750 : ℂ) * E1 * E2 ^ 2 + (-450 : ℂ) * E1 * E2b + (30 : ℂ) * E1b + (-1500 : ℂ) * E2 * E3
  let p1b := (6 : ℂ) * E1b
  let p2b := (36 : ℂ) * E1b ^ 2 + (-30 : ℂ) * E2b
  let p3b := (216 : ℂ) * E1b ^ 3 + (-270 : ℂ) * E1b * E2b + (60 : ℂ) * E3
  let p4b := (1296 : ℂ) * E1b ^ 4 + (-2160 : ℂ) * E1b ^ 2 * E2b + (480 : ℂ) * E1b * E3 + (-60 : ℂ) * E2 + (450 : ℂ) * E2b ^ 2
  let p5b := (30 : ℂ) * E1 + (7776 : ℂ) * E1b ^ 5 + (-16200 : ℂ) * E1b ^ 3 * E2b + (3600 : ℂ) * E1b ^ 2 * E3 + (-450 : ℂ) * E1b * E2 + (6750 : ℂ) * E1b * E2b ^ 2 + (-1500 : ℂ) * E2b * E3
  6 * (a0 * a0b + a1 * a1b + a2 * a2b + a3 * a3b + a4 * a4b + a5 * a5b) +
  p1 * (a1 * a0b + a2 * a1b + a3 * a2b + a4 * a3b + a5 * a4b) +
  p1b * (a0 * a1b + a1 * a2b + a2 * a3b + a3 * a4b + a4 * a5b) +
  p2 * (a2 * a0b + a3 * a1b + a4 * a2b + a5 * a3b) +
  p2b * (a0 * a2b + a1 * a3b + a2 * a4b + a3 * a5b) +
  p3 * (a3 * a0b + a4 * a1b + a5 * a2b) +
  p3b * (a0 * a3b + a1 * a4b + a2 * a5b) +
  p4 * (a4 * a0b + a5 * a1b) +
  p4b * (a0 * a4b + a1 * a5b) +
  p5 * (a5 * a0b) +
  p5b * (a0 * a5b)

private lemma sq6_cast_eq (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) (a0 a1 a2 a3 a4 a5 : ℂ) :
    ((sq6 w a0 a1 a2 a3 a4 a5 : ℝ) : ℂ) =
      quadForm6 (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20)
        a0 a1 a2 a3 a4 a5
        (starRingEnd ℂ a0) (starRingEnd ℂ a1) (starRingEnd ℂ a2)
        (starRingEnd ℂ a3) (starRingEnd ℂ a4) (starRingEnd ℂ a5) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, _⟩ := newton_power_sums_6 w hunit hprod
  obtain ⟨hm1, hm2, hm3, hm4, hm5, _⟩ := newton_neg_power_sums_6 w hunit hprod
  unfold sq6
  push_cast
  have hterm : ∀ j : Fin 6,
      ((‖a0 + a1 * w j + a2 * w j ^ 2 + a3 * w j ^ 3 + a4 * w j ^ 4 + a5 * w j ^ 5‖ : ℂ) ^ 2) =
      (a0 * starRingEnd ℂ a0 + a1 * starRingEnd ℂ a1 + a2 * starRingEnd ℂ a2 +
        a3 * starRingEnd ℂ a3 + a4 * starRingEnd ℂ a4 + a5 * starRingEnd ℂ a5) +
      (a1 * starRingEnd ℂ a0 + a2 * starRingEnd ℂ a1 + a3 * starRingEnd ℂ a2 +
        a4 * starRingEnd ℂ a3 + a5 * starRingEnd ℂ a4) * w j +
      (a0 * starRingEnd ℂ a1 + a1 * starRingEnd ℂ a2 + a2 * starRingEnd ℂ a3 +
        a3 * starRingEnd ℂ a4 + a4 * starRingEnd ℂ a5) * (w j)⁻¹ +
      (a2 * starRingEnd ℂ a0 + a3 * starRingEnd ℂ a1 + a4 * starRingEnd ℂ a2 +
        a5 * starRingEnd ℂ a3) * w j ^ 2 +
      (a0 * starRingEnd ℂ a2 + a1 * starRingEnd ℂ a3 + a2 * starRingEnd ℂ a4 +
        a3 * starRingEnd ℂ a5) * (w j)⁻¹ ^ 2 +
      (a3 * starRingEnd ℂ a0 + a4 * starRingEnd ℂ a1 + a5 * starRingEnd ℂ a2) * w j ^ 3 +
      (a0 * starRingEnd ℂ a3 + a1 * starRingEnd ℂ a4 + a2 * starRingEnd ℂ a5) * (w j)⁻¹ ^ 3 +
      (a4 * starRingEnd ℂ a0 + a5 * starRingEnd ℂ a1) * w j ^ 4 +
      (a0 * starRingEnd ℂ a4 + a1 * starRingEnd ℂ a5) * (w j)⁻¹ ^ 4 +
      (a5 * starRingEnd ℂ a0) * w j ^ 5 +
      (a0 * starRingEnd ℂ a5) * (w j)⁻¹ ^ 5 := by
    intro j
    have hwj : w j ≠ 0 := unit_ne_zero_7 (hunit j)
    rw [ofReal_norm_pow_two_eq_mul_conj]
    simp only [map_add, map_mul, map_pow, conj_eq_inv_of_norm_eq_one (hunit j)]
    field_simp [hwj]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hp1, hp2, hp3, hp4, hp5, hm1, hm2, hm3, hm4, hm5]
  unfold quadForm6
  ring

noncomputable def deg7_W0_p0 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((531 : ℝ) / (100 : ℝ)) * sq6 w (((-244100992073 : ℂ) / (8226243716400 : ℂ)) * E1 * E1b + ((373255037923 : ℂ) / (8226243716400 : ℂ))) (((-199 : ℂ) / (885 : ℂ)) * E1 * E2b + ((3787 : ℂ) / (10620 : ℂ)) * E1b) (((-5189 : ℂ) / (10620 : ℂ)) * E1b ^ 2 + ((-41885415413 : ℂ) / (822624371640 : ℂ)) * E2b) (E1 * E2 + ((-112 : ℂ) / (885 : ℂ)) * E1b * E2b + ((-166 : ℂ) / (885 : ℂ)) * E3) (((-11851 : ℂ) / (10620 : ℂ)) * E1 ^ 2 + ((4073 : ℂ) / (5310 : ℂ)) * E2) (((-7 : ℂ) / (295 : ℂ)) * E1 + ((93 : ℂ) / (1180 : ℂ)) * E1b * E2) +
  ((364543 : ℝ) / (73750 : ℝ)) * sq6 w (((-11462089868519 : ℂ) / (1694248340738760 : ℂ)) * E1 * E1b + ((-1283709089478217 : ℂ) / (3388496681477520 : ℂ))) (((762513 : ℂ) / (2916344 : ℂ)) * E1 * E2b + ((11535319 : ℂ) / (8749032 : ℂ)) * E1b) (((-13458803 : ℂ) / (8749032 : ℂ)) * E1b ^ 2 + ((-244018361342789 : ℂ) / (169424834073876 : ℂ)) * E2b) (E1b * E2b + ((3137901 : ℂ) / (1458172 : ℂ)) * E3) (((-1270394 : ℂ) / (1093629 : ℂ)) * E1 ^ 2 + ((-1358717 : ℂ) / (2187258 : ℂ)) * E2) (((47850777606253 : ℂ) / (112949889382584 : ℂ)) * E1 + ((-71006941857 : ℂ) / (8366658472784 : ℂ)) * E1b * E2) +
  ((7664658436871668907233 : ℝ) / (48005978718702797248000 : ℝ)) * sq6 w (((81319542765190863471736 : ℂ) / (1034728888977675302476455 : ℂ)) * E1 * E1b + ((-503322455849799276132011 : ℂ) / (206945777795535060495291 : ℂ))) (((5044074989071025927034 : ℂ) / (7664658436871668907233 : ℂ)) * E1 * E2b + ((63659610333625267835930 : ℂ) / (7664658436871668907233 : ℂ)) * E1b) (((-8883565532268829173522 : ℂ) / (7664658436871668907233 : ℂ)) * E1b ^ 2 + ((-2827720467514884779907800 : ℂ) / (206945777795535060495291 : ℂ)) * E2b) (((101377729292913866333156 : ℂ) / (7664658436871668907233 : ℂ)) * E3) (((-20965223686731965950888 : ℂ) / (7664658436871668907233 : ℂ)) * E1 ^ 2 + ((-2042348014717648128904 : ℂ) / (589589110528589915941 : ℂ)) * E2) (((192082522367762309296534 : ℂ) / (1034728888977675302476455 : ℂ)) * E1 + E1b * E2)

private lemma deg7_W0_p0_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W0_p0 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W0_p0; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W0_p0_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((531 : ℂ) / (100 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-244100992073 : ℂ) / (8226243716400 : ℂ)) * E1 * E1b + ((373255037923 : ℂ) / (8226243716400 : ℂ))) (((-199 : ℂ) / (885 : ℂ)) * E1 * E2b + ((3787 : ℂ) / (10620 : ℂ)) * E1b) (((-5189 : ℂ) / (10620 : ℂ)) * E1b ^ 2 + ((-41885415413 : ℂ) / (822624371640 : ℂ)) * E2b) (E1 * E2 + ((-112 : ℂ) / (885 : ℂ)) * E1b * E2b + ((-166 : ℂ) / (885 : ℂ)) * E3) (((-11851 : ℂ) / (10620 : ℂ)) * E1 ^ 2 + ((4073 : ℂ) / (5310 : ℂ)) * E2) (((-7 : ℂ) / (295 : ℂ)) * E1 + ((93 : ℂ) / (1180 : ℂ)) * E1b * E2)
    (((-244100992073 : ℂ) / (8226243716400 : ℂ)) * E1b * E1 + ((373255037923 : ℂ) / (8226243716400 : ℂ))) (((-199 : ℂ) / (885 : ℂ)) * E1b * E2 + ((3787 : ℂ) / (10620 : ℂ)) * E1) (((-5189 : ℂ) / (10620 : ℂ)) * E1 ^ 2 + ((-41885415413 : ℂ) / (822624371640 : ℂ)) * E2) (E1b * E2b + ((-112 : ℂ) / (885 : ℂ)) * E1 * E2 + ((-166 : ℂ) / (885 : ℂ)) * E3) (((-11851 : ℂ) / (10620 : ℂ)) * E1b ^ 2 + ((4073 : ℂ) / (5310 : ℂ)) * E2b) (((-7 : ℂ) / (295 : ℂ)) * E1b + ((93 : ℂ) / (1180 : ℂ)) * E1 * E2b) +
  ((364543 : ℂ) / (73750 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-11462089868519 : ℂ) / (1694248340738760 : ℂ)) * E1 * E1b + ((-1283709089478217 : ℂ) / (3388496681477520 : ℂ))) (((762513 : ℂ) / (2916344 : ℂ)) * E1 * E2b + ((11535319 : ℂ) / (8749032 : ℂ)) * E1b) (((-13458803 : ℂ) / (8749032 : ℂ)) * E1b ^ 2 + ((-244018361342789 : ℂ) / (169424834073876 : ℂ)) * E2b) (E1b * E2b + ((3137901 : ℂ) / (1458172 : ℂ)) * E3) (((-1270394 : ℂ) / (1093629 : ℂ)) * E1 ^ 2 + ((-1358717 : ℂ) / (2187258 : ℂ)) * E2) (((47850777606253 : ℂ) / (112949889382584 : ℂ)) * E1 + ((-71006941857 : ℂ) / (8366658472784 : ℂ)) * E1b * E2)
    (((-11462089868519 : ℂ) / (1694248340738760 : ℂ)) * E1b * E1 + ((-1283709089478217 : ℂ) / (3388496681477520 : ℂ))) (((762513 : ℂ) / (2916344 : ℂ)) * E1b * E2 + ((11535319 : ℂ) / (8749032 : ℂ)) * E1) (((-13458803 : ℂ) / (8749032 : ℂ)) * E1 ^ 2 + ((-244018361342789 : ℂ) / (169424834073876 : ℂ)) * E2) (E1 * E2 + ((3137901 : ℂ) / (1458172 : ℂ)) * E3) (((-1270394 : ℂ) / (1093629 : ℂ)) * E1b ^ 2 + ((-1358717 : ℂ) / (2187258 : ℂ)) * E2b) (((47850777606253 : ℂ) / (112949889382584 : ℂ)) * E1b + ((-71006941857 : ℂ) / (8366658472784 : ℂ)) * E1 * E2b) +
  ((7664658436871668907233 : ℂ) / (48005978718702797248000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((81319542765190863471736 : ℂ) / (1034728888977675302476455 : ℂ)) * E1 * E1b + ((-503322455849799276132011 : ℂ) / (206945777795535060495291 : ℂ))) (((5044074989071025927034 : ℂ) / (7664658436871668907233 : ℂ)) * E1 * E2b + ((63659610333625267835930 : ℂ) / (7664658436871668907233 : ℂ)) * E1b) (((-8883565532268829173522 : ℂ) / (7664658436871668907233 : ℂ)) * E1b ^ 2 + ((-2827720467514884779907800 : ℂ) / (206945777795535060495291 : ℂ)) * E2b) (((101377729292913866333156 : ℂ) / (7664658436871668907233 : ℂ)) * E3) (((-20965223686731965950888 : ℂ) / (7664658436871668907233 : ℂ)) * E1 ^ 2 + ((-2042348014717648128904 : ℂ) / (589589110528589915941 : ℂ)) * E2) (((192082522367762309296534 : ℂ) / (1034728888977675302476455 : ℂ)) * E1 + E1b * E2)
    (((81319542765190863471736 : ℂ) / (1034728888977675302476455 : ℂ)) * E1b * E1 + ((-503322455849799276132011 : ℂ) / (206945777795535060495291 : ℂ))) (((5044074989071025927034 : ℂ) / (7664658436871668907233 : ℂ)) * E1b * E2 + ((63659610333625267835930 : ℂ) / (7664658436871668907233 : ℂ)) * E1) (((-8883565532268829173522 : ℂ) / (7664658436871668907233 : ℂ)) * E1 ^ 2 + ((-2827720467514884779907800 : ℂ) / (206945777795535060495291 : ℂ)) * E2) (((101377729292913866333156 : ℂ) / (7664658436871668907233 : ℂ)) * E3) (((-20965223686731965950888 : ℂ) / (7664658436871668907233 : ℂ)) * E1b ^ 2 + ((-2042348014717648128904 : ℂ) / (589589110528589915941 : ℂ)) * E2b) (((192082522367762309296534 : ℂ) / (1034728888977675302476455 : ℂ)) * E1b + E1 * E2b)

set_option maxHeartbeats 1200000 in
private lemma deg7_W0_p0_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W0_p0_alg E1 E1b E2 E2b E3 = ((8893164539523437523076787089390001 : ℂ) / (52079284620765034874043282090000 : ℂ)) * E1 ^ 7 * E1b + ((2880711171 : ℂ) / (896526875 : ℂ)) * E1 ^ 6 * E1b ^ 2 * E2 + ((-5472437329195582029793649498131641331 : ℂ) / (2473766019486339156517055899275000 : ℂ)) * E1 ^ 6 + ((-5815476442077562036747854280309313 : ℂ) / (7421298058459017469551167697825 : ℂ)) * E1 ^ 5 * E1b * E2 + ((-960237057 : ℂ) / (143444300 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2 ^ 2 + ((-729 : ℂ) / (250 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2b + ((86420663976704040154589767454933471 : ℂ) / (1027564346555863957322469373545000 : ℂ)) * E1 ^ 4 * E1b * E3 + ((26312142877614650311540536200575959893 : ℂ) / (3562223068060328385384560494956000 : ℂ)) * E1 ^ 4 * E2 + ((5409201823267186124211044361190853 : ℂ) / (659670938529690441737881573140000 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((320079019 : ℂ) / (215166450 : ℂ)) * E1 ^ 3 * E1b ^ 2 * E2 * E3 + ((841122621324563833156367970064715249 : ℂ) / (838170133661253737737543645872000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((-15208355289234304764142817967318941935472513 : ℂ) / (51098059444176616301161851100661695080000 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-194836754933147159001770323868691679 : ℂ) / (89353421439640344114997336830000 : ℂ)) * E1 ^ 3 * E3 + ((2880711171 : ℂ) / (896526875 : ℂ)) * E1 ^ 2 * E1b ^ 6 * E2b + ((-729 : ℂ) / (250 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2 + ((-960237057 : ℂ) / (143444300 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2b ^ 2 + ((320079019 : ℂ) / (215166450 : ℂ)) * E1 ^ 2 * E1b ^ 3 * E2b * E3 + ((320079019 : ℂ) / (114755440 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 ^ 3 + ((606692372371 : ℂ) / (4303329000 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 * E2b + ((320079019 : ℂ) / (114755440 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2b ^ 3 + ((58263547155668818318861228850395342303095097 : ℂ) / (266598571013095389397366179655626235200000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-1796126199272066009960644387264159943 : ℂ) / (8015001903135738867115261113651000 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((-320079019 : ℂ) / (516399480 : ℂ)) * E1 ^ 2 * E1b * E2b ^ 2 * E3 + ((-10277193803724490079170900586601415433 : ℂ) / (1583210252471257060170915775536000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((-2793 : ℂ) / (50 : ℂ)) * E1 ^ 2 * E2 * E2b ^ 2 + ((20728561916016824281977772526282528115441181 : ℂ) / (153294178332529848903485553301985085240000 : ℂ)) * E1 ^ 2 * E2b + ((8893164539523437523076787089390001 : ℂ) / (52079284620765034874043282090000 : ℂ)) * E1 * E1b ^ 7 + ((-5815476442077562036747854280309313 : ℂ) / (7421298058459017469551167697825 : ℂ)) * E1 * E1b ^ 5 * E2b + ((86420663976704040154589767454933471 : ℂ) / (1027564346555863957322469373545000 : ℂ)) * E1 * E1b ^ 4 * E3 + ((-15208355289234304764142817967318941935472513 : ℂ) / (51098059444176616301161851100661695080000 : ℂ)) * E1 * E1b ^ 3 * E2 + ((841122621324563833156367970064715249 : ℂ) / (838170133661253737737543645872000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((-320079019 : ℂ) / (516399480 : ℂ)) * E1 * E1b ^ 2 * E2 ^ 2 * E3 + ((-1796126199272066009960644387264159943 : ℂ) / (8015001903135738867115261113651000 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((-57616967292323133009440689108004683 : ℂ) / (158321025247125706017091577553600 : ℂ)) * E1 * E1b * E2 ^ 3 + ((27547400801610063201922720027436863101961547 : ℂ) / (36790602799807163736836532792476420457600 : ℂ)) * E1 * E1b * E2 * E2b + ((-57616967292323133009440689108004683 : ℂ) / (158321025247125706017091577553600 : ℂ)) * E1 * E1b * E2b ^ 3 + ((4401385774922889243829658708732363 : ℂ) / (296851922338360698782046707913000 : ℂ)) * E1 * E1b * E3 ^ 2 + ((817264274990214964198248272121073934817073 : ℂ) / (113551243209281369558137446890359322400000 : ℂ)) * E1 * E1b + ((1221667494078843079116730198328255057 : ℂ) / (411025738622345582928987749418000 : ℂ)) * E1 * E2 * E3 + ((380451074816721273544855964037421 : ℂ) / (4397806256864602944919210487600 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-5472437329195582029793649498131641331 : ℂ) / (2473766019486339156517055899275000 : ℂ)) * E1b ^ 6 + ((26312142877614650311540536200575959893 : ℂ) / (3562223068060328385384560494956000 : ℂ)) * E1b ^ 4 * E2b + ((-194836754933147159001770323868691679 : ℂ) / (89353421439640344114997336830000 : ℂ)) * E1b ^ 3 * E3 + ((-2793 : ℂ) / (50 : ℂ)) * E1b ^ 2 * E2 ^ 2 * E2b + ((20728561916016824281977772526282528115441181 : ℂ) / (153294178332529848903485553301985085240000 : ℂ)) * E1b ^ 2 * E2 + ((-10277193803724490079170900586601415433 : ℂ) / (1583210252471257060170915775536000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((380451074816721273544855964037421 : ℂ) / (4397806256864602944919210487600 : ℂ)) * E1b * E2 ^ 2 * E3 + ((1221667494078843079116730198328255057 : ℂ) / (411025738622345582928987749418000 : ℂ)) * E1b * E2b * E3 + ((1845641251726212495952188438104491 : ℂ) / (2149154188875009583942419604800 : ℂ)) * E2 ^ 3 + ((-1259800526896274134604274833153397596277653 : ℂ) / (2420434394724155509002403473189238188000 : ℂ)) * E2 * E2b + ((1845641251726212495952188438104491 : ℂ) / (2149154188875009583942419604800 : ℂ)) * E2b ^ 3 + ((-237266903974092212766639304605034141 : ℂ) / (296851922338360698782046707913000 : ℂ)) * E3 ^ 2 + ((489992443970797813985355073191269310523139 : ℂ) / (49054137066409551649115377056635227276800 : ℂ)) := by
  unfold deg7_W0_p0_alg quadForm6
  ring

private lemma deg7_W0_p0_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W0_p0 w : ℝ) : ℂ) =
      deg7_W0_p0_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W0_p0 deg7_W0_p0_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W0_p1 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((712189194034316097783741 : ℝ) / (15329316873743337814466000 : ℝ)) * sq6 w (((-2311474848666853865215046542160767 : ℂ) / (3309967165148459415460377043692120 : ℂ)) * E1 * E1b + ((4800792458221609774126980139828031 : ℂ) / (3309967165148459415460377043692120 : ℂ))) (E1 * E2b + ((-16224185874234346336640083 : ℂ) / (4273135164205896586702446 : ℂ)) * E1b) (((-6116299722873785612806945 : ℂ) / (4273135164205896586702446 : ℂ)) * E1b ^ 2 + ((1918737600714052656330617887890461 : ℂ) / (330996716514845941546037704369212 : ℂ)) * E2b) (((-839869776308776880170983 : ℂ) / (237396398011438699261247 : ℂ)) * E3) (((-1766832831201776940023111 : ℂ) / (4273135164205896586702446 : ℂ)) * E1 ^ 2 + ((23380901222148971828125217430557 : ℂ) / (12259137648697997835038433495156 : ℂ)) * E2) (((-17735678889861159960832613 : ℂ) / (64097027463088448800536690 : ℂ)) * E1) +
  ((53985267882546350637469203 : ℝ) / (237396398011438699261247000 : ℝ)) * sq6 w (((27936493723593534217259296572273229 : ℂ) / (501803356719737457811561769013859920 : ℂ)) * E1 * E1b + ((-11989147248028504042878361314433463 : ℂ) / (71686193817105351115937395573408560 : ℂ))) (((456013151188044435396154417 : ℂ) / (647823214590556207649630436 : ℂ)) * E1b) (((2051432507851163012938675 : ℂ) / (647823214590556207649630436 : ℂ)) * E1b ^ 2 + ((-57785867227128830095019856295051907 : ℂ) / (50180335671973745781156176901385992 : ℂ)) * E2b) (E3) (((-97811562205156976901927253 : ℂ) / (647823214590556207649630436 : ℂ)) * E1 ^ 2 + ((-544989164330465095892376935032133 : ℂ) / (1858530950813842436339117663014296 : ℂ)) * E2) (((1147097680598303489012441 : ℂ) / (4164577808082147049176195660 : ℂ)) * E1) +
  ((34946147211047371241230056841 : ℝ) / (7773878575086674491795565232000 : ℝ)) * sq6 w (((19778480137940749039810997687559629167 : ℂ) / (135346291858412345732536169347971320100 : ℂ)) * E1 * E1b + ((-179393439890147598373108819258060873487 : ℂ) / (135346291858412345732536169347971320100 : ℂ))) (((58040090768285119085486697783760757 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1b) (((197708831903185261973036926074168299 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1b ^ 2 + ((-59580654981663727937332116546516509 : ℂ) / (159230931598132171450042552174083906 : ℂ)) * E2b) ((0 : ℂ)) (E1 ^ 2 + ((-195156951126238792657107134083014509 : ℂ) / (501282562438564243453837664251745630 : ℂ)) * E2) (((-174996946838347656778164656563313599 : ℂ) / (2255771530973539095542269489132855335 : ℂ)) * E1)

private lemma deg7_W0_p1_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W0_p1 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W0_p1; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W0_p1_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((712189194034316097783741 : ℂ) / (15329316873743337814466000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-2311474848666853865215046542160767 : ℂ) / (3309967165148459415460377043692120 : ℂ)) * E1 * E1b + ((4800792458221609774126980139828031 : ℂ) / (3309967165148459415460377043692120 : ℂ))) (E1 * E2b + ((-16224185874234346336640083 : ℂ) / (4273135164205896586702446 : ℂ)) * E1b) (((-6116299722873785612806945 : ℂ) / (4273135164205896586702446 : ℂ)) * E1b ^ 2 + ((1918737600714052656330617887890461 : ℂ) / (330996716514845941546037704369212 : ℂ)) * E2b) (((-839869776308776880170983 : ℂ) / (237396398011438699261247 : ℂ)) * E3) (((-1766832831201776940023111 : ℂ) / (4273135164205896586702446 : ℂ)) * E1 ^ 2 + ((23380901222148971828125217430557 : ℂ) / (12259137648697997835038433495156 : ℂ)) * E2) (((-17735678889861159960832613 : ℂ) / (64097027463088448800536690 : ℂ)) * E1)
    (((-2311474848666853865215046542160767 : ℂ) / (3309967165148459415460377043692120 : ℂ)) * E1b * E1 + ((4800792458221609774126980139828031 : ℂ) / (3309967165148459415460377043692120 : ℂ))) (E1b * E2 + ((-16224185874234346336640083 : ℂ) / (4273135164205896586702446 : ℂ)) * E1) (((-6116299722873785612806945 : ℂ) / (4273135164205896586702446 : ℂ)) * E1 ^ 2 + ((1918737600714052656330617887890461 : ℂ) / (330996716514845941546037704369212 : ℂ)) * E2) (((-839869776308776880170983 : ℂ) / (237396398011438699261247 : ℂ)) * E3) (((-1766832831201776940023111 : ℂ) / (4273135164205896586702446 : ℂ)) * E1b ^ 2 + ((23380901222148971828125217430557 : ℂ) / (12259137648697997835038433495156 : ℂ)) * E2b) (((-17735678889861159960832613 : ℂ) / (64097027463088448800536690 : ℂ)) * E1b) +
  ((53985267882546350637469203 : ℂ) / (237396398011438699261247000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((27936493723593534217259296572273229 : ℂ) / (501803356719737457811561769013859920 : ℂ)) * E1 * E1b + ((-11989147248028504042878361314433463 : ℂ) / (71686193817105351115937395573408560 : ℂ))) (((456013151188044435396154417 : ℂ) / (647823214590556207649630436 : ℂ)) * E1b) (((2051432507851163012938675 : ℂ) / (647823214590556207649630436 : ℂ)) * E1b ^ 2 + ((-57785867227128830095019856295051907 : ℂ) / (50180335671973745781156176901385992 : ℂ)) * E2b) (E3) (((-97811562205156976901927253 : ℂ) / (647823214590556207649630436 : ℂ)) * E1 ^ 2 + ((-544989164330465095892376935032133 : ℂ) / (1858530950813842436339117663014296 : ℂ)) * E2) (((1147097680598303489012441 : ℂ) / (4164577808082147049176195660 : ℂ)) * E1)
    (((27936493723593534217259296572273229 : ℂ) / (501803356719737457811561769013859920 : ℂ)) * E1b * E1 + ((-11989147248028504042878361314433463 : ℂ) / (71686193817105351115937395573408560 : ℂ))) (((456013151188044435396154417 : ℂ) / (647823214590556207649630436 : ℂ)) * E1) (((2051432507851163012938675 : ℂ) / (647823214590556207649630436 : ℂ)) * E1 ^ 2 + ((-57785867227128830095019856295051907 : ℂ) / (50180335671973745781156176901385992 : ℂ)) * E2) (E3) (((-97811562205156976901927253 : ℂ) / (647823214590556207649630436 : ℂ)) * E1b ^ 2 + ((-544989164330465095892376935032133 : ℂ) / (1858530950813842436339117663014296 : ℂ)) * E2b) (((1147097680598303489012441 : ℂ) / (4164577808082147049176195660 : ℂ)) * E1b) +
  ((34946147211047371241230056841 : ℂ) / (7773878575086674491795565232000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((19778480137940749039810997687559629167 : ℂ) / (135346291858412345732536169347971320100 : ℂ)) * E1 * E1b + ((-179393439890147598373108819258060873487 : ℂ) / (135346291858412345732536169347971320100 : ℂ))) (((58040090768285119085486697783760757 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1b) (((197708831903185261973036926074168299 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1b ^ 2 + ((-59580654981663727937332116546516509 : ℂ) / (159230931598132171450042552174083906 : ℂ)) * E2b) ((0 : ℂ)) (E1 ^ 2 + ((-195156951126238792657107134083014509 : ℂ) / (501282562438564243453837664251745630 : ℂ)) * E2) (((-174996946838347656778164656563313599 : ℂ) / (2255771530973539095542269489132855335 : ℂ)) * E1)
    (((19778480137940749039810997687559629167 : ℂ) / (135346291858412345732536169347971320100 : ℂ)) * E1b * E1 + ((-179393439890147598373108819258060873487 : ℂ) / (135346291858412345732536169347971320100 : ℂ))) (((58040090768285119085486697783760757 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1) (((197708831903185261973036926074168299 : ℂ) / (250641281219282121726918832125872815 : ℂ)) * E1 ^ 2 + ((-59580654981663727937332116546516509 : ℂ) / (159230931598132171450042552174083906 : ℂ)) * E2) ((0 : ℂ)) (E1b ^ 2 + ((-195156951126238792657107134083014509 : ℂ) / (501282562438564243453837664251745630 : ℂ)) * E2b) (((-174996946838347656778164656563313599 : ℂ) / (2255771530973539095542269489132855335 : ℂ)) * E1b)

set_option maxHeartbeats 1200000 in
private lemma deg7_W0_p1_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W0_p1_alg E1 E1b E2 E2b E3 = ((35216937435699001761503347197291732518431291331767485886895855128031869 : ℂ) / (413351923040519779732542183697988502452612125553480045569400472750000 : ℂ)) * E1 ^ 7 * E1b + ((-3226327141318518966212195055154231035359732539257640320433016959040969 : ℂ) / (32633046555830508926253330291946460719943062543695793071268458375000 : ℂ)) * E1 ^ 6 + ((-18083744719672906416627824039199912309268149076569350214312237518110099 : ℂ) / (65266093111661017852506660583892921439886125087391586142536916750000 : ℂ)) * E1 ^ 5 * E1b * E2 + ((1124843169240054171516871117440642059884112235112784571951916386728047 : ℂ) / (17170002957067744696582521476685676255723888292221478815959711945000 : ℂ)) * E1 ^ 4 * E1b * E3 + ((6886898134082464919936143856325611412665190288495952285700411512698213103 : ℂ) / (22321003844188068105557277919691379132441054779887922460747625528500000 : ℂ)) * E1 ^ 4 * E2 + ((25176477987572744950108821565826354616633870822378326990887731456020069 : ℂ) / (7440334614729356035185759306563793044147018259962640820249208509500000 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((1548011775491556321517033832704014482577665353004464957258838707325413823 : ℂ) / (5952267691783484828148607445251034435317614607970112656199366807600000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((-376492965273609962811272131080873171073295212248121656456389740589650169 : ℂ) / (26785204613025681726668733503629654958929265735865506952897150634200000 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-357033591599434719931895240554396919079601636991419305379522011420349 : ℂ) / (4479131206191585573021527341744089458014927380579516212859055290000 : ℂ)) * E1 ^ 3 * E3 + ((-286287163515976388925976327360804451104530735038454884676623049018811169 : ℂ) / (232914822721962449797119421770692651816776223790134843068670875080000000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-77552379532711760419455226940684584715722274130536687256053090599736239 : ℂ) / (837037644157052553958397921988426717466539554245797092278035957318750 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((-177994583638979816999883210347445186578229399762345115591111745039968337 : ℂ) / (661363076864831647572067493916781603924179400885568072911040756400000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((45127170812981426914302683221564422683953481393653534604489626170298639 : ℂ) / (2976133845891742414074303722625517217658807303985056328099683403800000 : ℂ)) * E1 ^ 2 * E2b + ((35216937435699001761503347197291732518431291331767485886895855128031869 : ℂ) / (413351923040519779732542183697988502452612125553480045569400472750000 : ℂ)) * E1 * E1b ^ 7 + ((-18083744719672906416627824039199912309268149076569350214312237518110099 : ℂ) / (65266093111661017852506660583892921439886125087391586142536916750000 : ℂ)) * E1 * E1b ^ 5 * E2b + ((1124843169240054171516871117440642059884112235112784571951916386728047 : ℂ) / (17170002957067744696582521476685676255723888292221478815959711945000 : ℂ)) * E1 * E1b ^ 4 * E3 + ((-376492965273609962811272131080873171073295212248121656456389740589650169 : ℂ) / (26785204613025681726668733503629654958929265735865506952897150634200000 : ℂ)) * E1 * E1b ^ 3 * E2 + ((1548011775491556321517033832704014482577665353004464957258838707325413823 : ℂ) / (5952267691783484828148607445251034435317614607970112656199366807600000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((-77552379532711760419455226940684584715722274130536687256053090599736239 : ℂ) / (837037644157052553958397921988426717466539554245797092278035957318750 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((-1385129550308439077634872621048201172578300593811910488900072212715627 : ℂ) / (23342226242288175796661205667651115432618096501843579043919085520000 : ℂ)) * E1 * E1b * E2 ^ 3 + ((4038473051551643077336415783062654504753462357705225266908162633318491877 : ℂ) / (160711227678154090360012401021777929753575594415193041717382903805200000 : ℂ)) * E1 * E1b * E2 * E2b + ((-1385129550308439077634872621048201172578300593811910488900072212715627 : ℂ) / (23342226242288175796661205667651115432618096501843579043919085520000 : ℂ)) * E1 * E1b * E2b ^ 3 + ((4539794125908535003485588133607197 : ℂ) / (296851922338360698782046707913000 : ℂ)) * E1 * E1b * E3 ^ 2 + ((-3074995156134666362306847286942751634000746754160007091963152607908872109 : ℂ) / (8035561383907704518000620051088896487678779720759652085869145190260000000 : ℂ)) * E1 * E1b + ((12377059159271394188892124253966380979774885005781590598522560067654357 : ℂ) / (114466686380451631310550143177904508371492588614809858773064746300000 : ℂ)) * E1 * E2 * E3 + ((45066317009827406845941114044999 : ℂ) / (4397806256864602944919210487600 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-3226327141318518966212195055154231035359732539257640320433016959040969 : ℂ) / (32633046555830508926253330291946460719943062543695793071268458375000 : ℂ)) * E1b ^ 6 + ((6886898134082464919936143856325611412665190288495952285700411512698213103 : ℂ) / (22321003844188068105557277919691379132441054779887922460747625528500000 : ℂ)) * E1b ^ 4 * E2b + ((-357033591599434719931895240554396919079601636991419305379522011420349 : ℂ) / (4479131206191585573021527341744089458014927380579516212859055290000 : ℂ)) * E1b ^ 3 * E3 + ((45127170812981426914302683221564422683953481393653534604489626170298639 : ℂ) / (2976133845891742414074303722625517217658807303985056328099683403800000 : ℂ)) * E1b ^ 2 * E2 + ((-177994583638979816999883210347445186578229399762345115591111745039968337 : ℂ) / (661363076864831647572067493916781603924179400885568072911040756400000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((45066317009827406845941114044999 : ℂ) / (4397806256864602944919210487600 : ℂ)) * E1b * E2 ^ 2 * E3 + ((12377059159271394188892124253966380979774885005781590598522560067654357 : ℂ) / (114466686380451631310550143177904508371492588614809858773064746300000 : ℂ)) * E1b * E2b * E3 + ((1056817163480375839593425991968735083859696463377618657214430653640331 : ℂ) / (22893337276090326262110028635580901674298517722961971754612949260000 : ℂ)) * E2 ^ 3 + ((-4969485493273663457807196136377451501477242301779437804799919574904485353 : ℂ) / (160711227678154090360012401021777929753575594415193041717382903805200000 : ℂ)) * E2 * E2b + ((1056817163480375839593425991968735083859696463377618657214430653640331 : ℂ) / (22893337276090326262110028635580901674298517722961971754612949260000 : ℂ)) * E2b ^ 3 + ((-4203131346761704870944320315112547 : ℂ) / (148425961169180349391023353956500 : ℂ)) * E3 ^ 2 + ((3599716159286002878224484682727822760392034724693940016644949035674012013 : ℂ) / (5357040922605136345333746700725930991785853147173101390579430126840000000 : ℂ)) := by
  unfold deg7_W0_p1_alg quadForm6
  ring

private lemma deg7_W0_p1_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W0_p1 w : ℝ) : ℂ) =
      deg7_W0_p1_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W0_p1 deg7_W0_p1_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W0_p2 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((1815132365924974024357863959334618541100988247769 : ℝ) / (1572586981551278301641892680980897396977454830000000 : ℝ)) * sq6 w (E1 * E1b + ((-2676794878569417274613887394754185933761636112793 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ))) (((1277758280374566174374067286599332287656656529960 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1b) (((566581774912276783181878893752222644942248153870 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1b ^ 2 + ((-2097490020161992933090939857719355147335923106550 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E2b) ((0 : ℂ)) (((-978467938495462447527063344187143611473831894645 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ)) * E2) (((265649007482615812247605087503846446253764178670 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1) +
  ((2216274201316967679644064897413748694923538897956580320102570913 : ℝ) / (2016827022734646494547594738735186834807611093024795265142219740000 : ℝ)) * sq6 w (((-29295008978078456713552681204065507321296223340999937112615240401 : ℂ) / (79785871247410836467186336306894953017247400326436891523692552868 : ℂ))) (((2860096689768576606158634044250360343575074529745012038671989597 : ℂ) / (6648822603950903038932194692241246084770616693869740960307712739 : ℂ)) * E1b) (E1b ^ 2 + ((-13161912377534028051025341323690111293414094988578631420577278890 : ℂ) / (19946467811852709116796584076723738254311850081609222880923138217 : ℂ)) * E2b) ((0 : ℂ)) (((67618227629296634600749295987477581497445489208942621566612989 : ℂ) / (681930523482143901428943045358076521514935045525101636954637204 : ℂ)) * E2) (((-270781795061127655890024094389244605948627119091276080514363458 : ℂ) / (539093724644667813967475245316857790657077029232681699484409141 : ℂ)) * E1) +
  ((148104224037889451876774395687457628940013265076498607494289546786794902068473 : ℝ) / (84189507988214846088737593376565422206076776955645063114961074787491732627760000 : ℝ)) * sq6 w (((-4203049705883017498852609958937584037193419558402861800611893266781216131006594 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ))) (((1698867296127908943080848679158661326385520762221338320923176041132163904589 : ℂ) / (148104224037889451876774395687457628940013265076498607494289546786794902068473 : ℂ)) * E1b) (((74722463204682609667944027980696081604050568609395997419397754495746840293500 : ℂ) / (307601080694078092359454514120104306260027550543497107872755212557189411988367 : ℂ)) * E2b) ((0 : ℂ)) (E2) (((-813025781796325168966754002710104860852005051164724702851021058017523574081580 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ)) * E1)

private lemma deg7_W0_p2_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W0_p2 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W0_p2; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W0_p2_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((1815132365924974024357863959334618541100988247769 : ℂ) / (1572586981551278301641892680980897396977454830000000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (E1 * E1b + ((-2676794878569417274613887394754185933761636112793 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ))) (((1277758280374566174374067286599332287656656529960 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1b) (((566581774912276783181878893752222644942248153870 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1b ^ 2 + ((-2097490020161992933090939857719355147335923106550 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E2b) ((0 : ℂ)) (((-978467938495462447527063344187143611473831894645 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ)) * E2) (((265649007482615812247605087503846446253764178670 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1)
    (E1b * E1 + ((-2676794878569417274613887394754185933761636112793 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ))) (((1277758280374566174374067286599332287656656529960 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1) (((566581774912276783181878893752222644942248153870 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1 ^ 2 + ((-2097490020161992933090939857719355147335923106550 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E2) ((0 : ℂ)) (((-978467938495462447527063344187143611473831894645 : ℂ) / (3630264731849948048715727918669237082201976495538 : ℂ)) * E2b) (((265649007482615812247605087503846446253764178670 : ℂ) / (1815132365924974024357863959334618541100988247769 : ℂ)) * E1b) +
  ((2216274201316967679644064897413748694923538897956580320102570913 : ℂ) / (2016827022734646494547594738735186834807611093024795265142219740000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-29295008978078456713552681204065507321296223340999937112615240401 : ℂ) / (79785871247410836467186336306894953017247400326436891523692552868 : ℂ))) (((2860096689768576606158634044250360343575074529745012038671989597 : ℂ) / (6648822603950903038932194692241246084770616693869740960307712739 : ℂ)) * E1b) (E1b ^ 2 + ((-13161912377534028051025341323690111293414094988578631420577278890 : ℂ) / (19946467811852709116796584076723738254311850081609222880923138217 : ℂ)) * E2b) ((0 : ℂ)) (((67618227629296634600749295987477581497445489208942621566612989 : ℂ) / (681930523482143901428943045358076521514935045525101636954637204 : ℂ)) * E2) (((-270781795061127655890024094389244605948627119091276080514363458 : ℂ) / (539093724644667813967475245316857790657077029232681699484409141 : ℂ)) * E1)
    (((-29295008978078456713552681204065507321296223340999937112615240401 : ℂ) / (79785871247410836467186336306894953017247400326436891523692552868 : ℂ))) (((2860096689768576606158634044250360343575074529745012038671989597 : ℂ) / (6648822603950903038932194692241246084770616693869740960307712739 : ℂ)) * E1) (E1 ^ 2 + ((-13161912377534028051025341323690111293414094988578631420577278890 : ℂ) / (19946467811852709116796584076723738254311850081609222880923138217 : ℂ)) * E2) ((0 : ℂ)) (((67618227629296634600749295987477581497445489208942621566612989 : ℂ) / (681930523482143901428943045358076521514935045525101636954637204 : ℂ)) * E2b) (((-270781795061127655890024094389244605948627119091276080514363458 : ℂ) / (539093724644667813967475245316857790657077029232681699484409141 : ℂ)) * E1b) +
  ((148104224037889451876774395687457628940013265076498607494289546786794902068473 : ℂ) / (84189507988214846088737593376565422206076776955645063114961074787491732627760000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-4203049705883017498852609958937584037193419558402861800611893266781216131006594 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ))) (((1698867296127908943080848679158661326385520762221338320923176041132163904589 : ℂ) / (148104224037889451876774395687457628940013265076498607494289546786794902068473 : ℂ)) * E1b) (((74722463204682609667944027980696081604050568609395997419397754495746840293500 : ℂ) / (307601080694078092359454514120104306260027550543497107872755212557189411988367 : ℂ)) * E2b) ((0 : ℂ)) (E2) (((-813025781796325168966754002710104860852005051164724702851021058017523574081580 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ)) * E1)
    (((-4203049705883017498852609958937584037193419558402861800611893266781216131006594 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ))) (((1698867296127908943080848679158661326385520762221338320923176041132163904589 : ℂ) / (148104224037889451876774395687457628940013265076498607494289546786794902068473 : ℂ)) * E1) (((74722463204682609667944027980696081604050568609395997419397754495746840293500 : ℂ) / (307601080694078092359454514120104306260027550543497107872755212557189411988367 : ℂ)) * E2) ((0 : ℂ)) (E2b) (((-813025781796325168966754002710104860852005051164724702851021058017523574081580 : ℂ) / (3998814049023015200672908683561355981380358157065462402345817763243462355848771 : ℂ)) * E1b)

set_option maxHeartbeats 1200000 in
private lemma deg7_W0_p2_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W0_p2_alg E1 E1b E2 E2b E3 = ((26564900748261581224760508750384644625376417867 : ℂ) / (20223598013776727130168372955001252533146281250 : ℂ)) * E1 ^ 7 * E1b + ((85754559123042675203832253143071293562979453816864939911956546221221610852553538374715084779432909505545043924438001509846 : ℂ) / (26273686763900039689399626495939394281563872163153575111684259080769871330620474850937199265869508409585029582985200140625 : ℂ)) * E1 ^ 6 + ((-80207296058535344775970426650350576503346698541 : ℂ) / (25545597491086392164423207943159476883974250000 : ℂ)) * E1 ^ 5 * E1b * E2 + ((26564900748261581224760508750384644625376417867 : ℂ) / (43682971709757730601163685582802705471595967500 : ℂ)) * E1 ^ 4 * E1b * E3 + ((-655690705271354902730023053333197345598269163741352774736830328344225264408868636507434852814689306147640553361393778593459003 : ℂ) / (71884806986030508590197378092890182754358754238388181505568132844986367960577619192164177191418975008624640939047507584750000 : ℂ)) * E1 ^ 4 * E2 + ((6295353054580853146465321041691362721580535043 : ℂ) / (242683176165320725562020475460015030397755375000 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((1055509694104724509629838056434473560223943204533 : ℂ) / (582439622796769741348849141104036072954612900000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((-117805081855765091443418050592885758592530309363 : ℂ) / (873659434195154612023273711656054109431919350000 : ℂ)) * E1 ^ 3 * E1b * E2b + ((1666735706884879209681286995427327570239073344013007800356458002812651270281892581321306508261009191847007557483437441671499 : ℂ) / (1078272104790457628852960671393352741315381313575822722583521992674795519408664287882462657871284625129369614085712613771250 : ℂ)) * E1 ^ 3 * E3 + ((-470278647311892741789946852426805221674131771417 : ℂ) / (87365943419515461202327371165605410943191935000000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-1055509694104724509629838056434473560223943204533 : ℂ) / (2620978302585463836069821134968162328295758050000 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((381775977674616084433090231624799945450050993987928248692420068046506374185132967794747181522702365604839947771953497710268149 : ℂ) / (57507845588824406872157902474312146203487003390710545204454506275989094368462095353731341753135180006899712751238006067800000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((-1335498477452371003474686441752127533344855558289789888314368381937733358131512430741730771936522704769408969441998073994034 : ℂ) / (8087040785928432216397205035450145559865359851818670419376414945060966395564982159118469934034634688470272105642844603284375 : ℂ)) * E1 ^ 2 * E2b + ((26564900748261581224760508750384644625376417867 : ℂ) / (20223598013776727130168372955001252533146281250 : ℂ)) * E1 * E1b ^ 7 + ((-80207296058535344775970426650350576503346698541 : ℂ) / (25545597491086392164423207943159476883974250000 : ℂ)) * E1 * E1b ^ 5 * E2b + ((26564900748261581224760508750384644625376417867 : ℂ) / (43682971709757730601163685582802705471595967500 : ℂ)) * E1 * E1b ^ 4 * E3 + ((-117805081855765091443418050592885758592530309363 : ℂ) / (873659434195154612023273711656054109431919350000 : ℂ)) * E1 * E1b ^ 3 * E2 + ((1055509694104724509629838056434473560223943204533 : ℂ) / (582439622796769741348849141104036072954612900000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((-1055509694104724509629838056434473560223943204533 : ℂ) / (2620978302585463836069821134968162328295758050000 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((-426347685618937885632707339515095255544153331 : ℂ) / (3045435936192260085484178515576659204991440000 : ℂ)) * E1 * E1b * E2 ^ 3 + ((205063863910497025374533546793766583920650333413 : ℂ) / (1747318868390309224046547423312108218863838700000 : ℂ)) * E1 * E1b * E2 * E2b + ((-426347685618937885632707339515095255544153331 : ℂ) / (3045435936192260085484178515576659204991440000 : ℂ)) * E1 * E1b * E2b ^ 3 + ((139787222435461365939493746338197788087534508776489599074899119201249237411252846212878091025913495423066703673273097794151419 : ℂ) / (9704448943114118659676646042540174671838431822182404503251697934073159674677978590942163920841561626164326526771413523941250000 : ℂ)) * E1 * E1b + ((-383489647003732418028894578951808410703772461838651602040698606558839583889107251662873446911216686924616700967227925234922389 : ℂ) / (258785305149709830924710561134404657915691515258197453420045278241950924658079429091791037889108310031048707380571027305100000 : ℂ)) * E1 * E2 * E3 + ((85754559123042675203832253143071293562979453816864939911956546221221610852553538374715084779432909505545043924438001509846 : ℂ) / (26273686763900039689399626495939394281563872163153575111684259080769871330620474850937199265869508409585029582985200140625 : ℂ)) * E1b ^ 6 + ((-655690705271354902730023053333197345598269163741352774736830328344225264408868636507434852814689306147640553361393778593459003 : ℂ) / (71884806986030508590197378092890182754358754238388181505568132844986367960577619192164177191418975008624640939047507584750000 : ℂ)) * E1b ^ 4 * E2b + ((1666735706884879209681286995427327570239073344013007800356458002812651270281892581321306508261009191847007557483437441671499 : ℂ) / (1078272104790457628852960671393352741315381313575822722583521992674795519408664287882462657871284625129369614085712613771250 : ℂ)) * E1b ^ 3 * E3 + ((-1335498477452371003474686441752127533344855558289789888314368381937733358131512430741730771936522704769408969441998073994034 : ℂ) / (8087040785928432216397205035450145559865359851818670419376414945060966395564982159118469934034634688470272105642844603284375 : ℂ)) * E1b ^ 2 * E2 + ((381775977674616084433090231624799945450050993987928248692420068046506374185132967794747181522702365604839947771953497710268149 : ℂ) / (57507845588824406872157902474312146203487003390710545204454506275989094368462095353731341753135180006899712751238006067800000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-383489647003732418028894578951808410703772461838651602040698606558839583889107251662873446911216686924616700967227925234922389 : ℂ) / (258785305149709830924710561134404657915691515258197453420045278241950924658079429091791037889108310031048707380571027305100000 : ℂ)) * E1b * E2b * E3 + ((-59664055546276955174064747325435577544050976707 : ℂ) / (77658616372902632179846552147204809727281720000 : ℂ)) * E2 ^ 3 + ((181137589687701196052599526647422741476487627311386429795034911135274777260622692962247990468981324925308476884446211194188031 : ℂ) / (1035141220598839323698842244537618631662766061032789813680181112967803698632317716367164151556433240124194829522284109220400000 : ℂ)) * E2 * E2b + ((-59664055546276955174064747325435577544050976707 : ℂ) / (77658616372902632179846552147204809727281720000 : ℂ)) * E2b ^ 3 + ((422206676948156732291203465978428115976158609812415188267931190737347457657605055832193585345291136151903678599419301528082993 : ℂ) / (25878530514970983092471056113440465791569151525819745342004527824195092465807942909179103788910831003104870738057102730510000000 : ℂ)) := by
  unfold deg7_W0_p2_alg quadForm6
  ring

private lemma deg7_W0_p2_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W0_p2 w : ℝ) : ℂ) =
      deg7_W0_p2_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W0_p2 deg7_W0_p2_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W0_p3_rest (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((264720878742204704671825153992803261706065795324032572547024348032200866052287980774193 : ℝ) / (77436956082456733412234463535446329132988998794588616644909915241763265273495511363965500 : ℝ)) * sq6 w (((-1839588849714093066082871256946347155994935003500700323731813051857885332281674075958403 : ℂ) / (2647208787422047046718251539928032617060657953240325725470243480322008660522879807741930 : ℂ))) (((-941579845053978938542186339650711920891175096626246223041636167385690726950263565947819 : ℂ) / (2117767029937637637374601231942426093648526362592260580376194784257606928418303846193544 : ℂ)) * E1b) (E2b) ((0 : ℂ)) ((0 : ℂ)) (((1477419474438078770169410566326817760192983684172729508254459123071960321786494902604987 : ℂ) / (10588835149688188186873006159712130468242631812961302901880973921288034642091519230967720 : ℂ)) * E1) +
  ((2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℝ) / (2878938310127625888280530728439242301518881057946520902411239365226788613213071557687831110769618400000 : ℝ)) * sq6 w (((-3484903733655199160772368278049276064021029173233451402302284390494308396276138507896941455807750088 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ))) (((1064173343508368610607310175019483026731583125897218725616887889038587803350170275515225717753421305 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (E1)

private lemma deg7_W0_p3_rest_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W0_p3_rest w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W0_p3_rest; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W0_p3_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((264720878742204704671825153992803261706065795324032572547024348032200866052287980774193 : ℂ) / (77436956082456733412234463535446329132988998794588616644909915241763265273495511363965500 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-1839588849714093066082871256946347155994935003500700323731813051857885332281674075958403 : ℂ) / (2647208787422047046718251539928032617060657953240325725470243480322008660522879807741930 : ℂ))) (((-941579845053978938542186339650711920891175096626246223041636167385690726950263565947819 : ℂ) / (2117767029937637637374601231942426093648526362592260580376194784257606928418303846193544 : ℂ)) * E1b) (E2b) ((0 : ℂ)) ((0 : ℂ)) (((1477419474438078770169410566326817760192983684172729508254459123071960321786494902604987 : ℂ) / (10588835149688188186873006159712130468242631812961302901880973921288034642091519230967720 : ℂ)) * E1)
    (((-1839588849714093066082871256946347155994935003500700323731813051857885332281674075958403 : ℂ) / (2647208787422047046718251539928032617060657953240325725470243480322008660522879807741930 : ℂ))) (((-941579845053978938542186339650711920891175096626246223041636167385690726950263565947819 : ℂ) / (2117767029937637637374601231942426093648526362592260580376194784257606928418303846193544 : ℂ)) * E1) (E2) ((0 : ℂ)) ((0 : ℂ)) (((1477419474438078770169410566326817760192983684172729508254459123071960321786494902604987 : ℂ) / (10588835149688188186873006159712130468242631812961302901880973921288034642091519230967720 : ℂ)) * E1b) +
  ((2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ) / (2878938310127625888280530728439242301518881057946520902411239365226788613213071557687831110769618400000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-3484903733655199160772368278049276064021029173233451402302284390494308396276138507896941455807750088 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ))) (((1064173343508368610607310175019483026731583125897218725616887889038587803350170275515225717753421305 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (E1)
    (((-3484903733655199160772368278049276064021029173233451402302284390494308396276138507896941455807750088 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ))) (((1064173343508368610607310175019483026731583125897218725616887889038587803350170275515225717753421305 : ℂ) / (2420730390146830550165058103029793037289446047336232676685396501455720592925968232381715738054328783 : ℂ)) * E1) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (E1b) +
  ((793050014292662548297175960527583739637370725953239617877423424710177228038992660671899637795540083297155277 : ℂ) / (1500076697630424503704019902289245858756668657998983127279216252334664028654714008438124602366885914348279408000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    ((-1 : ℂ)) (E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))
    ((-1 : ℂ)) (E1) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W0_p3_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W0_p3_alg E1 E1b E2 E2b E3 = ((-23473894509365213217775442396789584976385674029240739450271687982264489485535514785173458 : ℂ) / (1991691257264833678298211510685347971527494824963698987780604815888972872260687020678125 : ℂ)) * E1 ^ 6 + ((236537357334604848030164479025922090292480922884441696747792110707055410785588156809153133 : ℂ) / (9560118034871201655831415251289670263331975159825755141346903116267069786851297699255000 : ℂ)) * E1 ^ 4 * E2 + ((-9422096440732511820668728212601501804760757350466395083024898851666964156175886408296659 : ℂ) / (1720821246276816298049654745232140647399755528768635925442442560928072561633233585865900 : ℂ)) * E1 ^ 3 * E3 + ((-240134181816510279734984589141974571349729288068510301237942572475876442646054174723990239 : ℂ) / (22944283283690883973995396603095208631996740383581812339232567479040967488443114478212000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((202980389939374043330918310738393617553462723383561184485774675237328969498056163105589297 : ℂ) / (344164249255363259609930949046428129479951105753727185088488512185614512326646717173180000 : ℂ)) * E1 ^ 2 * E2b + ((-271633677802291331774597803693571256138807377638834483432887920187586473834209929546996811 : ℂ) / (3441642492553632596099309490464281294799511057537271850884885121856145123266467171731800000 : ℂ)) * E1 * E1b + ((241761113665831606412912151836257962060053675007015266383753755413934860744138199435354029 : ℂ) / (103249274776608977882979284713928438843985331726118155526546553655684353697994015151954000 : ℂ)) * E1 * E2 * E3 + ((-23473894509365213217775442396789584976385674029240739450271687982264489485535514785173458 : ℂ) / (1991691257264833678298211510685347971527494824963698987780604815888972872260687020678125 : ℂ)) * E1b ^ 6 + ((236537357334604848030164479025922090292480922884441696747792110707055410785588156809153133 : ℂ) / (9560118034871201655831415251289670263331975159825755141346903116267069786851297699255000 : ℂ)) * E1b ^ 4 * E2b + ((-9422096440732511820668728212601501804760757350466395083024898851666964156175886408296659 : ℂ) / (1720821246276816298049654745232140647399755528768635925442442560928072561633233585865900 : ℂ)) * E1b ^ 3 * E3 + ((202980389939374043330918310738393617553462723383561184485774675237328969498056163105589297 : ℂ) / (344164249255363259609930949046428129479951105753727185088488512185614512326646717173180000 : ℂ)) * E1b ^ 2 * E2 + ((-240134181816510279734984589141974571349729288068510301237942572475876442646054174723990239 : ℂ) / (22944283283690883973995396603095208631996740383581812339232567479040967488443114478212000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((241761113665831606412912151836257962060053675007015266383753755413934860744138199435354029 : ℂ) / (103249274776608977882979284713928438843985331726118155526546553655684353697994015151954000 : ℂ)) * E1b * E2b * E3 + ((1052154864228148885377348205469575208850500399412366448139418699945043099166981028366298 : ℂ) / (6453079673538061117686205294620527427749083232882384720409159603480272106124625946997125 : ℂ)) * E2 * E2b + ((242974475114524402533888123692021844330445461469926543011365564794888088845643205907518377 : ℂ) / (10324927477660897788297928471392843884398533172611815552654655365568435369799401515195400000 : ℂ)) := by
  unfold deg7_W0_p3_alg quadForm6
  ring

private lemma deg7_W0_p3_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W0_p3_rest w + ((793050014292662548297175960527583739637370725953239617877423424710177228038992660671899637795540083297155277 : ℝ) / (1500076697630424503704019902289245858756668657998983127279216252334664028654714008438124602366885914348279408000 : ℝ)) * sq6 w (-1 : ℂ) (starRingEnd ℂ (elemSym 6 w 1 / 6)) 0 0 0 0 : ℝ) : ℂ) =
      deg7_W0_p3_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W0_p3_rest deg7_W0_p3_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W1_p0 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((14797 : ℝ) / (2000 : ℝ)) * sq6 w (((-6 : ℂ) / (14797 : ℂ)) * E1) (((422 : ℂ) / (14797 : ℂ)) * E1 * E1b + ((6028 : ℂ) / (14797 : ℂ))) (((-2671 : ℂ) / (14797 : ℂ)) * E1 * E2b + ((-18182 : ℂ) / (14797 : ℂ)) * E1b) (((-14296 : ℂ) / (14797 : ℂ)) * E1b ^ 2 + ((40874 : ℂ) / (14797 : ℂ)) * E2b) (E1 * E2 + ((6050 : ℂ) / (14797 : ℂ)) * E1b * E2b + ((-36966 : ℂ) / (14797 : ℂ)) * E3) (((-18781 : ℂ) / (14797 : ℂ)) * E1 ^ 2 + ((22731 : ℂ) / (14797 : ℂ)) * E2) +
  ((12982247 : ℝ) / (29594000 : ℝ)) * sq6 w (((-309610589200616 : ℂ) / (2514009600011835 : ℂ)) * E1) (((8352289 : ℂ) / (12982247 : ℂ)) * E1 * E1b + ((12011104885573 : ℂ) / (31133245820580 : ℂ))) (((-3698024 : ℂ) / (12982247 : ℂ)) * E1 * E2b + ((-33204266 : ℂ) / (12982247 : ℂ)) * E1b) (((-8535534 : ℂ) / (12982247 : ℂ)) * E1b ^ 2 + ((58004004 : ℂ) / (12982247 : ℂ)) * E2b) (E1b * E2b + ((-268753400114957 : ℂ) / (74489173333684 : ℂ)) * E3) (((-8568576 : ℂ) / (12982247 : ℂ)) * E1 ^ 2 + ((18097499 : ℂ) / (12982247 : ℂ)) * E2) +
  ((1 : ℝ) / (1000 : ℝ)) * sq6 w (E1b * E2) ((-1 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

private lemma deg7_W1_p0_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W1_p0 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W1_p0; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W1_p0_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((14797 : ℂ) / (2000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-6 : ℂ) / (14797 : ℂ)) * E1) (((422 : ℂ) / (14797 : ℂ)) * E1 * E1b + ((6028 : ℂ) / (14797 : ℂ))) (((-2671 : ℂ) / (14797 : ℂ)) * E1 * E2b + ((-18182 : ℂ) / (14797 : ℂ)) * E1b) (((-14296 : ℂ) / (14797 : ℂ)) * E1b ^ 2 + ((40874 : ℂ) / (14797 : ℂ)) * E2b) (E1 * E2 + ((6050 : ℂ) / (14797 : ℂ)) * E1b * E2b + ((-36966 : ℂ) / (14797 : ℂ)) * E3) (((-18781 : ℂ) / (14797 : ℂ)) * E1 ^ 2 + ((22731 : ℂ) / (14797 : ℂ)) * E2)
    (((-6 : ℂ) / (14797 : ℂ)) * E1b) (((422 : ℂ) / (14797 : ℂ)) * E1b * E1 + ((6028 : ℂ) / (14797 : ℂ))) (((-2671 : ℂ) / (14797 : ℂ)) * E1b * E2 + ((-18182 : ℂ) / (14797 : ℂ)) * E1) (((-14296 : ℂ) / (14797 : ℂ)) * E1 ^ 2 + ((40874 : ℂ) / (14797 : ℂ)) * E2) (E1b * E2b + ((6050 : ℂ) / (14797 : ℂ)) * E1 * E2 + ((-36966 : ℂ) / (14797 : ℂ)) * E3) (((-18781 : ℂ) / (14797 : ℂ)) * E1b ^ 2 + ((22731 : ℂ) / (14797 : ℂ)) * E2b) +
  ((12982247 : ℂ) / (29594000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-309610589200616 : ℂ) / (2514009600011835 : ℂ)) * E1) (((8352289 : ℂ) / (12982247 : ℂ)) * E1 * E1b + ((12011104885573 : ℂ) / (31133245820580 : ℂ))) (((-3698024 : ℂ) / (12982247 : ℂ)) * E1 * E2b + ((-33204266 : ℂ) / (12982247 : ℂ)) * E1b) (((-8535534 : ℂ) / (12982247 : ℂ)) * E1b ^ 2 + ((58004004 : ℂ) / (12982247 : ℂ)) * E2b) (E1b * E2b + ((-268753400114957 : ℂ) / (74489173333684 : ℂ)) * E3) (((-8568576 : ℂ) / (12982247 : ℂ)) * E1 ^ 2 + ((18097499 : ℂ) / (12982247 : ℂ)) * E2)
    (((-309610589200616 : ℂ) / (2514009600011835 : ℂ)) * E1b) (((8352289 : ℂ) / (12982247 : ℂ)) * E1b * E1 + ((12011104885573 : ℂ) / (31133245820580 : ℂ))) (((-3698024 : ℂ) / (12982247 : ℂ)) * E1b * E2 + ((-33204266 : ℂ) / (12982247 : ℂ)) * E1) (((-8535534 : ℂ) / (12982247 : ℂ)) * E1 ^ 2 + ((58004004 : ℂ) / (12982247 : ℂ)) * E2) (E1 * E2 + ((-268753400114957 : ℂ) / (74489173333684 : ℂ)) * E3) (((-8568576 : ℂ) / (12982247 : ℂ)) * E1b ^ 2 + ((18097499 : ℂ) / (12982247 : ℂ)) * E2b) +
  ((1 : ℂ) / (1000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (E1b * E2) ((-1 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))
    (E1 * E2b) ((-1 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W1_p0_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W1_p0_alg E1 E1b E2 E2b E3 = ((-3277693058145172866 : ℂ) / (11638933333388125 : ℂ)) * E1 ^ 7 * E1b + ((-76277733069879063 : ℂ) / (36033849329375 : ℂ)) * E1 ^ 6 + ((25038506043332272503 : ℂ) / (23277866666776250 : ℂ)) * E1 ^ 5 * E1b * E2 + ((14326281717 : ℂ) / (1793053750 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2b + ((-19682129600296989640775229 : ℂ) / (133563091580362097515000 : ℂ)) * E1 ^ 4 * E1b * E3 + ((969878182289494503 : ℂ) / (144135397317500 : ℂ)) * E1 ^ 4 * E2 + ((-133161387701579493 : ℂ) / (11638933333388125 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-23323649917145668869 : ℂ) / (18622293333421000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((11769366528314096191 : ℂ) / (139667200000657500 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-8362809451224342831152789 : ℂ) / (4962096281623359660000 : ℂ)) * E1 ^ 3 * E3 + ((14326281717 : ℂ) / (1793053750 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2 + ((-6178811969 : ℂ) / (717221500 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 * E2b + ((328496368804090637 : ℂ) / (24647152941292500 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((218644762364115778062590917 : ℂ) / (961654259378607102108000 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((-1016944502957963443273 : ℂ) / (167600640000789000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((-2036867437 : ℂ) / (430332900 : ℂ)) * E1 ^ 2 * E2 * E2b ^ 2 + ((86982989064423772039 : ℂ) / (335201280001578000 : ℂ)) * E1 ^ 2 * E2b + ((-3277693058145172866 : ℂ) / (11638933333388125 : ℂ)) * E1 * E1b ^ 7 + ((25038506043332272503 : ℂ) / (23277866666776250 : ℂ)) * E1 * E1b ^ 5 * E2b + ((-19682129600296989640775229 : ℂ) / (133563091580362097515000 : ℂ)) * E1 * E1b ^ 4 * E3 + ((11769366528314096191 : ℂ) / (139667200000657500 : ℂ)) * E1 * E1b ^ 3 * E2 + ((-23323649917145668869 : ℂ) / (18622293333421000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((218644762364115778062590917 : ℂ) / (961654259378607102108000 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((1575882324798314167 : ℂ) / (3724458666684200 : ℂ)) * E1 * E1b * E2 ^ 3 + ((-64281734319541453423 : ℂ) / (335201280001578000 : ℂ)) * E1 * E1b * E2 * E2b + ((1575882324798314167 : ℂ) / (3724458666684200 : ℂ)) * E1 * E1b * E2b ^ 3 + ((2132671996757019959002883 : ℂ) / (240413564844651775527000 : ℂ)) * E1 * E1b * E3 ^ 2 + ((11917523496437935876185269689 : ℂ) / (324558312540279896961450000 : ℂ)) * E1 * E1b + ((8996055162813740860330911007 : ℂ) / (3846617037514428408432000 : ℂ)) * E1 * E2 * E3 + ((-217546779979460322085892 : ℂ) / (6010339121116294388175 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-76277733069879063 : ℂ) / (36033849329375 : ℂ)) * E1b ^ 6 + ((969878182289494503 : ℂ) / (144135397317500 : ℂ)) * E1b ^ 4 * E2b + ((-8362809451224342831152789 : ℂ) / (4962096281623359660000 : ℂ)) * E1b ^ 3 * E3 + ((-2036867437 : ℂ) / (430332900 : ℂ)) * E1b ^ 2 * E2 ^ 2 * E2b + ((86982989064423772039 : ℂ) / (335201280001578000 : ℂ)) * E1b ^ 2 * E2 + ((-1016944502957963443273 : ℂ) / (167600640000789000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-217546779979460322085892 : ℂ) / (6010339121116294388175 : ℂ)) * E1b * E2 ^ 2 * E3 + ((8996055162813740860330911007 : ℂ) / (3846617037514428408432000 : ℂ)) * E1b * E2b * E3 + ((161322657590862299 : ℂ) / (138369981424800 : ℂ)) * E2 ^ 3 + ((-325700986342813433 : ℂ) / (518887430343000 : ℂ)) * E2 * E2b + ((161322657590862299 : ℂ) / (138369981424800 : ℂ)) * E2b ^ 3 + ((-2559988458591427556297842909 : ℂ) / (3846617037514428408432000 : ℂ)) * E3 ^ 2 + ((193245175939854035630557 : ℂ) / (24887294044055240400000 : ℂ)) := by
  unfold deg7_W1_p0_alg quadForm6
  ring

private lemma deg7_W1_p0_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W1_p0 w : ℝ) : ℂ) =
      deg7_W1_p0_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W1_p0 deg7_W1_p0_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W1_p1 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((721121999 : ℝ) / (1038579760 : ℝ)) * sq6 w (((500636406332354183 : ℂ) / (3491128362189004875 : ℂ)) * E1) (((-16968286018 : ℂ) / (18028049975 : ℂ)) * E1 * E1b + ((21445318151165211 : ℂ) / (39784938600444500 : ℂ))) (E1 * E2b + ((-10427726748 : ℂ) / (18028049975 : ℂ)) * E1b) (((-20198813061 : ℂ) / (18028049975 : ℂ)) * E1b ^ 2 + ((3086567308 : ℂ) / (3605609995 : ℂ)) * E2b) (((892359107205362 : ℂ) / (5172042018057785 : ℂ)) * E3) (((-3621261684507047933 : ℂ) / (13964513448756019500 : ℂ)) * E1 ^ 2 + ((3395534229 : ℂ) / (18028049975 : ℂ)) * E2) +
  ((156832127420512637151743 : ℝ) / (9496319319691345009606400 : ℝ)) * sq6 w (((78781946536756498456097312 : ℂ) / (529308430044230150387132625 : ℂ)) * E1) (((-419527835420201286256468 : ℂ) / (3920803185512815928793575 : ℂ)) * E1 * E1b + ((-326424992370639431104517929 : ℂ) / (529308430044230150387132625 : ℂ))) (((2487014178437940429653784 : ℂ) / (3920803185512815928793575 : ℂ)) * E1b) (((1285259918472333741979448 : ℂ) / (3920803185512815928793575 : ℂ)) * E1b ^ 2 + ((-186074631036404496899456 : ℂ) / (156832127420512637151743 : ℂ)) * E2b) (E3) (((79971276035395280863200872 : ℂ) / (529308430044230150387132625 : ℂ)) * E1 ^ 2 + ((-1379670561474349341423052 : ℂ) / (3920803185512815928793575 : ℂ)) * E2) +
  ((3912076208220355723170795511399552052254621 : ℝ) / (2613886005388935692033269777992326456700000000 : ℝ)) * sq6 w (((7395220906531659493584520207896841526908244 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ)) * E1) (((1007026081551592233869691532100740235187960 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1 * E1b + ((-36005804101816926629156657732709907972261073 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ))) (((91663064980349943640736245954964057763120 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1b) (((2688986692789562666571242853025281932281140 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1b ^ 2 + ((-1911270240317841160719711095557444863894000 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2b) ((0 : ℂ)) (E1 ^ 2 + ((-2609528118858989724802517544166086030775860 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2)

private lemma deg7_W1_p1_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W1_p1 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W1_p1; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W1_p1_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((721121999 : ℂ) / (1038579760 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((500636406332354183 : ℂ) / (3491128362189004875 : ℂ)) * E1) (((-16968286018 : ℂ) / (18028049975 : ℂ)) * E1 * E1b + ((21445318151165211 : ℂ) / (39784938600444500 : ℂ))) (E1 * E2b + ((-10427726748 : ℂ) / (18028049975 : ℂ)) * E1b) (((-20198813061 : ℂ) / (18028049975 : ℂ)) * E1b ^ 2 + ((3086567308 : ℂ) / (3605609995 : ℂ)) * E2b) (((892359107205362 : ℂ) / (5172042018057785 : ℂ)) * E3) (((-3621261684507047933 : ℂ) / (13964513448756019500 : ℂ)) * E1 ^ 2 + ((3395534229 : ℂ) / (18028049975 : ℂ)) * E2)
    (((500636406332354183 : ℂ) / (3491128362189004875 : ℂ)) * E1b) (((-16968286018 : ℂ) / (18028049975 : ℂ)) * E1b * E1 + ((21445318151165211 : ℂ) / (39784938600444500 : ℂ))) (E1b * E2 + ((-10427726748 : ℂ) / (18028049975 : ℂ)) * E1) (((-20198813061 : ℂ) / (18028049975 : ℂ)) * E1 ^ 2 + ((3086567308 : ℂ) / (3605609995 : ℂ)) * E2) (((892359107205362 : ℂ) / (5172042018057785 : ℂ)) * E3) (((-3621261684507047933 : ℂ) / (13964513448756019500 : ℂ)) * E1b ^ 2 + ((3395534229 : ℂ) / (18028049975 : ℂ)) * E2b) +
  ((156832127420512637151743 : ℂ) / (9496319319691345009606400 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((78781946536756498456097312 : ℂ) / (529308430044230150387132625 : ℂ)) * E1) (((-419527835420201286256468 : ℂ) / (3920803185512815928793575 : ℂ)) * E1 * E1b + ((-326424992370639431104517929 : ℂ) / (529308430044230150387132625 : ℂ))) (((2487014178437940429653784 : ℂ) / (3920803185512815928793575 : ℂ)) * E1b) (((1285259918472333741979448 : ℂ) / (3920803185512815928793575 : ℂ)) * E1b ^ 2 + ((-186074631036404496899456 : ℂ) / (156832127420512637151743 : ℂ)) * E2b) (E3) (((79971276035395280863200872 : ℂ) / (529308430044230150387132625 : ℂ)) * E1 ^ 2 + ((-1379670561474349341423052 : ℂ) / (3920803185512815928793575 : ℂ)) * E2)
    (((78781946536756498456097312 : ℂ) / (529308430044230150387132625 : ℂ)) * E1b) (((-419527835420201286256468 : ℂ) / (3920803185512815928793575 : ℂ)) * E1b * E1 + ((-326424992370639431104517929 : ℂ) / (529308430044230150387132625 : ℂ))) (((2487014178437940429653784 : ℂ) / (3920803185512815928793575 : ℂ)) * E1) (((1285259918472333741979448 : ℂ) / (3920803185512815928793575 : ℂ)) * E1 ^ 2 + ((-186074631036404496899456 : ℂ) / (156832127420512637151743 : ℂ)) * E2) (E3) (((79971276035395280863200872 : ℂ) / (529308430044230150387132625 : ℂ)) * E1b ^ 2 + ((-1379670561474349341423052 : ℂ) / (3920803185512815928793575 : ℂ)) * E2b) +
  ((3912076208220355723170795511399552052254621 : ℂ) / (2613886005388935692033269777992326456700000000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((7395220906531659493584520207896841526908244 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ)) * E1) (((1007026081551592233869691532100740235187960 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1 * E1b + ((-36005804101816926629156657732709907972261073 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ))) (((91663064980349943640736245954964057763120 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1b) (((2688986692789562666571242853025281932281140 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1b ^ 2 + ((-1911270240317841160719711095557444863894000 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2b) ((0 : ℂ)) (E1 ^ 2 + ((-2609528118858989724802517544166086030775860 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2)
    (((7395220906531659493584520207896841526908244 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ)) * E1b) (((1007026081551592233869691532100740235187960 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1b * E1 + ((-36005804101816926629156657732709907972261073 : ℂ) / (35208685873983201508537159602595968470291589 : ℂ))) (((91663064980349943640736245954964057763120 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1) (((2688986692789562666571242853025281932281140 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E1 ^ 2 + ((-1911270240317841160719711095557444863894000 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2) ((0 : ℂ)) (E1b ^ 2 + ((-2609528118858989724802517544166086030775860 : ℂ) / (3912076208220355723170795511399552052254621 : ℂ)) * E2b)

set_option maxHeartbeats 1200000 in
private lemma deg7_W1_p1_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W1_p1_alg E1 E1b E2 E2b E3 = ((1416488922456654627 : ℂ) / (58194666666940625 : ℂ)) * E1 ^ 7 * E1b + ((-5795422550140882362 : ℂ) / (58194666666940625 : ℂ)) * E1 ^ 6 + ((-420009775186309920921593822520591408654453762977963941680837 : ℂ) / (21427009027110833606515490774028561350643208141394408365000 : ℂ)) * E1 ^ 5 * E1b * E2 + ((-1117741135411122151199463 : ℂ) / (133563091580362097515000 : ℂ)) * E1 ^ 4 * E1b * E3 + ((274003215676544795056857781094515932199370075393309276107368779 : ℂ) / (1092777460382652513932290029475456628882803615211114826615000 : ℂ)) * E1 ^ 4 * E2 + ((2026254892836003156510905240814217742395763005178052811009751 : ℂ) / (409791547643494692724608761053296235831051355704168059980625 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-33042733064803300322552694785270675040075926020591730350975213 : ℂ) / (874221968306122011145832023580365303106242892168891861292000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((138971489758780680075235900592898378771467411818048872961378 : ℂ) / (81958309528698938544921752210659247166210271140833611996125 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-218806052453438657568269388842225721315103163804008076874686131283 : ℂ) / (5517122818614851157392804234286887494713698235331332442733676000 : ℂ)) * E1 ^ 3 * E3 + ((-884395863889394419542416732371217595543880997046735664856851123 : ℂ) / (49174985717219363126953051326395548299726162684500167197675000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((275974892712177985191613607980008517787001234928916216039275974046951 : ℂ) / (11286194245946447184306546528606209518352655356742795733685523204000 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((-451980614498738234959577823614265527015292106769530632587196797 : ℂ) / (2622665904918366033437496070741095909318728676506675583876000 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((6552657292464518303668237161454109341618489660391896511425859 : ℂ) / (248463085729108361062499627754419612461774295669053476367200 : ℂ)) * E1 ^ 2 * E2b + ((1416488922456654627 : ℂ) / (58194666666940625 : ℂ)) * E1 * E1b ^ 7 + ((-420009775186309920921593822520591408654453762977963941680837 : ℂ) / (21427009027110833606515490774028561350643208141394408365000 : ℂ)) * E1 * E1b ^ 5 * E2b + ((-1117741135411122151199463 : ℂ) / (133563091580362097515000 : ℂ)) * E1 * E1b ^ 4 * E3 + ((138971489758780680075235900592898378771467411818048872961378 : ℂ) / (81958309528698938544921752210659247166210271140833611996125 : ℂ)) * E1 * E1b ^ 3 * E2 + ((-33042733064803300322552694785270675040075926020591730350975213 : ℂ) / (874221968306122011145832023580365303106242892168891861292000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((275974892712177985191613607980008517787001234928916216039275974046951 : ℂ) / (11286194245946447184306546528606209518352655356742795733685523204000 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((1888173061235962785927424673666242013547041469947884485023933 : ℂ) / (65566647622959150835937401768527397732968216912666889596900 : ℂ)) * E1 * E1b * E2 ^ 3 + ((-13331032450146405021264267894524661047011684513081722821449373 : ℂ) / (1966999428688774525078122053055821931989046507380006687907000 : ℂ)) * E1 * E1b * E2 * E2b + ((1888173061235962785927424673666242013547041469947884485023933 : ℂ) / (65566647622959150835937401768527397732968216912666889596900 : ℂ)) * E1 * E1b * E2b ^ 3 + ((1228309639771211862864577 : ℂ) / (240413564844651775527000 : ℂ)) * E1 * E1b * E3 ^ 2 + ((-54287077040818862861120896104781964153763690027968473897533747788987797 : ℂ) / (11427271674020777774110378360213787137332063548702080680356592244050000 : ℂ)) * E1 * E1b + ((3076362641512839553052011216404727786138105523580073289501609677820629 : ℂ) / (135434330951357366211678558343274514220231864280913548804226278448000 : ℂ)) * E1 * E2 * E3 + ((-2841793465435010308062281402857906197160732222584621970040272142738 : ℂ) / (211616142111495884705747747411366428469112287938927420006603560075 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-5795422550140882362 : ℂ) / (58194666666940625 : ℂ)) * E1b ^ 6 + ((274003215676544795056857781094515932199370075393309276107368779 : ℂ) / (1092777460382652513932290029475456628882803615211114826615000 : ℂ)) * E1b ^ 4 * E2b + ((-218806052453438657568269388842225721315103163804008076874686131283 : ℂ) / (5517122818614851157392804234286887494713698235331332442733676000 : ℂ)) * E1b ^ 3 * E3 + ((6552657292464518303668237161454109341618489660391896511425859 : ℂ) / (248463085729108361062499627754419612461774295669053476367200 : ℂ)) * E1b ^ 2 * E2 + ((-451980614498738234959577823614265527015292106769530632587196797 : ℂ) / (2622665904918366033437496070741095909318728676506675583876000 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-2841793465435010308062281402857906197160732222584621970040272142738 : ℂ) / (211616142111495884705747747411366428469112287938927420006603560075 : ℂ)) * E1b * E2 ^ 2 * E3 + ((3076362641512839553052011216404727786138105523580073289501609677820629 : ℂ) / (135434330951357366211678558343274514220231864280913548804226278448000 : ℂ)) * E1b * E2b * E3 + ((29439214974370253851138577177115624169865019173525691300193 : ℂ) / (974365042074934749264704422566351421418722728113935201440 : ℂ)) * E2 ^ 3 + ((-19522620101037555872256041077962618526966416116098627275814 : ℂ) / (761222689121042772863050330129962047983377131339011876125 : ℂ)) * E2 * E2b + ((29439214974370253851138577177115624169865019173525691300193 : ℂ) / (974365042074934749264704422566351421418722728113935201440 : ℂ)) * E2b ^ 3 + ((5192818527832019392063913 : ℂ) / (769323407502885681686400 : ℂ)) * E3 ^ 2 + ((71183318512563036486380631775795009128224955262031822308859956357721 : ℂ) / (56605680118988372874850171443783465695762543894499470862447515760000 : ℂ)) := by
  unfold deg7_W1_p1_alg quadForm6
  ring

private lemma deg7_W1_p1_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W1_p1 w : ℝ) : ℂ) =
      deg7_W1_p1_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W1_p1 deg7_W1_p1_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W1_p2 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((49697862340451289532173909817684194279789987 : ℝ) / (48900952602754446539634943892494400653182762500 : ℝ)) * sq6 w (((203316660559166679954511588666359313732614054650635 : ℂ) / (855465008990687629324801676647300424343417459866892 : ℂ)) * E1) (E1 * E1b + ((-285256268666121223091775920354851003247288318932723 : ℂ) / (213866252247671907331200419161825106085854364966723 : ℂ))) (((3629851603761872874393748670388011975051940 : ℂ) / (16565954113483763177391303272561398093263329 : ℂ)) * E1b) (((16965599311598343332397995465059362378221095 : ℂ) / (33131908226967526354782606545122796186526658 : ℂ)) * E1b ^ 2 + ((-14681645170432194581086047404021853684718795 : ℂ) / (49697862340451289532173909817684194279789987 : ℂ)) * E2b) ((0 : ℂ)) (((-67513657067055072460502355307183022721096985 : ℂ) / (198791449361805158128695639270736777119159948 : ℂ)) * E2) +
  ((61317390204843957257257577797182901853829011 : ℝ) / (59637434808541547438608691781221033135747984400 : ℝ)) * sq6 w (((-315508773485700541761439542797417252324002530410124653 : ℂ) / (593705032813847118914813238759839924666406324174642750 : ℂ)) * E1) (((-91683121408001349534514030276879608299964602022774911 : ℂ) / (296852516406923559457406619379919962333203162087321375 : ℂ))) (((171253766051371158385544408697785439773541198 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E1b) (E1b ^ 2 + ((-232078412496067901539029108345169775317119509 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E2b) ((0 : ℂ)) (((23709595493732408223936333076433511139565051 : ℂ) / (613173902048439572572575777971829018538290110 : ℂ)) * E2) +
  ((3662294586802895711469365660096079034223379221 : ℝ) / (3679043412290637435435454667830974111229740660000 : ℝ)) * sq6 w (((136433927643936914738341174144414001074672296358344683 : ℂ) / (394001462548297959978543846417389992356636506993167725 : ℂ)) * E1) (((-37635824676531500787842921859248958597411567427269553 : ℂ) / (35818314777117996361685804219762726577876046090287975 : ℂ))) (((-47435827023642535535233934814986148467061534 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E1b) (((-1034901300817508964158262705670233074695114183 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E2b) ((0 : ℂ)) (E2)

private lemma deg7_W1_p2_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W1_p2 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W1_p2; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W1_p2_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((49697862340451289532173909817684194279789987 : ℂ) / (48900952602754446539634943892494400653182762500 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((203316660559166679954511588666359313732614054650635 : ℂ) / (855465008990687629324801676647300424343417459866892 : ℂ)) * E1) (E1 * E1b + ((-285256268666121223091775920354851003247288318932723 : ℂ) / (213866252247671907331200419161825106085854364966723 : ℂ))) (((3629851603761872874393748670388011975051940 : ℂ) / (16565954113483763177391303272561398093263329 : ℂ)) * E1b) (((16965599311598343332397995465059362378221095 : ℂ) / (33131908226967526354782606545122796186526658 : ℂ)) * E1b ^ 2 + ((-14681645170432194581086047404021853684718795 : ℂ) / (49697862340451289532173909817684194279789987 : ℂ)) * E2b) ((0 : ℂ)) (((-67513657067055072460502355307183022721096985 : ℂ) / (198791449361805158128695639270736777119159948 : ℂ)) * E2)
    (((203316660559166679954511588666359313732614054650635 : ℂ) / (855465008990687629324801676647300424343417459866892 : ℂ)) * E1b) (E1b * E1 + ((-285256268666121223091775920354851003247288318932723 : ℂ) / (213866252247671907331200419161825106085854364966723 : ℂ))) (((3629851603761872874393748670388011975051940 : ℂ) / (16565954113483763177391303272561398093263329 : ℂ)) * E1) (((16965599311598343332397995465059362378221095 : ℂ) / (33131908226967526354782606545122796186526658 : ℂ)) * E1 ^ 2 + ((-14681645170432194581086047404021853684718795 : ℂ) / (49697862340451289532173909817684194279789987 : ℂ)) * E2) ((0 : ℂ)) (((-67513657067055072460502355307183022721096985 : ℂ) / (198791449361805158128695639270736777119159948 : ℂ)) * E2b) +
  ((61317390204843957257257577797182901853829011 : ℂ) / (59637434808541547438608691781221033135747984400 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-315508773485700541761439542797417252324002530410124653 : ℂ) / (593705032813847118914813238759839924666406324174642750 : ℂ)) * E1) (((-91683121408001349534514030276879608299964602022774911 : ℂ) / (296852516406923559457406619379919962333203162087321375 : ℂ))) (((171253766051371158385544408697785439773541198 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E1b) (E1b ^ 2 + ((-232078412496067901539029108345169775317119509 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E2b) ((0 : ℂ)) (((23709595493732408223936333076433511139565051 : ℂ) / (613173902048439572572575777971829018538290110 : ℂ)) * E2)
    (((-315508773485700541761439542797417252324002530410124653 : ℂ) / (593705032813847118914813238759839924666406324174642750 : ℂ)) * E1b) (((-91683121408001349534514030276879608299964602022774911 : ℂ) / (296852516406923559457406619379919962333203162087321375 : ℂ))) (((171253766051371158385544408697785439773541198 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E1) (E1 ^ 2 + ((-232078412496067901539029108345169775317119509 : ℂ) / (306586951024219786286287888985914509269145055 : ℂ)) * E2) ((0 : ℂ)) (((23709595493732408223936333076433511139565051 : ℂ) / (613173902048439572572575777971829018538290110 : ℂ)) * E2b) +
  ((3662294586802895711469365660096079034223379221 : ℂ) / (3679043412290637435435454667830974111229740660000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((136433927643936914738341174144414001074672296358344683 : ℂ) / (394001462548297959978543846417389992356636506993167725 : ℂ)) * E1) (((-37635824676531500787842921859248958597411567427269553 : ℂ) / (35818314777117996361685804219762726577876046090287975 : ℂ))) (((-47435827023642535535233934814986148467061534 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E1b) (((-1034901300817508964158262705670233074695114183 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E2b) ((0 : ℂ)) (E2)
    (((136433927643936914738341174144414001074672296358344683 : ℂ) / (394001462548297959978543846417389992356636506993167725 : ℂ)) * E1b) (((-37635824676531500787842921859248958597411567427269553 : ℂ) / (35818314777117996361685804219762726577876046090287975 : ℂ))) (((-47435827023642535535233934814986148467061534 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E1) (((-1034901300817508964158262705670233074695114183 : ℂ) / (3662294586802895711469365660096079034223379221 : ℂ)) * E2) ((0 : ℂ)) (E2b)

set_option maxHeartbeats 1200000 in
private lemma deg7_W1_p2_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W1_p2_alg E1 E1b E2 E2b E3 = ((3498633840907556894122940202326348384689092383 : ℂ) / (2445047630137722326981747194624720032659138125 : ℂ)) * E1 ^ 5 * E1b * E2 + ((-5824776399730234862482419233955757007578243744 : ℂ) / (7335142890413166980945241583874160097977414375 : ℂ)) * E1 ^ 4 * E2 + ((-22907280759866014649999081335985942360167953511276631 : ℂ) / (157827665597294017254720527599458027501345243124771875 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-4646722612256019161118709791902026722881808268 : ℂ) / (1467028578082633396189048316774832019595482875 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((162533466589632341475185680514699158238596839992585452950643440004751107544857924952961944761821277 : ℂ) / (1156022810729414983002884154549661894145619039111017305934427366903595514648365600163271794480418750 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-14410486878492245407177270471772638034254142919911143 : ℂ) / (568179596150258462116993899358048899004842875249178750 : ℂ)) * E1 ^ 3 * E3 + ((-110335801663231230780686288449195422948022177514980614942978069725899484093321258275723371094867564 : ℂ) / (1734034216094122474504326231824492841218428558666525958901641050355393271972548400244907691720628125 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((9293445224512038322237419583804053445763616536 : ℂ) / (13203257202743700565701434850973488176359345875 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((22988965863963242827578061748451823686758606737 : ℂ) / (17604342936991600754268579801297984235145794500 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((1465654016080083098765348249897751296018952104971378435224421172778561532792963240008950581915870039 : ℂ) / (20808410593129469694051914781893914094621142703998311506819692604264719263670580802938892300647537500 : ℂ)) * E1 ^ 2 * E2b + ((3498633840907556894122940202326348384689092383 : ℂ) / (2445047630137722326981747194624720032659138125 : ℂ)) * E1 * E1b ^ 5 * E2b + ((162533466589632341475185680514699158238596839992585452950643440004751107544857924952961944761821277 : ℂ) / (1156022810729414983002884154549661894145619039111017305934427366903595514648365600163271794480418750 : ℂ)) * E1 * E1b ^ 3 * E2 + ((-4646722612256019161118709791902026722881808268 : ℂ) / (1467028578082633396189048316774832019595482875 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((9293445224512038322237419583804053445763616536 : ℂ) / (13203257202743700565701434850973488176359345875 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((10387166468998330496097557739780418413845387693 : ℂ) / (7041737174796640301707431920519193694058317800 : ℂ)) * E1 * E1b * E2 ^ 3 + ((-201266100729893462116983807152739040517420668060814665138608032400763431982314167953727380904209553 : ℂ) / (693613686437648989801730492729797136487371423466610383560656420142157308789019360097963076688251250 : ℂ)) * E1 * E1b * E2 * E2b + ((10387166468998330496097557739780418413845387693 : ℂ) / (7041737174796640301707431920519193694058317800 : ℂ)) * E1 * E1b * E2b ^ 3 + ((-115661126503091438809329308715810962810044927290481811999629484385051741518772675000993900782189882423356757 : ℂ) / (5036930817149320182508203696737967493887669791883057179531112053719756317236939445907324901170496263256484375 : ℂ)) * E1 * E1b + ((-574862892722146991127087323971040405665814382916748072280891726361484134231760920490768339407652389 : ℂ) / (2080841059312946969405191478189391409462114270399831150681969260426471926367058080293889230064753750 : ℂ)) * E1 * E2 * E3 + ((-229617754269692453399153917915135667638543177 : ℂ) / (633756345731697627153668872846727432465248602 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-5824776399730234862482419233955757007578243744 : ℂ) / (7335142890413166980945241583874160097977414375 : ℂ)) * E1b ^ 4 * E2b + ((-14410486878492245407177270471772638034254142919911143 : ℂ) / (568179596150258462116993899358048899004842875249178750 : ℂ)) * E1b ^ 3 * E3 + ((1465654016080083098765348249897751296018952104971378435224421172778561532792963240008950581915870039 : ℂ) / (20808410593129469694051914781893914094621142703998311506819692604264719263670580802938892300647537500 : ℂ)) * E1b ^ 2 * E2 + ((22988965863963242827578061748451823686758606737 : ℂ) / (17604342936991600754268579801297984235145794500 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-229617754269692453399153917915135667638543177 : ℂ) / (633756345731697627153668872846727432465248602 : ℂ)) * E1b * E2 ^ 2 * E3 + ((-574862892722146991127087323971040405665814382916748072280891726361484134231760920490768339407652389 : ℂ) / (2080841059312946969405191478189391409462114270399831150681969260426471926367058080293889230064753750 : ℂ)) * E1b * E2b * E3 + ((-222032381731267742615965182573306834949970683 : ℂ) / (845008460975596836204891830462303243286998136 : ℂ)) * E2 ^ 3 + ((148651737803327957979140459854727172214502274150115984971328491966352196793709477269696351884602591 : ℂ) / (5548909491501191918413843941838377091898971387732883068485251361137258470312154880783704613506010000 : ℂ)) * E2 * E2b + ((-222032381731267742615965182573306834949970683 : ℂ) / (845008460975596836204891830462303243286998136 : ℂ)) * E2b ^ 3 + ((132102041993356521868897674058267514104436100622406597109982133276934906450267031223546550153338368940101717 : ℂ) / (7326444824944465720011932649800679991109337879102628624772526623592372825071911921319745310793449110191250000 : ℂ)) := by
  unfold deg7_W1_p2_alg quadForm6
  ring

private lemma deg7_W1_p2_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W1_p2 w : ℝ) : ℂ) =
      deg7_W1_p2_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W1_p2 deg7_W1_p2_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W1_p3 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((32382546713951830582387894873551986523076191821 : ℝ) / (14649178347211582845877462640384316136893516884000 : ℝ)) * sq6 w (((-3442922580048869371645430935103940093459286946998675426 : ℂ) / (31354369282800813858362261383119209237781662731396224525 : ℂ)) * E1) (((-1903935637086905224408660437592221348260003943801749207 : ℂ) / (4479195611828687694051751626159887033968808961628032075 : ℂ))) (((-15062134705628655723000813127459353451455681226 : ℂ) / (32382546713951830582387894873551986523076191821 : ℂ)) * E1b) (E2b) ((0 : ℂ)) ((0 : ℂ)) +
  ((1071801518354052090281709760973125428494283363698408038345120921 : ℝ) / (7589709371890459321891436920250081450813272025638307821253084531250 : ℝ)) * sq6 w (E1) (((-6780824710605028786356160285601965559421081336123236633852126417 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ))) (((4637221673896924605792740763655714702432514608726420557161884575 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) +
  ((1455405806044576622944898801166725089844659587030066751370231757 : ℝ) / (2143603036708104180563419521946250856988566727396816076690241842000 : ℝ)) * sq6 w ((0 : ℂ)) ((-1 : ℂ)) (E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

private lemma deg7_W1_p3_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W1_p3 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W1_p3; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W1_p3_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((32382546713951830582387894873551986523076191821 : ℂ) / (14649178347211582845877462640384316136893516884000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-3442922580048869371645430935103940093459286946998675426 : ℂ) / (31354369282800813858362261383119209237781662731396224525 : ℂ)) * E1) (((-1903935637086905224408660437592221348260003943801749207 : ℂ) / (4479195611828687694051751626159887033968808961628032075 : ℂ))) (((-15062134705628655723000813127459353451455681226 : ℂ) / (32382546713951830582387894873551986523076191821 : ℂ)) * E1b) (E2b) ((0 : ℂ)) ((0 : ℂ))
    (((-3442922580048869371645430935103940093459286946998675426 : ℂ) / (31354369282800813858362261383119209237781662731396224525 : ℂ)) * E1b) (((-1903935637086905224408660437592221348260003943801749207 : ℂ) / (4479195611828687694051751626159887033968808961628032075 : ℂ))) (((-15062134705628655723000813127459353451455681226 : ℂ) / (32382546713951830582387894873551986523076191821 : ℂ)) * E1) (E2) ((0 : ℂ)) ((0 : ℂ)) +
  ((1071801518354052090281709760973125428494283363698408038345120921 : ℂ) / (7589709371890459321891436920250081450813272025638307821253084531250 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (E1) (((-6780824710605028786356160285601965559421081336123236633852126417 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ))) (((4637221673896924605792740763655714702432514608726420557161884575 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))
    (E1b) (((-6780824710605028786356160285601965559421081336123236633852126417 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ))) (((4637221673896924605792740763655714702432514608726420557161884575 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842 : ℂ)) * E1) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) +
  ((1455405806044576622944898801166725089844659587030066751370231757 : ℂ) / (2143603036708104180563419521946250856988566727396816076690241842000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    ((0 : ℂ)) ((-1 : ℂ)) (E1b) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))
    ((0 : ℂ)) ((-1 : ℂ)) (E1) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W1_p3_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W1_p3_alg E1 E1b E2 E2b E3 = ((-1721461290024434685822715467551970046729643473499337713 : ℂ) / (32833455212358163331545320534782499363053042249430643750 : ℂ)) * E1 ^ 3 * E1b * E2b + ((98909236603345978357936436799018422131736509872642233 : ℂ) / (3283345521235816333154532053478249936305304224943064375 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-3450610138383261690233357688984681749248429632756984479 : ℂ) / (65666910424716326663090641069564998726106084498861287500 : ℂ)) * E1 ^ 2 * E2b + ((-1721461290024434685822715467551970046729643473499337713 : ℂ) / (32833455212358163331545320534782499363053042249430643750 : ℂ)) * E1 * E1b ^ 3 * E2 + ((1721461290024434685822715467551970046729643473499337713 : ℂ) / (13133382084943265332618128213912999745221216899772257500 : ℂ)) * E1 * E1b * E2 * E2b + ((-284256825141444191975161799974909260880155431151380360607892873 : ℂ) / (42387947995662612795412677801487511460452305575060036821413125000 : ℂ)) * E1 * E1b + ((-1721461290024434685822715467551970046729643473499337713 : ℂ) / (118200438764489387993563153925216997706990952097950317500 : ℂ)) * E1 * E2 * E3 + ((-3450610138383261690233357688984681749248429632756984479 : ℂ) / (65666910424716326663090641069564998726106084498861287500 : ℂ)) * E1b ^ 2 * E2 + ((-1721461290024434685822715467551970046729643473499337713 : ℂ) / (118200438764489387993563153925216997706990952097950317500 : ℂ)) * E1b * E2b * E3 + ((32925972775776835913393698402914940723196387759503733803 : ℂ) / (472801755057957551974252615700867990827963808391801270000 : ℂ)) * E2 * E2b + ((115206913860733121280455616722325188243940759985848905066363011 : ℂ) / (7706899635575020508256850509361365720082237377283643058438750000 : ℂ)) := by
  unfold deg7_W1_p3_alg quadForm6
  ring

private lemma deg7_W1_p3_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W1_p3 w : ℝ) : ℂ) =
      deg7_W1_p3_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W1_p3 deg7_W1_p3_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W2_p0 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((257 : ℝ) / (2000 : ℝ)) * sq6 w (((-320079019 : ℂ) / (99535999770 : ℂ)) * E1 ^ 2) (((-256 : ℂ) / (257 : ℂ)) * E1) (((1595 : ℂ) / (257 : ℂ)) * E1 * E1b + ((-389303328641 : ℂ) / (99535999770 : ℂ))) (((-1841 : ℂ) / (257 : ℂ)) * E1 * E2b + ((1538 : ℂ) / (257 : ℂ)) * E1b) (((2464 : ℂ) / (257 : ℂ)) * E1b ^ 2 + ((-2642 : ℂ) / (257 : ℂ)) * E2b) (E1 * E2 + ((-496 : ℂ) / (257 : ℂ)) * E1b * E2b + ((387 : ℂ) / (257 : ℂ)) * E3) +
  ((2151 : ℝ) / (257000 : ℝ)) * sq6 w (((-39689798356 : ℂ) / (416540730555 : ℂ)) * E1 ^ 2) (((1276 : ℂ) / (2151 : ℂ)) * E1) (((-991 : ℂ) / (2151 : ℂ)) * E1 * E1b + ((-644289724573 : ℂ) / (833081461110 : ℂ))) (((635 : ℂ) / (2151 : ℂ)) * E1 * E2b + ((1064 : ℂ) / (2151 : ℂ)) * E1b) (((-967 : ℂ) / (717 : ℂ)) * E1b ^ 2 + ((730 : ℂ) / (717 : ℂ)) * E2b) (E1b * E2b + ((-1037 : ℂ) / (1434 : ℂ)) * E3) +
  ((4473 : ℝ) / (2000 : ℝ)) * sq6 w (((-4751 : ℂ) / (4473 : ℂ)) * E1 ^ 2 + ((4148 : ℂ) / (4473 : ℂ)) * E2) (((-2536 : ℂ) / (4473 : ℂ)) * E1 + E1b * E2) (((-4367 : ℂ) / (4473 : ℂ)) * E1 * E1b + ((2209 : ℂ) / (4473 : ℂ))) (((835 : ℂ) / (4473 : ℂ)) * E1b) (((-11 : ℂ) / (4473 : ℂ)) * E1b ^ 2) ((0 : ℂ))

private lemma deg7_W2_p0_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W2_p0 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W2_p0; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W2_p0_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((257 : ℂ) / (2000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-320079019 : ℂ) / (99535999770 : ℂ)) * E1 ^ 2) (((-256 : ℂ) / (257 : ℂ)) * E1) (((1595 : ℂ) / (257 : ℂ)) * E1 * E1b + ((-389303328641 : ℂ) / (99535999770 : ℂ))) (((-1841 : ℂ) / (257 : ℂ)) * E1 * E2b + ((1538 : ℂ) / (257 : ℂ)) * E1b) (((2464 : ℂ) / (257 : ℂ)) * E1b ^ 2 + ((-2642 : ℂ) / (257 : ℂ)) * E2b) (E1 * E2 + ((-496 : ℂ) / (257 : ℂ)) * E1b * E2b + ((387 : ℂ) / (257 : ℂ)) * E3)
    (((-320079019 : ℂ) / (99535999770 : ℂ)) * E1b ^ 2) (((-256 : ℂ) / (257 : ℂ)) * E1b) (((1595 : ℂ) / (257 : ℂ)) * E1b * E1 + ((-389303328641 : ℂ) / (99535999770 : ℂ))) (((-1841 : ℂ) / (257 : ℂ)) * E1b * E2 + ((1538 : ℂ) / (257 : ℂ)) * E1) (((2464 : ℂ) / (257 : ℂ)) * E1 ^ 2 + ((-2642 : ℂ) / (257 : ℂ)) * E2) (E1b * E2b + ((-496 : ℂ) / (257 : ℂ)) * E1 * E2 + ((387 : ℂ) / (257 : ℂ)) * E3) +
  ((2151 : ℂ) / (257000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-39689798356 : ℂ) / (416540730555 : ℂ)) * E1 ^ 2) (((1276 : ℂ) / (2151 : ℂ)) * E1) (((-991 : ℂ) / (2151 : ℂ)) * E1 * E1b + ((-644289724573 : ℂ) / (833081461110 : ℂ))) (((635 : ℂ) / (2151 : ℂ)) * E1 * E2b + ((1064 : ℂ) / (2151 : ℂ)) * E1b) (((-967 : ℂ) / (717 : ℂ)) * E1b ^ 2 + ((730 : ℂ) / (717 : ℂ)) * E2b) (E1b * E2b + ((-1037 : ℂ) / (1434 : ℂ)) * E3)
    (((-39689798356 : ℂ) / (416540730555 : ℂ)) * E1b ^ 2) (((1276 : ℂ) / (2151 : ℂ)) * E1b) (((-991 : ℂ) / (2151 : ℂ)) * E1b * E1 + ((-644289724573 : ℂ) / (833081461110 : ℂ))) (((635 : ℂ) / (2151 : ℂ)) * E1b * E2 + ((1064 : ℂ) / (2151 : ℂ)) * E1) (((-967 : ℂ) / (717 : ℂ)) * E1 ^ 2 + ((730 : ℂ) / (717 : ℂ)) * E2) (E1 * E2 + ((-1037 : ℂ) / (1434 : ℂ)) * E3) +
  ((4473 : ℂ) / (2000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-4751 : ℂ) / (4473 : ℂ)) * E1 ^ 2 + ((4148 : ℂ) / (4473 : ℂ)) * E2) (((-2536 : ℂ) / (4473 : ℂ)) * E1 + E1b * E2) (((-4367 : ℂ) / (4473 : ℂ)) * E1 * E1b + ((2209 : ℂ) / (4473 : ℂ))) (((835 : ℂ) / (4473 : ℂ)) * E1b) (((-11 : ℂ) / (4473 : ℂ)) * E1b ^ 2) ((0 : ℂ))
    (((-4751 : ℂ) / (4473 : ℂ)) * E1b ^ 2 + ((4148 : ℂ) / (4473 : ℂ)) * E2b) (((-2536 : ℂ) / (4473 : ℂ)) * E1b + E1 * E2b) (((-4367 : ℂ) / (4473 : ℂ)) * E1b * E1 + ((2209 : ℂ) / (4473 : ℂ))) (((835 : ℂ) / (4473 : ℂ)) * E1) (((-11 : ℂ) / (4473 : ℂ)) * E1 ^ 2) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W2_p0_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W2_p0_alg E1 E1b E2 E2b E3 = ((-2880711171 : ℂ) / (896526875 : ℂ)) * E1 ^ 6 * E1b ^ 2 * E2 + ((-75858727503 : ℂ) / (214269923125 : ℂ)) * E1 ^ 5 * E1b ^ 2 * E3 + ((1593 : ℂ) / (250 : ℂ)) * E1 ^ 5 * E1b * E2 + ((815837308756186 : ℂ) / (106492151793125 : ℂ)) * E1 ^ 4 * E1b ^ 4 + ((960237057 : ℂ) / (143444300 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2 ^ 2 + ((-60713402502350153 : ℂ) / (3833717464552500 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2b + ((4004129991393598 : ℂ) / (575057619682875 : ℂ)) * E1 ^ 4 * E1b * E3 + ((-211793959658246344 : ℂ) / (2875288098414375 : ℂ)) * E1 ^ 4 * E2 + ((407918654378093 : ℂ) / (306697397164200 : ℂ)) * E1 ^ 4 * E2b ^ 2 + ((-10522231862109977 : ℂ) / (1643021770522500 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-77139043579 : ℂ) / (102849563100 : ℂ)) * E1 ^ 3 * E1b ^ 2 * E2 * E3 + ((28017 : ℂ) / (1000 : ℂ)) * E1 ^ 3 * E1b * E2 ^ 2 + ((1575738539890764611 : ℂ) / (6900691436194500 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-29028180761766008909 : ℂ) / (138013828723890000 : ℂ)) * E1 ^ 3 * E3 + ((-2880711171 : ℂ) / (896526875 : ℂ)) * E1 ^ 2 * E1b ^ 6 * E2b + ((-75858727503 : ℂ) / (214269923125 : ℂ)) * E1 ^ 2 * E1b ^ 5 * E3 + ((-60713402502350153 : ℂ) / (3833717464552500 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2 + ((960237057 : ℂ) / (143444300 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2b ^ 2 + ((-77139043579 : ℂ) / (102849563100 : ℂ)) * E1 ^ 2 * E1b ^ 3 * E2b * E3 + ((-320079019 : ℂ) / (114755440 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 ^ 3 + ((-9068373128321657 : ℂ) / (76674349291050 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 * E2b + ((-320079019 : ℂ) / (114755440 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2b ^ 3 + ((-25286242501 : ℂ) / (77137172325 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E3 ^ 2 + ((-1619014522695109571143058467 : ℂ) / (7636100291338484954700000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((1738207140927703307 : ℂ) / (27602765744778000 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((77139043579 : ℂ) / (246838951440 : ℂ)) * E1 ^ 2 * E1b * E2b ^ 2 * E3 + ((1909338377782009 : ℂ) / (21649228035120 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((18181337083150489 : ℂ) / (306697397164200 : ℂ)) * E1 ^ 2 * E2 * E2b ^ 2 + ((25286242501 : ℂ) / (370258427160 : ℂ)) * E1 ^ 2 * E2b * E3 ^ 2 + ((590058416751892935063653809 : ℂ) / (2138108081574775787316000 : ℂ)) * E1 ^ 2 * E2b + ((1593 : ℂ) / (250 : ℂ)) * E1 * E1b ^ 5 * E2b + ((4004129991393598 : ℂ) / (575057619682875 : ℂ)) * E1 * E1b ^ 4 * E3 + ((1575738539890764611 : ℂ) / (6900691436194500 : ℂ)) * E1 * E1b ^ 3 * E2 + ((28017 : ℂ) / (1000 : ℂ)) * E1 * E1b ^ 3 * E2b ^ 2 + ((77139043579 : ℂ) / (246838951440 : ℂ)) * E1 * E1b ^ 2 * E2 ^ 2 * E3 + ((1738207140927703307 : ℂ) / (27602765744778000 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((-5997 : ℂ) / (200 : ℂ)) * E1 * E1b * E2 ^ 3 + ((-68795015897 : ℂ) / (118783000 : ℂ)) * E1 * E1b * E2 * E2b + ((-5997 : ℂ) / (200 : ℂ)) * E1 * E1b * E2b ^ 3 + ((-263144 : ℂ) / (5975 : ℂ)) * E1 * E1b * E3 ^ 2 + ((-1806445613591230823 : ℂ) / (34503457180972500 : ℂ)) * E1 * E1b + ((227920329985993991 : ℂ) / (766743492910500 : ℂ)) * E1 * E2 * E3 + ((-1116479 : ℂ) / (23900 : ℂ)) * E1 * E2b ^ 2 * E3 + ((407918654378093 : ℂ) / (306697397164200 : ℂ)) * E1b ^ 4 * E2 ^ 2 + ((-211793959658246344 : ℂ) / (2875288098414375 : ℂ)) * E1b ^ 4 * E2b + ((-29028180761766008909 : ℂ) / (138013828723890000 : ℂ)) * E1b ^ 3 * E3 + ((18181337083150489 : ℂ) / (306697397164200 : ℂ)) * E1b ^ 2 * E2 ^ 2 * E2b + ((25286242501 : ℂ) / (370258427160 : ℂ)) * E1b ^ 2 * E2 * E3 ^ 2 + ((590058416751892935063653809 : ℂ) / (2138108081574775787316000 : ℂ)) * E1b ^ 2 * E2 + ((1909338377782009 : ℂ) / (21649228035120 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-1116479 : ℂ) / (23900 : ℂ)) * E1b * E2 ^ 2 * E3 + ((227920329985993991 : ℂ) / (766743492910500 : ℂ)) * E1b * E2b * E3 + ((-639434939906019017 : ℂ) / (2300230478731500 : ℂ)) * E2 * E2b + ((-1638048822488267 : ℂ) / (18512921358000 : ℂ)) * E3 ^ 2 + ((806977646355818392895816069 : ℂ) / (53452702039369394682900000 : ℂ)) := by
  unfold deg7_W2_p0_alg quadForm6
  ring

private lemma deg7_W2_p0_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W2_p0 w : ℝ) : ℂ) =
      deg7_W2_p0_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W2_p0 deg7_W2_p0_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W2_p1 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((403 : ℝ) / (8604 : ℝ)) * sq6 w (((4624215345733 : ℂ) / (78040871415000 : ℂ)) * E1 ^ 2) (((499 : ℂ) / (201500 : ℂ)) * E1) (((-80729 : ℂ) / (100750 : ℂ)) * E1 * E1b + ((43601170192637 : ℂ) / (78040871415000 : ℂ))) (E1 * E2b + ((-8033 : ℂ) / (7750 : ℂ)) * E1b) (((-218667 : ℂ) / (201500 : ℂ)) * E1b ^ 2 + ((66252 : ℂ) / (50375 : ℂ)) * E2b) (((-2541 : ℂ) / (201500 : ℂ)) * E3) +
  ((498219 : ℝ) / (403000000 : ℝ)) * sq6 w (((12568881815603 : ℂ) / (192960024394590 : ℂ)) * E1 ^ 2) (((-64891 : ℂ) / (498219 : ℂ)) * E1) (((134422 : ℂ) / (498219 : ℂ)) * E1 * E1b + ((-161912773330433 : ℂ) / (192960024394590 : ℂ))) (((-244478 : ℂ) / (498219 : ℂ)) * E1b) (((67901 : ℂ) / (166073 : ℂ)) * E1b ^ 2 + ((-2772 : ℂ) / (9769 : ℂ)) * E2b) (E3) +
  ((12620942771706314289357667 : ℝ) / (7819467593731947573814800000 : ℝ)) * sq6 w (E1 ^ 2 + ((-4687659815021734276589400 : ℂ) / (12620942771706314289357667 : ℂ)) * E2) (((2017614478308214717959390 : ℂ) / (12620942771706314289357667 : ℂ)) * E1) (((5420593545568091109954900 : ℂ) / (12620942771706314289357667 : ℂ)) * E1 * E1b + ((-12959311458912772092186787 : ℂ) / (12620942771706314289357667 : ℂ))) (((-2099488480745140294719300 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b) (((181862085406240316966670 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b ^ 2 + ((-494553126309213770743140 : ℂ) / (12620942771706314289357667 : ℂ)) * E2b) ((0 : ℂ))

private lemma deg7_W2_p1_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W2_p1 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W2_p1; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W2_p1_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((403 : ℂ) / (8604 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((4624215345733 : ℂ) / (78040871415000 : ℂ)) * E1 ^ 2) (((499 : ℂ) / (201500 : ℂ)) * E1) (((-80729 : ℂ) / (100750 : ℂ)) * E1 * E1b + ((43601170192637 : ℂ) / (78040871415000 : ℂ))) (E1 * E2b + ((-8033 : ℂ) / (7750 : ℂ)) * E1b) (((-218667 : ℂ) / (201500 : ℂ)) * E1b ^ 2 + ((66252 : ℂ) / (50375 : ℂ)) * E2b) (((-2541 : ℂ) / (201500 : ℂ)) * E3)
    (((4624215345733 : ℂ) / (78040871415000 : ℂ)) * E1b ^ 2) (((499 : ℂ) / (201500 : ℂ)) * E1b) (((-80729 : ℂ) / (100750 : ℂ)) * E1b * E1 + ((43601170192637 : ℂ) / (78040871415000 : ℂ))) (E1b * E2 + ((-8033 : ℂ) / (7750 : ℂ)) * E1) (((-218667 : ℂ) / (201500 : ℂ)) * E1 ^ 2 + ((66252 : ℂ) / (50375 : ℂ)) * E2) (((-2541 : ℂ) / (201500 : ℂ)) * E3) +
  ((498219 : ℂ) / (403000000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((12568881815603 : ℂ) / (192960024394590 : ℂ)) * E1 ^ 2) (((-64891 : ℂ) / (498219 : ℂ)) * E1) (((134422 : ℂ) / (498219 : ℂ)) * E1 * E1b + ((-161912773330433 : ℂ) / (192960024394590 : ℂ))) (((-244478 : ℂ) / (498219 : ℂ)) * E1b) (((67901 : ℂ) / (166073 : ℂ)) * E1b ^ 2 + ((-2772 : ℂ) / (9769 : ℂ)) * E2b) (E3)
    (((12568881815603 : ℂ) / (192960024394590 : ℂ)) * E1b ^ 2) (((-64891 : ℂ) / (498219 : ℂ)) * E1b) (((134422 : ℂ) / (498219 : ℂ)) * E1b * E1 + ((-161912773330433 : ℂ) / (192960024394590 : ℂ))) (((-244478 : ℂ) / (498219 : ℂ)) * E1) (((67901 : ℂ) / (166073 : ℂ)) * E1 ^ 2 + ((-2772 : ℂ) / (9769 : ℂ)) * E2) (E3) +
  ((12620942771706314289357667 : ℂ) / (7819467593731947573814800000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (E1 ^ 2 + ((-4687659815021734276589400 : ℂ) / (12620942771706314289357667 : ℂ)) * E2) (((2017614478308214717959390 : ℂ) / (12620942771706314289357667 : ℂ)) * E1) (((5420593545568091109954900 : ℂ) / (12620942771706314289357667 : ℂ)) * E1 * E1b + ((-12959311458912772092186787 : ℂ) / (12620942771706314289357667 : ℂ))) (((-2099488480745140294719300 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b) (((181862085406240316966670 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b ^ 2 + ((-494553126309213770743140 : ℂ) / (12620942771706314289357667 : ℂ)) * E2b) ((0 : ℂ))
    (E1b ^ 2 + ((-4687659815021734276589400 : ℂ) / (12620942771706314289357667 : ℂ)) * E2b) (((2017614478308214717959390 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b) (((5420593545568091109954900 : ℂ) / (12620942771706314289357667 : ℂ)) * E1b * E1 + ((-12959311458912772092186787 : ℂ) / (12620942771706314289357667 : ℂ))) (((-2099488480745140294719300 : ℂ) / (12620942771706314289357667 : ℂ)) * E1) (((181862085406240316966670 : ℂ) / (12620942771706314289357667 : ℂ)) * E1 ^ 2 + ((-494553126309213770743140 : ℂ) / (12620942771706314289357667 : ℂ)) * E2) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W2_p1_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W2_p1_alg E1 E1b E2 E2b E3 = ((75858727503 : ℂ) / (214269923125 : ℂ)) * E1 ^ 5 * E1b ^ 2 * E3 + ((-815837308756186 : ℂ) / (106492151793125 : ℂ)) * E1 ^ 4 * E1b ^ 4 + ((560851580934591170477471112096967479394991 : ℂ) / (48385128723008133051550975965066599017500 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2b + ((-334685048872129 : ℂ) / (230023047873150 : ℂ)) * E1 ^ 4 * E1b * E3 + ((407918654378093 : ℂ) / (2300230478731500 : ℂ)) * E1 ^ 4 * E2 + ((-5030474135925808782701303336227025183687 : ℂ) / (3870810297840650644124078077205327921400 : ℂ)) * E1 ^ 4 * E2b ^ 2 + ((984860733359558838714987783895373819221 : ℂ) / (715051163394208862830802600468964517500 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-25286242501 : ℂ) / (34283187700 : ℂ)) * E1 ^ 3 * E1b ^ 2 * E2 * E3 + ((-879556880846907289713350156907109187467877 : ℂ) / (348372926805658557971167026948479512926000 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-852235972492681841730389025055315366169167 : ℂ) / (1741864634028292789855835134742397564630000 : ℂ)) * E1 ^ 3 * E3 + ((75858727503 : ℂ) / (214269923125 : ℂ)) * E1 ^ 2 * E1b ^ 5 * E3 + ((560851580934591170477471112096967479394991 : ℂ) / (48385128723008133051550975965066599017500 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2 + ((-25286242501 : ℂ) / (34283187700 : ℂ)) * E1 ^ 2 * E1b ^ 3 * E2b * E3 + ((-326268037602884986166519724100676213203919 : ℂ) / (19354051489203253220620390386026639607000 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 * E2b + ((25286242501 : ℂ) / (77137172325 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E3 ^ 2 + ((-45724608172601966468101445228326499992325673004751 : ℂ) / (96374784775992932353853843415718289606592684900000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((136873068900541282347662880321208636816481 : ℂ) / (69674585361131711594233405389695902585200 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((25286242501 : ℂ) / (82279650480 : ℂ)) * E1 ^ 2 * E1b * E2b ^ 2 * E3 + ((-6192961351111280258746558679440693095899 : ℂ) / (29031077233804879830930585579039959410500 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((5996554923625363023917895013441857753659 : ℂ) / (3870810297840650644124078077205327921400 : ℂ)) * E1 ^ 2 * E2 * E2b ^ 2 + ((-25286242501 : ℂ) / (370258427160 : ℂ)) * E1 ^ 2 * E2b * E3 ^ 2 + ((6610203521761358555263269394784601444702314766103 : ℂ) / (5396987947455604211815815231280224217969190354400 : ℂ)) * E1 ^ 2 * E2b + ((-334685048872129 : ℂ) / (230023047873150 : ℂ)) * E1 * E1b ^ 4 * E3 + ((-879556880846907289713350156907109187467877 : ℂ) / (348372926805658557971167026948479512926000 : ℂ)) * E1 * E1b ^ 3 * E2 + ((25286242501 : ℂ) / (82279650480 : ℂ)) * E1 * E1b ^ 2 * E2 ^ 2 * E3 + ((136873068900541282347662880321208636816481 : ℂ) / (69674585361131711594233405389695902585200 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((164160825218128822939003107505606063 : ℂ) / (42725873189670347211633995138938500 : ℂ)) * E1 * E1b * E2 * E2b + ((-707 : ℂ) / (11950 : ℂ)) * E1 * E1b * E3 ^ 2 + ((-30048738610225399355106946623985560024556 : ℂ) / (108866539626768299365989695921399847789375 : ℂ)) * E1 * E1b + ((502267688527089618950547964118596688363 : ℂ) / (1290270099280216881374692692401775973800 : ℂ)) * E1 * E2 * E3 + ((-3327234362574000069822438217 : ℂ) / (75410133060945227878912060325 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-5030474135925808782701303336227025183687 : ℂ) / (3870810297840650644124078077205327921400 : ℂ)) * E1b ^ 4 * E2 ^ 2 + ((407918654378093 : ℂ) / (2300230478731500 : ℂ)) * E1b ^ 4 * E2b + ((-852235972492681841730389025055315366169167 : ℂ) / (1741864634028292789855835134742397564630000 : ℂ)) * E1b ^ 3 * E3 + ((5996554923625363023917895013441857753659 : ℂ) / (3870810297840650644124078077205327921400 : ℂ)) * E1b ^ 2 * E2 ^ 2 * E2b + ((-25286242501 : ℂ) / (370258427160 : ℂ)) * E1b ^ 2 * E2 * E3 ^ 2 + ((6610203521761358555263269394784601444702314766103 : ℂ) / (5396987947455604211815815231280224217969190354400 : ℂ)) * E1b ^ 2 * E2 + ((-6192961351111280258746558679440693095899 : ℂ) / (29031077233804879830930585579039959410500 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-3327234362574000069822438217 : ℂ) / (75410133060945227878912060325 : ℂ)) * E1b * E2 ^ 2 * E3 + ((502267688527089618950547964118596688363 : ℂ) / (1290270099280216881374692692401775973800 : ℂ)) * E1b * E2b * E3 + ((-88943273521003133886501 : ℂ) / (63104713858531571446788335 : ℂ)) * E2 ^ 3 + ((266829820563009401659503 : ℂ) / (12620942771706314289357667 : ℂ)) * E2 ^ 2 * E2b ^ 2 + ((-11869540308330893070254611712614168091173 : ℂ) / (7257769308451219957732646394759989852625 : ℂ)) * E2 * E2b + ((-88943273521003133886501 : ℂ) / (63104713858531571446788335 : ℂ)) * E2b ^ 3 + ((-2899500842137 : ℂ) / (18512921358000 : ℂ)) * E3 ^ 2 + ((69590822500803973571594512947276988033299355111657 : ℂ) / (674623493431950526476976903910028027246148794300000 : ℂ)) := by
  unfold deg7_W2_p1_alg quadForm6
  ring

private lemma deg7_W2_p1_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W2_p1 w : ℝ) : ℂ) =
      deg7_W2_p1_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W2_p1 deg7_W2_p1_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W2_p2 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((2743038742788507375539460217 : ℝ) / (1079090606980889871740080528500 : ℝ)) * sq6 w (((-137451877095208790397115915 : ℂ) / (391862677541215339362780031 : ℂ)) * E2) (((79740727229165186026069885 : ℂ) / (783725355082430678725560062 : ℂ)) * E1) (E1 * E1b + ((-3268854604283900109480870208 : ℂ) / (2743038742788507375539460217 : ℂ))) (((1734393682868372494742056331 : ℂ) / (5486077485577014751078920434 : ℂ)) * E1b) (((4251610558244138275778607859 : ℂ) / (10972154971154029502157840868 : ℂ)) * E1b ^ 2 + ((-2884852100541778802742813327 : ℂ) / (10972154971154029502157840868 : ℂ)) * E2b) ((0 : ℂ)) +
  ((11650331126028696846675929367 : ℝ) / (4388861988461611800863136347200 : ℝ)) * sq6 w (((-1248681906677374949696402581509772036 : ℂ) / (11280421753704437843814543100566617175 : ℂ)) * E2) (((-562309619375632566099240166 : ℂ) / (11650331126028696846675929367 : ℂ)) * E1) (((-4972854853577900197608571443679664264 : ℂ) / (11280421753704437843814543100566617175 : ℂ))) (((3955103791303365090129958138 : ℂ) / (19417218543381161411126548945 : ℂ)) * E1b) (E1b ^ 2 + ((-35177647024031639960949886759 : ℂ) / (58251655630143484233379646835 : ℂ)) * E2b) ((0 : ℂ)) +
  ((7099915668400165223771639116831267408648047953 : ℝ) / (4368902945845244832178613455177641610896801750000 : ℝ)) * sq6 w (E2) (((-2001776526151069839414509700117201309138344925 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1) (((-3531577038772891167924884610090368883995696078 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ))) (((335544652900072610687333284141183829942380290 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1b) (((-1902106756376276827119578090764881045456387240 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E2b) ((0 : ℂ))

private lemma deg7_W2_p2_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W2_p2 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W2_p2; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W2_p2_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((2743038742788507375539460217 : ℂ) / (1079090606980889871740080528500 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-137451877095208790397115915 : ℂ) / (391862677541215339362780031 : ℂ)) * E2) (((79740727229165186026069885 : ℂ) / (783725355082430678725560062 : ℂ)) * E1) (E1 * E1b + ((-3268854604283900109480870208 : ℂ) / (2743038742788507375539460217 : ℂ))) (((1734393682868372494742056331 : ℂ) / (5486077485577014751078920434 : ℂ)) * E1b) (((4251610558244138275778607859 : ℂ) / (10972154971154029502157840868 : ℂ)) * E1b ^ 2 + ((-2884852100541778802742813327 : ℂ) / (10972154971154029502157840868 : ℂ)) * E2b) ((0 : ℂ))
    (((-137451877095208790397115915 : ℂ) / (391862677541215339362780031 : ℂ)) * E2b) (((79740727229165186026069885 : ℂ) / (783725355082430678725560062 : ℂ)) * E1b) (E1b * E1 + ((-3268854604283900109480870208 : ℂ) / (2743038742788507375539460217 : ℂ))) (((1734393682868372494742056331 : ℂ) / (5486077485577014751078920434 : ℂ)) * E1) (((4251610558244138275778607859 : ℂ) / (10972154971154029502157840868 : ℂ)) * E1 ^ 2 + ((-2884852100541778802742813327 : ℂ) / (10972154971154029502157840868 : ℂ)) * E2) ((0 : ℂ)) +
  ((11650331126028696846675929367 : ℂ) / (4388861988461611800863136347200 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (((-1248681906677374949696402581509772036 : ℂ) / (11280421753704437843814543100566617175 : ℂ)) * E2) (((-562309619375632566099240166 : ℂ) / (11650331126028696846675929367 : ℂ)) * E1) (((-4972854853577900197608571443679664264 : ℂ) / (11280421753704437843814543100566617175 : ℂ))) (((3955103791303365090129958138 : ℂ) / (19417218543381161411126548945 : ℂ)) * E1b) (E1b ^ 2 + ((-35177647024031639960949886759 : ℂ) / (58251655630143484233379646835 : ℂ)) * E2b) ((0 : ℂ))
    (((-1248681906677374949696402581509772036 : ℂ) / (11280421753704437843814543100566617175 : ℂ)) * E2b) (((-562309619375632566099240166 : ℂ) / (11650331126028696846675929367 : ℂ)) * E1b) (((-4972854853577900197608571443679664264 : ℂ) / (11280421753704437843814543100566617175 : ℂ))) (((3955103791303365090129958138 : ℂ) / (19417218543381161411126548945 : ℂ)) * E1) (E1 ^ 2 + ((-35177647024031639960949886759 : ℂ) / (58251655630143484233379646835 : ℂ)) * E2) ((0 : ℂ)) +
  ((7099915668400165223771639116831267408648047953 : ℂ) / (4368902945845244832178613455177641610896801750000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    (E2) (((-2001776526151069839414509700117201309138344925 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1) (((-3531577038772891167924884610090368883995696078 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ))) (((335544652900072610687333284141183829942380290 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1b) (((-1902106756376276827119578090764881045456387240 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E2b) ((0 : ℂ))
    (E2b) (((-2001776526151069839414509700117201309138344925 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1b) (((-3531577038772891167924884610090368883995696078 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ))) (((335544652900072610687333284141183829942380290 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E1) (((-1902106756376276827119578090764881045456387240 : ℂ) / (7099915668400165223771639116831267408648047953 : ℂ)) * E2) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W2_p2_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W2_p2_alg E1 E1b E2 E2b E3 = ((-9375516185655304508585049503346252 : ℂ) / (11315014382671700367605674952800625 : ℂ)) * E1 ^ 4 * E1b ^ 2 * E2b + ((-9605873540268338459742108 : ℂ) / (315523569292657857233941675 : ℂ)) * E1 ^ 4 * E2b ^ 2 + ((121689154896179510254724621 : ℂ) / (2067223385020861823256859250 : ℂ)) * E1 ^ 3 * E1b ^ 3 + ((-272912648510609327383555297602656366157055661683210717895438748835851804821 : ℂ) / (2553817436042354903720763281031277134269827654816958396045685620849861053500 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-253552654826292097681261 : ℂ) / (151451313260475771472292004 : ℂ)) * E1 ^ 3 * E3 + ((-9375516185655304508585049503346252 : ℂ) / (11315014382671700367605674952800625 : ℂ)) * E1 ^ 2 * E1b ^ 4 * E2 + ((6250344123770203005723366335564168 : ℂ) / (2263002876534340073521134990560125 : ℂ)) * E1 ^ 2 * E1b ^ 2 * E2 * E2b + ((-211853841074955744235849425175269404911825470333931211916429398499101745226519337 : ℂ) / (1928055549688896681662064654280183298059691784557159080262611273173019599560895000 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-6250344123770203005723366335564168 : ℂ) / (20367025888809060661690214915041125 : ℂ)) * E1 ^ 2 * E1b * E2 * E3 + ((781293015471275375715420791945521 : ℂ) / (20367025888809060661690214915041125 : ℂ)) * E1 ^ 2 * E2 ^ 2 + ((-643502234884044013463342305687081 : ℂ) / (2715603451841208088225361988672150 : ℂ)) * E1 ^ 2 * E2 * E2b ^ 2 + ((368146331608314097821062218692172142332145121568868025897464436279187932363115801 : ℂ) / (2892083324533345022493096981420274947089537676835738620393916909759529399341342500 : ℂ)) * E1 ^ 2 * E2b + ((-272912648510609327383555297602656366157055661683210717895438748835851804821 : ℂ) / (2553817436042354903720763281031277134269827654816958396045685620849861053500 : ℂ)) * E1 * E1b ^ 3 * E2 + ((-6250344123770203005723366335564168 : ℂ) / (20367025888809060661690214915041125 : ℂ)) * E1 * E1b ^ 2 * E2b * E3 + ((1688798060949806545184526624218951616978796445185487492614244295602210467 : ℂ) / (10215269744169419614883053124125108537079310619267833584182742483399444214 : ℂ)) * E1 * E1b * E2 * E2b + ((-82183674256155753356287095780599183335236712001358634349808688039165782167 : ℂ) / (1702544957361569935813842187354184756179885103211305597363790413899907369000 : ℂ)) * E1 * E1b + ((-214225659732962550453289130520662176898072893701451781683714898942349929 : ℂ) / (26882288800445841091797508221381864571261343734915351537323006535261695300 : ℂ)) * E1 * E2 * E3 + ((-711546188168025071092008 : ℂ) / (63104713858531571446788335 : ℂ)) * E1 * E2b ^ 2 * E3 + ((-9605873540268338459742108 : ℂ) / (315523569292657857233941675 : ℂ)) * E1b ^ 4 * E2 ^ 2 + ((-253552654826292097681261 : ℂ) / (151451313260475771472292004 : ℂ)) * E1b ^ 3 * E3 + ((-643502234884044013463342305687081 : ℂ) / (2715603451841208088225361988672150 : ℂ)) * E1b ^ 2 * E2 ^ 2 * E2b + ((368146331608314097821062218692172142332145121568868025897464436279187932363115801 : ℂ) / (2892083324533345022493096981420274947089537676835738620393916909759529399341342500 : ℂ)) * E1b ^ 2 * E2 + ((781293015471275375715420791945521 : ℂ) / (20367025888809060661690214915041125 : ℂ)) * E1b ^ 2 * E2b ^ 2 + ((-711546188168025071092008 : ℂ) / (63104713858531571446788335 : ℂ)) * E1b * E2 ^ 2 * E3 + ((-214225659732962550453289130520662176898072893701451781683714898942349929 : ℂ) / (26882288800445841091797508221381864571261343734915351537323006535261695300 : ℂ)) * E1b * E2b * E3 + ((88943273521003133886501 : ℂ) / (63104713858531571446788335 : ℂ)) * E2 ^ 3 + ((-266829820563009401659503 : ℂ) / (12620942771706314289357667 : ℂ)) * E2 ^ 2 * E2b ^ 2 + ((-61788345510399453924640524144138909370208871363868990890892861621902293533218611 : ℂ) / (578416664906669004498619396284054989417907535367147724078783381951905879868268500 : ℂ)) * E2 * E2b + ((88943273521003133886501 : ℂ) / (63104713858531571446788335 : ℂ)) * E2b ^ 3 + ((39285270561776574848780847282332136561526969958538300517126797970709381008579769 : ℂ) / (1446041662266672511246548490710137473544768838417869310196958454879764699670671250 : ℂ)) := by
  unfold deg7_W2_p2_alg quadForm6
  ring

private lemma deg7_W2_p2_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W2_p2 w : ℝ) : ℂ) =
      deg7_W2_p2_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W2_p2 deg7_W2_p2_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

noncomputable def deg7_W2_p3 (w : Fin 6 → ℂ) : ℝ :=
  let E1 := elemSym 6 w 1 / 6
  let E1b := starRingEnd ℂ E1
  let E2 := elemSym 6 w 2 / 15
  let E2b := starRingEnd ℂ E2
  let E3 := elemSym 6 w 3 / 20
  ((12207970523666698387660024549851540871589105391 : ℝ) / (14199831336800330447543278233662534817296095906000 : ℝ)) * sq6 w ((0 : ℂ)) (((3760484809412968112531974392080333907096572692 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ)) * E1) (((-8170387709893093263689303569149015281968003987 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ))) (((-2599355874395524412167565124260953165572558032 : ℂ) / (4069323507888899462553341516617180290529701797 : ℂ)) * E1b) (E2b) ((0 : ℂ)) +
  ((20635006602092134384416531312703583533250598301 : ℝ) / (24415941047333396775320049099703081743178210782000 : ℝ)) * sq6 w ((0 : ℂ)) (E1) (((-20043980904975778122775390136846726554509853906 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ))) (((-591025697116356261641141175856856978740744395 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ)) +
  ((33023614506766335997076294257017725688294590797 : ℝ) / (20635006602092134384416531312703583533250598301000 : ℝ)) * sq6 w ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) (E1b) ((0 : ℂ)) ((0 : ℂ))

private lemma deg7_W2_p3_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7_W2_p3 w := by
  have hsq : ∀ a0 a1 a2 a3 a4 a5, 0 ≤ sq6 w a0 a1 a2 a3 a4 a5 := fun _ _ _ _ _ _ => sq6_nonneg w _ _ _ _ _ _
  unfold deg7_W2_p3; dsimp only
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (hsq _ _ _ _ _ _))

private noncomputable def deg7_W2_p3_alg (E1 E1b E2 E2b E3 : ℂ) : ℂ :=
  ((12207970523666698387660024549851540871589105391 : ℂ) / (14199831336800330447543278233662534817296095906000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    ((0 : ℂ)) (((3760484809412968112531974392080333907096572692 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ)) * E1) (((-8170387709893093263689303569149015281968003987 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ))) (((-2599355874395524412167565124260953165572558032 : ℂ) / (4069323507888899462553341516617180290529701797 : ℂ)) * E1b) (E2b) ((0 : ℂ))
    ((0 : ℂ)) (((3760484809412968112531974392080333907096572692 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ)) * E1b) (((-8170387709893093263689303569149015281968003987 : ℂ) / (12207970523666698387660024549851540871589105391 : ℂ))) (((-2599355874395524412167565124260953165572558032 : ℂ) / (4069323507888899462553341516617180290529701797 : ℂ)) * E1) (E2) ((0 : ℂ)) +
  ((20635006602092134384416531312703583533250598301 : ℂ) / (24415941047333396775320049099703081743178210782000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    ((0 : ℂ)) (E1) (((-20043980904975778122775390136846726554509853906 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ))) (((-591025697116356261641141175856856978740744395 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ)) * E1b) ((0 : ℂ)) ((0 : ℂ))
    ((0 : ℂ)) (E1b) (((-20043980904975778122775390136846726554509853906 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ))) (((-591025697116356261641141175856856978740744395 : ℂ) / (20635006602092134384416531312703583533250598301 : ℂ)) * E1) ((0 : ℂ)) ((0 : ℂ)) +
  ((33023614506766335997076294257017725688294590797 : ℂ) / (20635006602092134384416531312703583533250598301000 : ℂ)) * quadForm6 E1 E1b E2 E2b E3
    ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) (E1b) ((0 : ℂ)) ((0 : ℂ))
    ((0 : ℂ)) ((0 : ℂ)) ((-1 : ℂ)) (E1) ((0 : ℂ)) ((0 : ℂ))

set_option maxHeartbeats 1200000 in
private lemma deg7_W2_p3_alg_eq (E1 E1b E2 E2b E3 : ℂ) :
    deg7_W2_p3_alg E1 E1b E2 E2b E3 = ((50766544927075069519181654293084507745803731342 : ℂ) / (887489458550020652971454889603908426081005994125 : ℂ)) * E1 ^ 3 * E1b * E2b + ((-24712275184438539816866207840880269795311299933 : ℂ) / (1774978917100041305942909779207816852162011988250 : ℂ)) * E1 ^ 2 * E1b ^ 2 + ((-129274056340237832094471870628230403906724927499 : ℂ) / (7099915668400165223771639116831267408648047953000 : ℂ)) * E1 ^ 2 * E2b + ((50766544927075069519181654293084507745803731342 : ℂ) / (887489458550020652971454889603908426081005994125 : ℂ)) * E1 * E1b ^ 3 * E2 + ((-25383272463537534759590827146542253872901865671 : ℂ) / (177497891710004130594290977920781685216201198825 : ℂ)) * E1 * E1b * E2 * E2b + ((-16362633764508756069174644437186787091391369773 : ℂ) / (1774978917100041305942909779207816852162011988250 : ℂ)) * E1 * E1b + ((2820363607059726084398980794060250430322429519 : ℂ) / (177497891710004130594290977920781685216201198825 : ℂ)) * E1 * E2 * E3 + ((-129274056340237832094471870628230403906724927499 : ℂ) / (7099915668400165223771639116831267408648047953000 : ℂ)) * E1b ^ 2 * E2 + ((2820363607059726084398980794060250430322429519 : ℂ) / (177497891710004130594290977920781685216201198825 : ℂ)) * E1b * E2b * E3 + ((281735542867792893073659180724025081073807435783 : ℂ) / (7099915668400165223771639116831267408648047953000 : ℂ)) * E2 * E2b + ((118549296751994145984256123292221950843873661887 : ℂ) / (7099915668400165223771639116831267408648047953000 : ℂ)) := by
  unfold deg7_W2_p3_alg quadForm6
  ring

private lemma deg7_W2_p3_cast (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    ((deg7_W2_p3 w : ℝ) : ℂ) =
      deg7_W2_p3_alg (elemSym 6 w 1 / 6) (starRingEnd ℂ (elemSym 6 w 1 / 6))
        (elemSym 6 w 2 / 15) (starRingEnd ℂ (elemSym 6 w 2 / 15)) (elemSym 6 w 3 / 20) := by
  obtain ⟨_, _, _, h3⟩ := elemSym6_conj_duality w hunit hprod
  have hE3c : starRingEnd ℂ (elemSym 6 w 3 / 20) = elemSym 6 w 3 / 20 := by rw [map_div₀, map_ofNat, ← h3]
  unfold deg7_W2_p3 deg7_W2_p3_alg; dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq6_cast_eq w hunit hprod]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    starRingEnd_self_apply, hE3c]

/-- The 35-square nonnegative residual part of the degree-7 unit-circle SOS certificate. -/
noncomputable def deg7UnitSosRest (w : Fin 6 → ℂ) : ℝ :=
  deg7_W0_p0 w + deg7_W0_p1 w + deg7_W0_p2 w + deg7_W0_p3_rest w + deg7_W1_p0 w + deg7_W1_p1 w + deg7_W1_p2 w + deg7_W1_p3 w + deg7_W2_p0 w + deg7_W2_p1 w + deg7_W2_p2 w + deg7_W2_p3 w

lemma deg7UnitSosRest_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7UnitSosRest w := by
  unfold deg7UnitSosRest
  have h0 := deg7_W0_p0_nonneg w
  have h1 := deg7_W0_p1_nonneg w
  have h2 := deg7_W0_p2_nonneg w
  have h3 := deg7_W0_p3_rest_nonneg w
  have h4 := deg7_W1_p0_nonneg w
  have h5 := deg7_W1_p1_nonneg w
  have h6 := deg7_W1_p2_nonneg w
  have h7 := deg7_W1_p3_nonneg w
  have h8 := deg7_W2_p0_nonneg w
  have h9 := deg7_W2_p1_nonneg w
  have h10 := deg7_W2_p2_nonneg w
  have h11 := deg7_W2_p3_nonneg w
  linarith

set_option maxHeartbeats 1200000 in
private lemma deg7_unit_poly_eq_sos_alg (E1 E1b E2 E2b E3 : ℂ) :
    (-4536 : ℂ) * E1 ^ 6 + (14616 : ℂ) * E1 ^ 4 * E2 + (-4200 : ℂ) * E1 ^ 3 * E3 + (-12915 : ℂ) * E1 ^ 2 * E2 ^ 2 + (714 : ℂ) * E1 ^ 2 * E2b + (-14 : ℂ) * E1 * E1b + (5740 : ℂ) * E1 * E2 * E3 + (-4536 : ℂ) * E1b ^ 6 + (14616 : ℂ) * E1b ^ 4 * E2b + (-4200 : ℂ) * E1b ^ 3 * E3 + (714 : ℂ) * E1b ^ 2 * E2 + (-12915 : ℂ) * E1b ^ 2 * E2b ^ 2 + (5740 : ℂ) * E1b * E2b * E3 + (2100 : ℂ) * E2 ^ 3 + (-1484 : ℂ) * E2 * E2b + (2100 : ℂ) * E2b ^ 3 + (-1575 : ℂ) * E3 ^ 2 + (35 : ℂ) =
    deg7_W0_p0_alg E1 E1b E2 E2b E3 +
    deg7_W0_p1_alg E1 E1b E2 E2b E3 +
    deg7_W0_p2_alg E1 E1b E2 E2b E3 +
    deg7_W0_p3_alg E1 E1b E2 E2b E3 +
    deg7_W1_p0_alg E1 E1b E2 E2b E3 +
    deg7_W1_p1_alg E1 E1b E2 E2b E3 +
    deg7_W1_p2_alg E1 E1b E2 E2b E3 +
    deg7_W1_p3_alg E1 E1b E2 E2b E3 +
    deg7_W2_p0_alg E1 E1b E2 E2b E3 +
    deg7_W2_p1_alg E1 E1b E2 E2b E3 +
    deg7_W2_p2_alg E1 E1b E2 E2b E3 +
    deg7_W2_p3_alg E1 E1b E2 E2b E3 := by
  rw [deg7_W0_p0_alg_eq, deg7_W0_p1_alg_eq, deg7_W0_p2_alg_eq, deg7_W0_p3_alg_eq, deg7_W1_p0_alg_eq, deg7_W1_p1_alg_eq, deg7_W1_p2_alg_eq, deg7_W1_p3_alg_eq, deg7_W2_p0_alg_eq, deg7_W2_p1_alg_eq, deg7_W2_p2_alg_eq, deg7_W2_p3_alg_eq]
  ring


/-- **Exact Degree-7 Unit-Circle 36-Square Rational SOS Identity** (for `‖w j‖ = 1`, `∏ w j = 1`):
    `Φ_{7,2}(w) - 1 = deg7UnitSosRest w + D_last * ∑ j, ‖(conj e_1 / 6) * w j - 1‖^2`. -/
theorem degree7_unit_circle_sos_identity (w : Fin 6 → ℂ) (hunit : ∀ j, ‖w j‖ = 1)
    (hprod : ∏ j : Fin 6, w j = 1) :
    phiL2 7 w - 1 = deg7UnitSosRest w +
      ((793050014292662548297175960527583739637370725953239617877423424710177228038992660671899637795540083297155277 : ℝ) / (1500076697630424503704019902289245858756668657998983127279216252334664028654714008438124602366885914348279408000 : ℝ)) * ∑ j : Fin 6, ‖starRingEnd ℂ (elemSym 6 w 1 / 6) * w j - 1‖ ^ 2 := by
  have hlast_sq : ∑ j : Fin 6, ‖starRingEnd ℂ (elemSym 6 w 1 / 6) * w j - 1‖ ^ 2 =
      sq6 w (-1 : ℂ) (starRingEnd ℂ (elemSym 6 w 1 / 6)) 0 0 0 0 := by
    unfold sq6
    apply Finset.sum_congr rfl; intro j _; congr 2; ring
  rw [hlast_sq]
  apply Complex.ofReal_injective
  rw [degree7_unit_circle_18term w hunit hprod]
  rw [deg7_unit_poly_eq_sos_alg]
  rw [← deg7_W0_p0_cast w hunit hprod, ← deg7_W0_p1_cast w hunit hprod, ← deg7_W0_p2_cast w hunit hprod, ← deg7_W0_p3_cast w hunit hprod, ← deg7_W1_p0_cast w hunit hprod, ← deg7_W1_p1_cast w hunit hprod, ← deg7_W1_p2_cast w hunit hprod, ← deg7_W1_p3_cast w hunit hprod, ← deg7_W2_p0_cast w hunit hprod, ← deg7_W2_p1_cast w hunit hprod, ← deg7_W2_p2_cast w hunit hprod, ← deg7_W2_p3_cast w hunit hprod]
  unfold deg7UnitSosRest
  push_cast
  ring

/-! ### Part 3: Equal-Modulus `L^2` Theorem for `n = 7` and Literal `P : ℂ[X]` Lift -/

/-- **Equal-Modulus `L^2` Dual Smale Theorem for `n = 7` (on `w : Fin 6 → ℂ`)**,
    with strict equality iff `w 0 = w 1 = w 2 = w 3 = w 4 = w 5`. -/
theorem degree7_equal_modulus_L2 (w : Fin 6 → ℂ) {R : ℝ} (hR : 0 < R) (heq : ∀ j, ‖w j‖ = R) :
    1 ≤ phiL2 7 w ∧ (phiL2 7 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5) := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  set z : Fin 6 → ℂ := fun k => (R : ℂ)⁻¹ * w k
  have hunit_z : ∀ j, ‖z j‖ = 1 := by
    intro j
    simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR),
      heq j, inv_mul_cancel₀ (ne_of_gt hR)]
  set θ : Fin 6 → ℝ := fun k => Complex.arg (z k)
  set avg : ℝ := (θ 0 + θ 1 + θ 2 + θ 3 + θ 4 + θ 5) / 6
  set c : ℂ := Complex.exp (((-avg : ℝ) : ℂ) * Complex.I)
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  set u : Fin 6 → ℂ := fun k => c * z k
  have hunit_u : ∀ j, ‖u j‖ = 1 := by
    intro j; dsimp only [u, c]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hunit_z j, mul_one]
  have hprod_u : ∏ j : Fin 6, u j = 1 := by
    have hcu : ∀ k : Fin 6, u k = Complex.exp (((θ k - avg : ℝ) : ℂ) * Complex.I) := by
      intro k; dsimp only [u, c, θ]
      conv_lhs => rw [← unit_eq_exp_arg (hunit_z k)]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Fin.prod_univ_six, hcu 0, hcu 1, hcu 2, hcu 3, hcu 4, hcu 5,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : (((θ 0 - avg : ℝ) : ℂ) * Complex.I) + (((θ 1 - avg : ℝ) : ℂ) * Complex.I) +
        (((θ 2 - avg : ℝ) : ℂ) * Complex.I) + (((θ 3 - avg : ℝ) : ℂ) * Complex.I) +
        (((θ 4 - avg : ℝ) : ℂ) * Complex.I) + (((θ 5 - avg : ℝ) : ℂ) * Complex.I) = 0 := by
      dsimp only [avg]; push_cast; ring
    rw [hzero, Complex.exp_zero]
  have hsc : phiL2 7 w = phiL2 7 u := by
    rw [← phiL2_scale (n := 7) w (inv_ne_zero hRne), ← phiL2_scale (n := 7) z hc0]
  rw [hsc]
  have hid := degree7_unit_circle_sos_identity u hunit_u hprod_u
  have hrest := deg7UnitSosRest_nonneg u
  have hDpos : (0 : ℝ) < ((793050014292662548297175960527583739637370725953239617877423424710177228038992660671899637795540083297155277 : ℝ) / (1500076697630424503704019902289245858756668657998983127279216252334664028654714008438124602366885914348279408000 : ℝ)) := by norm_num
  have hsum_nn : 0 ≤ ∑ j : Fin 6, ‖starRingEnd ℂ (elemSym 6 u 1 / 6) * u j - 1‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hge : 1 ≤ phiL2 7 u := by nlinarith
  refine ⟨hge, ?_⟩
  constructor
  · intro h1
    have hsum0 : ∑ j : Fin 6, ‖starRingEnd ℂ (elemSym 6 u 1 / 6) * u j - 1‖ ^ 2 = 0 := by nlinarith
    have hall : ∀ j : Fin 6, starRingEnd ℂ (elemSym 6 u 1 / 6) * u j = 1 := by
      intro j
      have hle : ‖starRingEnd ℂ (elemSym 6 u 1 / 6) * u j - 1‖ ^ 2 = 0 := by
        have hmem := Finset.single_le_sum (f := fun k : Fin 6 => ‖starRingEnd ℂ (elemSym 6 u 1 / 6) * u k - 1‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hnn : 0 ≤ ‖starRingEnd ℂ (elemSym 6 u 1 / 6) * u j - 1‖ ^ 2 := sq_nonneg _
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hle))
    have hfac_ne : starRingEnd ℂ (elemSym 6 u 1 / 6) ≠ 0 := by
      intro h0; have := hall 0; rw [h0, zero_mul] at this; exact zero_ne_one this
    have hu_eq : ∀ i j : Fin 6, u i = u j := fun i j => mul_left_cancel₀ hfac_ne ((hall i).trans (hall j).symm)
    have hw_eq : ∀ i j : Fin 6, w i = w j := fun i j =>
      mul_left_cancel₀ (inv_ne_zero hRne) (mul_left_cancel₀ hc0 (hu_eq i j))
    exact ⟨hw_eq 0 1, hw_eq 1 2, hw_eq 2 3, hw_eq 3 4, hw_eq 4 5⟩
  · rintro ⟨h01, h12, h23, h34, h45⟩
    have hu01 : u 0 = u 1 := by simp [u, z, h01]
    have hu12 : u 1 = u 2 := by simp [u, z, h12]
    have hu23 : u 2 = u 3 := by simp [u, z, h23]
    have hu34 : u 3 = u 4 := by simp [u, z, h34]
    have hu45 : u 4 = u 5 := by simp [u, z, h45]
    have hu_const : u = fun _ : Fin 6 => u 0 := by
      ext k; fin_cases k
      · rfl
      · exact hu01.symm
      · exact (hu01.trans hu12).symm
      · exact (hu01.trans (hu12.trans hu23)).symm
      · exact (hu01.trans (hu12.trans (hu23.trans hu34))).symm
      · exact (hu01.trans (hu12.trans (hu23.trans (hu34.trans hu45)))).symm
    have hq_const : ∀ j : Fin 6, (7 : ℂ) * dualSmaleQuotient 7 u j = 1 := by
      intro j
      have hu0 : u 0 ≠ 0 := unit_ne_zero_7 (hunit_u 0)
      unfold dualSmaleQuotient
      rw [hu_const]
      have hdiv : (fun _ : Fin 6 => u 0 / u 0) = (fun _ : Fin 6 => (1 : ℂ)) := by ext _; exact div_self hu0
      rw [hdiv]
      simp [Finset.sum_range_succ, elemSym_const]
      norm_num [Nat.choose]
    unfold phiL2
    have h7 : ((7 : ℕ) : ℂ) = 7 := by norm_num
    simp_rw [h7, hq_const, norm_one]
    norm_num

/-- **LITERAL `P : ℂ[X]` THEOREM (Equal-Modulus `L^2` Dual Smale for `n = 7`)**:
    For EVERY normalized degree-7 polynomial `P : ℂ[X]` whose critical points all lie on a
    circle `‖ζ‖ = R` (`R > 0`):
      1. `1 ≤ polyPhiLp 7 2 P`, and
      2. `polyPhiLp 7 2 P = 1` iff `P` is the unique extremal septic. -/
theorem degree7_equal_modulus_L2_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 7) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R) (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    1 ≤ polyPhiLp 7 2 P ∧
      (polyPhiLp 7 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 7) / (7 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 7) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hweq : ∀ j : Fin 6, ‖w j‖ = R⁻¹ := by
    intro j
    have hcr : (derivative P).eval (w j)⁻¹ = 0 := by rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
    have hnj := heq (w j)⁻¹ hcr
    rw [norm_inv] at hnj; rw [← hnj, inv_inv]
  rw [polyPhiLp_eq_phiLp (n := 7) 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree7_equal_modulus_L2 w (inv_pos.mpr hR) hweq
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12, h23, h34, h45⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 6 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 7) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 7 w = polyFromInvCrits 7 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 7) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (n := 7) (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2], by rw [hwc 2, hwc 3], by rw [hwc 3, hwc 4], by rw [hwc 4, hwc 5]⟩

end DualSmaleLp
